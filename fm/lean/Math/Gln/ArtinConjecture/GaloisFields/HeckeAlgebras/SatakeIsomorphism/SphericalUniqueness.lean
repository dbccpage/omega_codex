import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.Averages
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_satake
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}

theorem spherical_eq_zero_of_apply_one_eq_zero {lam : ℕ → ℂ} (hl : lam n ≠ 0) {ω : GL (Fin n) (Fv F v) → ℂ}
    (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, ω (g * k) = ω g ∧ ω (k * g) = ω g)
    (he : ∀ r ≤ n, ∀ g, ∫ k : IntegralGLSubgroup v (Fin n), ω (g * (k.1 * tμ n v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n r)))) ∂normalizedHaar _ Set.univ =
      HeckeFormulaConstant v (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n r) * lam r * ω g)
    (h1 : ω 1 = 0) (g : GL (Fin n) (Fv F v)) : ω g = 0 := by
  have sy : ∀ μ : Fin n → ℤ, ∃ σ : Equiv.Perm (Fin n), Antitone (μ ∘ σ) ∧ ω (tμ n v μ) = ω (tμ n v (μ ∘ σ)) := fun μ =>
    ⟨Tuple.sort (-μ), fun a b l => neg_le_neg_iff.1 (Tuple.monotone_sort (-μ) l), by
      rw [← tμ_perm, (hK _ (permGL_mem _) _).1, (hK _ (inv_mem (permGL_mem _)) _).2]⟩
  have := rec_uniq (f := fun μ => ω (tμ n v μ)) hl (w := fun S => (δnh v (ind S))⁻¹) (fun S => inv_pos.2 (δnh_pos _))
    (fun ν hν r hr => by
      have hc := UnitarySimilitudeShimura.HeckePolynomialTransfer.card_Lj (n := n) hr
      have := integral_eq_CT_mul_sum_powersetCard (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n r) (fun x => ω (tμ n v ν * x)) (fun k hk g => by rw [← mul_assoc, (hK k hk _).1])
        fun u hu S => by
          rw [show tμ n v ν * (u * tμ n v (ind S)) = tμ n v ν * u * (tμ n v ν)⁻¹ * (tμ n v ν * tμ n v (ind S)) by group,
            (hK _ (conj_mem_sphericalWhittakerSubgroup hν hu).2 _).2]
      rw [he r hr, mul_assoc, hc] at this
      simpa only [tμ_add] using mul_left_cancel₀ (by exact_mod_cast (zero_lt_CT _).ne') this)
    (fun μ => .inr (sy μ)) (by simpa using h1)
  obtain ⟨k, a, μ, k', b, rfl⟩ := cartan_dom g
  obtain ⟨σ, p, q⟩ := sy μ
  rw [(hK _ b _).1, (hK _ a _).2, q, this _ p]

theorem uniq {c : ℕ → ℂ} (hc : c n ≠ 0) {Φ₁ Φ₂ : GL (Fin n) (Fv F v) → ℂ} (h₁ : IsHeckeEigenfunction₂ c Φ₁) (h₂ : IsHeckeEigenfunction₂ c Φ₂)
    (g : GL (Fin n) (Fv F v)) : Φ₂ 1 * avg Φ₁ g = Φ₁ 1 * avg Φ₂ g := by
  choose J hJ using fun r : ℕ => ex_reps (n := n) (v := v) (tμ n v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n r)))
  let lam : ℕ → ℂ := fun r => c r / (J r).card / HeckeFormulaConstant v (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n r)
  have CT0 : ∀ r, (HeckeFormulaConstant v (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n r) : ℂ) ≠ 0 := fun r => by exact_mod_cast (zero_lt_CT _).ne'
  have J0 : ∀ r, ((J r).card : ℂ) ≠ 0 := fun r => by exact_mod_cast card_ne (hJ r)
  have key : ∀ {Φ : GL (Fin n) (Fv F v) → ℂ}, IsHeckeEigenfunction₂ c Φ → ∀ r ≤ n, ∀ g,
      ∫ k : IntegralGLSubgroup v (Fin n), avg Φ (g * (k.1 * tμ n v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n r)))) ∂normalizedHaar _ Set.univ =
        HeckeFormulaConstant v (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n r) * lam r * avg Φ g := by
    intro Φ h r hr g
    have e := card_mul_integral_average_eq_eigenvalue_mul h hr (hJ r) g
    have e2 : ∫ k : IntegralGLSubgroup v (Fin n), avg Φ (g * (k.1 * tμ n v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n r)))) ∂normalizedHaar _ Set.univ =
        c r * avg Φ g / (J r).card := by
      rw [eq_div_iff (J0 r)]; linear_combination e
    rw [e2]; simp only [lam]; field_simp; rw [mul_div_mul_right _ _ (CT0 r)]
  have rk : ∀ {Φ : GL (Fin n) (Fv F v) → ℂ}, IsHeckeEigenfunction₂ c Φ → ∀ g, IsRightIntegralInvariant₃ fun y => avg Φ (g * y) :=
    fun h g y k hk => by show avg _ (g * (y * k)) = avg _ (g * y); rw [← mul_assoc, avg_right h.1 _ hk]
  have := spherical_eq_zero_of_apply_one_eq_zero (lam := lam) (div_ne_zero (div_ne_zero hc (J0 n)) (CT0 n))
    (ω := fun g => Φ₂ 1 * avg Φ₁ g - Φ₁ 1 * avg Φ₂ g)
    (fun k hk g => ⟨by simp only [avg_right h₁.1 _ hk, avg_right h₂.1 _ hk],
      by simp only [avg_left h₁.1 _ hk, avg_left h₂.1 _ hk]⟩)
    (fun r hr g => by
      rw [integral_sub ((integ (rk h₁ g) _).const_mul _) ((integ (rk h₂ g) _).const_mul _),
        integral_const_mul, integral_const_mul, key h₁ r hr, key h₂ r hr]; ring)
    (by simp only [avg_one h₁.1, avg_one h₂.1]; ring) g
  exact sub_eq_zero.1 this

end ArtinGaloisProofs.a12_satake
