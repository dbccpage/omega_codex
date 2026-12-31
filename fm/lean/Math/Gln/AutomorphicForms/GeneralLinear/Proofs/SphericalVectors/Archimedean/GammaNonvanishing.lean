import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ArchimedeanLocal

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanGammaNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.SphericalVectors

theorem ddR : dd ℝ = 1 := by simp [dd]

theorem wt0 (i : ℤ) (h : i % 2 = 0) : wt ℝ i = 0 := by simp [wt, ddR, h]

theorem gm (χ : CharacterEntry) (h : χ.1 % 2 = 0) (h0 : iL ℝ (χ + (0, 1)) = 0) : iR ℝ χ ≠ 0 := by
  have h1 : (-χ.1) % 2 = 0 := by omega
  have h2 : (χ + ((0 : ℤ), (1 : ℂ))).1 % 2 = 0 := by simpa using h
  unfold iR
  rw [wt0 _ h]
  unfold iL at h0 ⊢
  rw [if_pos ddR] at h0 ⊢
  rw [wt0 _ h2] at h0
  rw [wt0 _ h1]
  simp only [Prod.snd_add, Nat.cast_zero, add_zero, inv_eq_zero] at h0
  obtain ⟨m, hm⟩ := Gammaℝ_eq_zero_iff.1 h0
  simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul, add_zero, ne_eq, inv_eq_zero]
  intro h3
  obtain ⟨m', hm'⟩ := Gammaℝ_eq_zero_iff.1 h3
  have : ((2 * m + 2 * m' + 2 : ℕ) : ℂ) = 0 := by
    push_cast
    linear_combination hm + hm'
  exact absurd (Nat.cast_eq_zero.1 this) (by omega)

theorem main : JacquetFunctionals.ExistsSimpleRootTestFunction → JacquetFunctionals.St_ell → JacquetFunctionals.SimpleRootFunctionalBounded → JacquetFunctionals.SimpleRootFunctionalBorelLaw → JacquetFunctionals.BorelFunctionalIntertwiningMap → JacquetFunctionals.JacquetFunctionalProportional → JacquetFunctionals.SimpleRootIntertwiningConstant → SphericalVectorValueAtOne → SphericalIdentityContinuation → SphericalVectorsAdjacentEntries := by
  intro hrd hell hellc hbt hi1 hi2 hswc hS hN μ A B x x' hμ hlt
  set n := A.length + B.length + 2 with hn
  set L := A ++ x :: x' :: B with hL
  rintro ⟨f₀, hf, hfx, hW⟩
  let p : Fin n := ⟨A.length, by omega⟩
  let q : Fin n := ⟨A.length + 1, by omega⟩
  have hpq : p.val + 1 = q.val := rfl
  have gp : L.getD p 0 = x := by simp [hL, p]
  have gq : L.getD q 0 = x' := by simp [hL, q]
  have w0 : ∀ M : List CharacterEntry, Wf μ (1 : ℝ) M (0 : GL (Fin n) ℝ → ℂ) = 0 := by
    intro M; funext g
    exact (lam μ (1 : ℝ) M).map_zero
  have h1 : f₀ 1 ≠ 0 := fun h => hW (by rw [(hS n L f₀ hf hfx).1 h]; exact w0 L)
  have hpar := (hS n L f₀ hf hfx).2 h1 p q
  obtain ⟨ρ, hρ⟩ := hrd ℝ μ hμ.1
  obtain ⟨ℓ, hℓ⟩ := hell ℝ μ n 1 p q ρ (L.getD p 0 - L.getD q 0) hμ hpq hρ
  have hc : Ctk (NormalisedPrincipalSeries L) ℓ := by
    obtain ⟨N, C, h⟩ := hellc ℝ μ n 1 p q ρ hμ hpq hρ L
      (max |((L.getD p 0 - L.getD q 0).1 : ℝ)| ‖(L.getD p 0 - L.getD q 0).2‖)
    refine ⟨N, C, fun f hf' b hb => ?_⟩
    rw [hℓ f hf'.1]
    refine h L (fun i _ => ⟨rfl, ?_⟩) _ (le_max_left _ _) (le_max_right _ _) f hf' b hb
    rw [sub_self, norm_zero]
    exact le_max_of_le_left (abs_nonneg _)
  have hb := hbt ℝ μ n 1 p q ρ hμ hpq hρ L ℓ hℓ
  obtain ⟨hm, -, -⟩ := hi1 ℝ n L (swL n p q L) ℓ hc hb f₀ hf
  have hmf : FxK (MonoidHom.id _) (functionalRightTranslate ℓ f₀) := by
    intro o ho hd g
    unfold functionalRightTranslate
    congr 1
    funext y
    have := hfx o ho hd (y * g)
    simpa [mul_assoc] using this
  have hm1 : functionalRightTranslate ℓ f₀ 1 = 0 := by
    have e : functionalRightTranslate ℓ f₀ 1 = ℓ f₀ := by unfold functionalRightTranslate; simp
    rw [e, hℓ f₀ hf.1, hN μ n p q ρ L hμ hpq hρ hpar f₀ hf hfx, gp, gq, hlt, zero_mul]
  have hm0 := (hS n _ _ hm hmf).1 hm1
  obtain ⟨a, ha⟩ := hi2 ℝ μ n 1 L (swL n p q L) ℓ hμ one_ne_zero hc hb
  have hχ : (L.getD p 0 - L.getD q 0).1 % 2 = 0 := by
    rw [Prod.fst_sub]; omega
  have ha0 : a ≠ 0 := hswc ℝ μ n 1 p q ρ hμ one_ne_zero hpq hρ L ℓ a hℓ (fun f hf' => (ha f hf').1)
    (gm _ hχ (by rw [gp, gq]; exact hlt))
  have := (ha f₀ hf).2
  rw [hm0, w0] at this
  exact hW ((smul_eq_zero.1 this.symm).resolve_left ha0)

end GeneralLinearForms.Proofs₂.ArchimedeanGammaNonvanishing
