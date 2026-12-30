import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeries.LogarithmicDerivative
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LogarithmicDerivation

theorem W_indep {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    [Algebra ℤ_[p] O] (hinj : Function.Injective (algebraMap ℤ_[p] O)) (hp : ¬ IsUnit (p : O)) {d N : ℕ}
    (θ : Multiplicative (Fin d → ℤ_[p]) →* (MvPowerSeries (Fin d) O)ˣ)
    (hθ : ∀ i, (θ (.ofAdd (Pi.single i 1)) : MvPowerSeries (Fin d) O) = 1 + MvPowerSeries.X i)
    (ξ : Fin 2 × Fin N → Fin d → ℤ_[p]) (ψ : Fin 2 × Fin N → Oˣ) (hξ : LinearIndependent ℤ_[p] ξ) :
    LinearIndependent (PowerSeriesFractionField O d) (fun sk : Fin 2 × Fin N => fun l : Fin d =>
      algebraMap (PS O d) (PowerSeriesFractionField O d) (CompatibilityTheory.MvPowerSeries.pderiv O l
        ((∏ j, (1 - Polynomial.C (MvPowerSeries.C (ψ (sk.1, j) : O) *
          (θ (.ofAdd (ξ (sk.1, j))) : MvPowerSeries (Fin d) O)) * Polynomial.X)).coeff ((sk.2 : ℕ) + 1)))) := by
  classical
  let c : Fin 2 × Fin N → PS O d := fun sj =>
    MvPowerSeries.C (ψ sj : O) * (θ (.ofAdd (ξ sj)) : MvPowerSeries (Fin d) O)
  let al := algebraMap (PS O d) (PowerSeriesFractionField O d)
  let Wf : Fin 2 × Fin N → Fin d → PowerSeriesFractionField O d := fun sk l =>
    al (CompatibilityTheory.MvPowerSeries.pderiv O l ((∏ j, (1 - Polynomial.C (c (sk.1, j)) * Polynomial.X)).coeff ((sk.2 : ℕ) + 1)))
  show LinearIndependent (PowerSeriesFractionField O d) Wf
  have alinj : Function.Injective al := IsFractionRing.injective _ _
  have hne : ∀ a : PS O d, IsUnit a → al a ≠ 0 := fun a ha h =>
    ha.ne_zero (alinj (h.trans (map_zero al).symm))
  have hcu : ∀ sj, IsUnit (c sj) := fun sj => (IsUnit.map MvPowerSeries.C (ψ sj).isUnit).mul (θ _).isUnit
  have hc0 : ∀ sj, al (c sj) ≠ 0 := fun sj => hne _ (hcu sj)
  have hX0 : ∀ l : Fin d, al (1 + MvPowerSeries.X l) ≠ 0 := by
    intro l h
    have := congrArg MvPowerSeries.constantCoeff (alinj (h.trans (map_zero al).symm))
    simp at this
  let ξK : Fin 2 × Fin N → Fin d → PowerSeriesFractionField O d := fun sj l => al (MvPowerSeries.C (algebraMap ℤ_[p] O (ξ sj l)))
  let u : Fin 2 × Fin N → Fin d → PowerSeriesFractionField O d := fun sj l => al (CompatibilityTheory.MvPowerSeries.pderiv O l (c sj)) * (al (c sj))⁻¹
  have hu_eq : ∀ sj l, u sj l = (al (1 + MvPowerSeries.X l))⁻¹ * ξK sj l := by
    intro sj l
    have key := congrArg al (theta_log hp θ hθ (ξ sj) l)
    have hd : CompatibilityTheory.MvPowerSeries.pderiv O l (c sj) = MvPowerSeries.C (ψ sj : O) *
        CompatibilityTheory.MvPowerSeries.pderiv O l (θ (.ofAdd (ξ sj)) : MvPowerSeries (Fin d) O) := by
      simp [c, Derivation.leibniz]
    have hθ0 : al (θ (.ofAdd (ξ sj)) : MvPowerSeries (Fin d) O) ≠ 0 := hne _ (θ _).isUnit
    have hψ0 : al (MvPowerSeries.C (ψ sj : O)) ≠ 0 := hne _ (IsUnit.map MvPowerSeries.C (ψ sj).isUnit)
    have hX := hX0 l
    simp only [map_mul] at key
    simp only [u, ξK, hd, c, map_mul]
    field_simp
    linear_combination key
  have hξK : LinearIndependent (PowerSeriesFractionField O d) ξK := by
    let ξQ : Fin 2 × Fin N → Fin d → ℚ_[p] := fun sj l => algebraMap ℤ_[p] ℚ_[p] (ξ sj l)
    have h1 : LinearIndependent ℤ_[p] ξQ := by
      have := hξ.map' (LinearMap.compLeft (Algebra.linearMap ℤ_[p] ℚ_[p]) (Fin d)) (by
        rw [LinearMap.ker_eq_bot']
        intro v hv
        funext l
        have := congrFun hv l
        exact IsFractionRing.injective ℤ_[p] ℚ_[p] (by simpa using this))
      exact this
    have h2 : LinearIndependent ℚ_[p] ξQ := (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).1 h1
    obtain ⟨cc, hcc⟩ := exists_det (Matrix.of ξQ) h2
    let g0 : ℤ_[p] →+* PowerSeriesFractionField O d := al.comp (MvPowerSeries.C.comp (algebraMap ℤ_[p] O))
    have g0inj : Function.Injective g0 := alinj.comp (MvPowerSeries.C_injective.comp hinj)
    let g : ℚ_[p] →+* PowerSeriesFractionField O d := IsFractionRing.lift (K := ℚ_[p]) g0inj
    have hg : ∀ z : ℤ_[p], g (algebraMap ℤ_[p] ℚ_[p] z) = g0 z := fun z => IsFractionRing.lift_algebraMap g0inj z
    have h3 : (((Matrix.of ξQ).map g).submatrix id cc).det ≠ 0 := by
      have : (((Matrix.of ξQ).map g).submatrix id cc).det = g (((Matrix.of ξQ).submatrix id cc).det) := by
        rw [RingHom.map_det]; rfl
      rw [this]; exact (map_ne_zero g).2 hcc
    have h4 := linearIndependent_row_of_det_submatrix_ne_zero ((Matrix.of ξQ).map g) cc h3
    have hfun : ξK = ((Matrix.of ξQ).map g).row := by
      funext sj l
      show ξK sj l = g (ξQ sj l)
      rw [hg]; rfl
    rw [hfun]; exact h4
  have hu : LinearIndependent (PowerSeriesFractionField O d) u := by
    let Λ : (Fin d → PowerSeriesFractionField O d) →ₗ[PowerSeriesFractionField O d] (Fin d → PowerSeriesFractionField O d) :=
      LinearMap.pi fun l => (al (1 + MvPowerSeries.X l))⁻¹ • LinearMap.proj l
    have hΛ : LinearMap.ker Λ = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      funext l
      have := congrFun hv l
      simp only [Λ, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, Pi.zero_apply] at this
      exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (hX0 l))
    have := hξK.map' Λ hΛ
    have hfun : u = Λ ∘ ξK := by
      funext sj l
      simp only [Function.comp_apply, Λ, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      exact hu_eq sj l
    rw [hfun]; exact this
  refine linearIndependent_of_mem_span u Wf hu ?_
  rintro ⟨s, i⟩
  set z := (al (c (s, i)))⁻¹ with hzdef
  have hz : al (c (s, i)) * z = 1 := mul_inv_cancel₀ (hc0 _)
  set ρ := ∏ j ∈ Finset.univ.erase i, (1 - al (c (s, j)) * z) with hρdef
  have hρ : ρ ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj h
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have h1 : al (c (s, j)) * z = 1 := by linear_combination -h
    have heq : al (c (s, j)) = al (c (s, i)) := by
      calc al (c (s, j)) = al (c (s, j)) * z * al (c (s, i)) := by
            rw [mul_assoc, mul_comm z, hz, mul_one]
        _ = al (c (s, i)) := by rw [h1, one_mul]
    have hc : c (s, j) = c (s, i) := alinj heq
    have : u (s, j) = u (s, i) := by simp only [u, hc]
    exact hji (Prod.mk.inj (hu.injective this)).2
  have hrep : u (s, i) = ∑ k : Fin N, (-(ρ⁻¹) * z ^ ((k : ℕ) + 1)) • Wf (s, k) := by
    funext l
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    have e := ev_id (fun j => c (s, j)) l i z hz
    have e2 : ∑ k : Fin N, (-(ρ⁻¹) * z ^ ((k : ℕ) + 1)) * Wf (s, k) l =
        -(ρ⁻¹) * ∑ k : Fin N, z ^ ((k : ℕ) + 1) * Wf (s, k) l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e2]
    erw [e]
    show al (CompatibilityTheory.MvPowerSeries.pderiv O l (c (s, i))) * z = _
    rw [show -(ρ⁻¹) * (-(z * al (CompatibilityTheory.MvPowerSeries.pderiv O l (c (s, i)))) * ρ) =
      z * al (CompatibilityTheory.MvPowerSeries.pderiv O l (c (s, i))) * (ρ⁻¹ * ρ) by ring, inv_mul_cancel₀ hρ, mul_one, mul_comm]
  rw [hrep]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(s, k), rfl⟩)

end ArtinGaloisProofs.LogarithmicDerivation
