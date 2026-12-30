import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.LocalRootsOfUnity
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
set_option autoImplicit false
set_option maxHeartbeats 800000
open DworkFamily.St ArtinGalois.Data
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff gal_sup)
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.DihedralCocycleKernel
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

theorem j_res (j : Qb →+* Ql p) (γ : Γ p) (z : Qb) : j (res j γ z) = γ (j z) := by
  let _ := j.toAlgebra
  exact AlgEquiv.restrictNormal_commutes (γ.restrictScalars ℚ) Qb z

theorem res_dec {j : Qb →+* Ql p} {P : Ideal Zb} (hj : Ind j P) (γ : Γ p) : res j γ ∈ DecompositionGroupAt P := by
  show res j γ • P = P
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hj, hj]
  have e : ((((res j γ)⁻¹ • x : Zb)) : Qb) = (res j γ⁻¹) (x : Qb) := by rw [map_inv]; rfl
  rw [e, j_res, norm_gal]

theorem exists_rootOfUnity_preimage (j : Qb →+* Ql p) {ζ : Ql p} {m : ℕ} (hm : 0 < m) (hζ : ζ ^ m = 1) : ∃ z : Qb, z ^ m = 1 ∧ j z = ζ := by
  have hsp : (Polynomial.X ^ m - 1 : Polynomial Qb).Splits := IsAlgClosed.splits _
  have hr := hsp.roots_map j
  have hne : ∀ {K : Type} [Field K], (Polynomial.X ^ m - 1 : Polynomial K) ≠ 0 := fun {K} _ => by
    have := Polynomial.X_pow_sub_C_ne_zero hm (1 : K); simpa using this
  have hmem : ζ ∈ ((Polynomial.X ^ m - 1 : Polynomial Qb).map j).roots := by
    rw [Polynomial.mem_roots (by simpa using hne)]
    simp [hζ]
  rw [hr, Multiset.mem_map] at hmem
  obtain ⟨z, hz, hzj⟩ := hmem
  refine ⟨z, ?_, hzj⟩
  rw [Polynomial.mem_roots hne] at hz
  simpa [sub_eq_zero] using hz

theorem killsRoots (d3 : I3 p d1 d2) {c : AbsGaloisRat → ZMod p} (h : Coc d2 c)
    (hcont : ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ Gal d2.kp, ∀ g ∈ Gal d2.kp ⊓ Gal F1, c (a * g) = c a)
    (hatp : ∀ P, ArtinGalois.Data.Over p P → ∃ m : ZMod p, ∀ g ∈ DecompositionGroupAt P ⊓ Gal d2.kp, c g = (d2.ω g : ZMod p) * m - m)
    (w : (Qb →+* Ql p) → ℤ) (hw : ∀ τ, ((p : ℤ) ^ 2 - 1) ∣ w τ) :
    KillsRoots d2.E (d2.k ⊔ M0 d2 c h) d3.j w := by
  intro P hO j' hj' _ Sg _ _ ζ ⟨m, hm, hζ⟩ hfix
  have key : ζ ^ (p ^ 2 - 1) = 1 := by
    obtain ⟨φ, hφD, hφ⟩ := exists_frobenius_mem_decomposition₂ hO.1 hO.2
    obtain ⟨γ₀, hγ₀'⟩ := LarsenPink.res_surj hO.1 hj' hφD
    have hγ₀ : res j' γ₀ = φ := hγ₀'
    obtain ⟨z, hzm, hzj⟩ := exists_rootOfUnity_preimage j' hm hζ
    have hzi : IsIntegral ℤ z :=
      ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm.ne', by simp [hzm]⟩
    set zz : Zb := ⟨z, hzi⟩
    have cong : ∀ x : Zb, ‖γ₀ (j' (x : Qb)) - (j' (x : Qb)) ^ p‖ < 1 := by
      intro x
      have e : γ₀ (j' (x : Qb)) - (j' (x : Qb)) ^ p = j' (((φ • x - x ^ p : Zb)) : Qb) := by
        rw [← j_res, hγ₀]; simp; rfl
      rw [e, ← hj']; exact hφ x
    have hζz : ζ = j' (zz : Qb) := hzj.symm
    have hγz : γ₀ ζ = j' ((φ • zz : Zb) : Qb) := by rw [hζz, ← j_res, hγ₀]; rfl
    have fixsq : ∀ γ : Γ p, γ (γ ζ) = ζ := by
      intro γ
      have hmem : γ * γ ∈ localGaloisSubgroup j' (d2.k ⊔ M0 d2 c h) P := by
        show res j' (γ * γ) ∈ DecompositionGroupAt P ⊓ Gal (d2.k ⊔ M0 d2 c h)
        rw [map_mul]
        exact ⟨(DecompositionGroupAt P).mul_mem (res_dec hj' γ) (res_dec hj' γ), sq_mem_gal d3 h hcont hatp hO (res_dec hj' γ)⟩
      have := hfix _ hmem
      rwa [AlgEquiv.mul_apply] at this
    refine rootOfUnity_pow_sq_sub_one_eq_one d3.ge7 hm hζ fixsq γ₀ ?_ ?_
    · rw [hζz]; exact cong zz
    · rw [hγz]; exact cong _
  refine Finset.prod_eq_one fun γ _ => ?_
  obtain ⟨t, ht⟩ := hw ((γ : Ql p →+* Ql p).comp j')
  have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hc : ((p : ℤ) ^ 2 - 1) = ((p ^ 2 - 1 : ℕ) : ℤ) := by push_cast [Nat.cast_sub hp1]; ring
  rw [ht, zpow_mul, hc, zpow_natCast, ← map_pow, key, map_one, one_zpow]

end ArtinGaloisProofs.DihedralCocycleKernel
