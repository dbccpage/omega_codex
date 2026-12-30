import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.GenusExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.IntermediateStatements

namespace AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open scoped IntermediateField 
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem isGenus_unique {γ δ : ℤ} (h1 : IsRiemannGenus k F γ) (h2 : IsRiemannGenus k F δ) : γ = δ := by
  obtain ⟨D, hD⟩ := h1.2
  obtain ⟨E, hE⟩ := h2.2
  have := h1.1 E
  have := h2.1 D
  omega

theorem deg_add_one_sub_genus_eq_dim_of_le {γ : ℤ} (h : IsRiemannGenus k F γ) {D E : Dv k F} (hle : D ≤ E) (hD : deg D + 1 - γ = dm k (LL D)) :
    deg E + 1 - γ = dm k (LL E) := by
  have := riemannRochDim_sub_le_deg_sub hle
  have := h.1 E
  omega

theorem exists_dim_sub_single_add_one_eq {D : Dv k F} (hD : 0 < dm k (LL D)) :
    ∃ P : Place k F, dm k (LL (D - Finsupp.single P 1)) + 1 = dm k (LL D) := by
  classical
  obtain ⟨f, hf0, hf⟩ := (riemannRochDim_pos_iff D).1 hD
  have := infinite_places (k := k) (F := F)
  obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset (D + dv k f).support
  rw [Finsupp.notMem_support_iff, Finsupp.add_apply, principalDivisor_apply₂] at hP
  refine ⟨P, ?_⟩
  have h1 := riemannRochDim_add_single_le (D - Finsupp.single P 1) P
  rw [sub_add_cancel] at h1
  have hle : D - Finsupp.single P 1 ≤ D := sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)
  have h2 : RiemannRochSubmodule₅ (D - Finsupp.single P 1) < RiemannRochSubmodule₅ D := by
    refine lt_of_le_of_ne (riemannRochSpace_mono₁₂ hle) fun e => ?_
    have h3 : f ∈ RiemannRochSubmodule₅ D := (mem_riemannRochSpace _ _).2 (Or.inr hf)
    rw [← e, mem_riemannRochSpace] at h3
    have h4 := h3.resolve_left hf0 P
    rw [Finsupp.sub_apply, Finsupp.single_eq_same] at h4
    omega
  have := finiteDimensional_riemannRochSpace₂ D
  have h3 := Submodule.finrank_lt_finrank_of_lt h2
  rw [riemannRochDim_eq_finrank, riemannRochDim_eq_finrank] at *
  omega

theorem exists_deg_eq_genus_sub_one_dim_eq_zero {γ : ℤ} (h : IsRiemannGenus k F γ) : ∃ D : Dv k F, deg D = γ - 1 ∧ dm k (LL D) = 0 := by
  have key : ∀ (n : ℕ) (D : Dv k F), dm k (LL D) = n → deg D + 1 - γ = n →
      ∃ E : Dv k F, deg E = γ - 1 ∧ dm k (LL E) = 0 := by
    intro n
    induction n with
    | zero => intro D h1 h2; exact ⟨D, by omega, h1⟩
    | succ n ih =>
      intro D h1 h2
      obtain ⟨P, hP⟩ := exists_dim_sub_single_add_one_eq (D := D) (by omega)
      exact ih (D - Finsupp.single P 1) (by omega) (by rw [deg_sub, deg_single]; push_cast at h2; omega)
  obtain ⟨D, hD⟩ := h.2
  exact key _ D rfl hD

theorem exists_effective_nonspecial_deg_eq_genus {γ : ℤ} (h : IsRiemannGenus k F γ) :
    ∃ E : Dv k F, 0 ≤ E ∧ deg E = γ ∧ deg E + 1 - γ = dm k (LL E) := by
  obtain ⟨D, h1, h2⟩ := exists_deg_eq_genus_sub_one_dim_eq_zero h
  obtain ⟨P⟩ := exists_place (k := k) (F := F)
  have h3 := deg_add_one_sub_genus_eq_dim_of_le h (le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one) :
    D ≤ D + Finsupp.single P 1) (by rw [h2]; omega)
  have h4 : deg (D + Finsupp.single P 1) = γ := by rw [deg_add, deg_single]; omega
  obtain ⟨f, hf0, hf⟩ := (riemannRochDim_pos_iff (D + Finsupp.single P 1)).1 (by omega)
  refine ⟨D + Finsupp.single P 1 + dv k f, fun V => ?_, by rw [deg_add, deg_principal_divisor_eq_zero₃, h4, add_zero], ?_⟩
  · have := hf V
    rw [Finsupp.add_apply, principalDivisor_apply₂, Finsupp.zero_apply]; omega
  · rw [riemannRochDim_add_principalDivisor _ hf0, deg_add, deg_principal_divisor_eq_zero₃, add_zero, h3]

theorem riemannRoch_of_two_mul_genus_sub_one_le_deg {γ : ℤ} (h : IsRiemannGenus k F γ) {D : Dv k F} (hD : 2 * γ - 1 ≤ deg D) :
    (dm k (LL D) : ℤ) = deg D + 1 - γ := by
  obtain ⟨E, hE0, hE1, hE2⟩ := exists_effective_nonspecial_deg_eq_genus h
  have h1 := h.1 D
  by_contra hne
  have h2 := riemannRochDim_sub_le_deg_sub (sub_le_self D hE0)
  rw [deg_sub] at h2
  obtain ⟨f, hf0, hf⟩ := (riemannRochDim_pos_iff (D - E)).1 (by omega)
  have h3 := deg_add_one_sub_genus_eq_dim_of_le h (D := E) (E := D + dv k f) (fun V => by
    have := hf V
    rw [Finsupp.sub_apply] at this
    rw [Finsupp.add_apply, principalDivisor_apply₂]; omega) hE2
  rw [riemannRochDim_add_principalDivisor _ hf0, deg_add, deg_principal_divisor_eq_zero₃] at h3
  omega

theorem isGenus_nonneg {γ : ℤ} (h : IsRiemannGenus k F γ) : 0 ≤ γ := by
  have := h.1 0
  rw [riemannRochDim_zero, deg_zero] at this
  omega

theorem rrs : RiemannRochLargeDegreeAnyChar := by
  intro k _ _ F _ _ _ _ _
  obtain ⟨γ, h⟩ := riemann (k := k) (F := F)
  obtain ⟨g, rfl⟩ := Int.eq_ofNat_of_zero_le (isGenus_nonneg h)
  exact ⟨g, h, fun D hD => riemannRoch_of_two_mul_genus_sub_one_le_deg h hD⟩

end
end AbsoluteGrothendieck.ClassGroupPTorsion.C
