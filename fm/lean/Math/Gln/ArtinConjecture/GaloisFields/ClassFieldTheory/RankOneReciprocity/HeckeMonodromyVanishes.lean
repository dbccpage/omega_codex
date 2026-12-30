import Mathlib
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RankOneReciprocity.HeckeLocalGlobalCompatibility
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F8B_hecke

section
open PadicHodge PadicHodge.V
variable {p : ℕ} [Fact p.Prime]

theorem nontrivial_BT : Nontrivial (W.BmaxInvertT p ℤ_[p]) :=
  have := (G.bdRPlus_inclusion_injective (p := p) G.coef_padicInt₂).nontrivial
  have := (io (p := p) G.coef_padicInt₂).domain_nontrivial
  (W.bT_injective G.coef_padicInt₂).nontrivial

theorem algebraMap_Bcris_injective : Function.Injective (algebraMap ℤ_[p] (Bcris p)) :=
  have := nontrivial_BT (p := p)
  (injective_iff_map_eq_zero _).2 fun a h => by_contra fun h0 =>
    ((isUnit_bmaxPlus_padicInt_of_ne_zero (A := ℤ_[p]) h0).map (W.bT p ℤ_[p])).ne_zero
      (((W.βT ℤ_[p]).commutes a).symm.trans (by rw [h, map_zero]))

theorem nontrivial_tensor_Bst : Nontrivial (Qp p ⊗[ℤ_[p]] Bst p) :=
  (Algebra.TensorProduct.includeLeft_injective (S := ℤ_[p]) (Polynomial.C_injective.comp algebraMap_Bcris_injective)).nontrivial

theorem monodromy_iterate (k : ℕ) (f : Bst p) :
    (BstMonodromy (p := p))^[k] f = (-1 : Bst p) ^ k * Polynomial.derivative^[k] f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
    have e : (BstMonodromy (p := p)) f = -Polynomial.derivative f := rfl
    rw [e, iterate_map_neg, pow_succ]
    ring

theorem monodromy_locally_nilpotent (x : Qp p ⊗[ℤ_[p]] Bst p) :
    ∃ k : ℕ, ((LinearMap.baseChange (Qp p) (BstMonodromy (p := p))) ^ k) x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul q f =>
    refine ⟨f.natDegree + 1, ?_⟩
    rw [← LinearMap.baseChange_pow, LinearMap.baseChange_tmul, Module.End.pow_apply, monodromy_iterate,
      Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _), mul_zero, TensorProduct.tmul_zero]
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    have e1 : ((LinearMap.baseChange (Qp p) (BstMonodromy (p := p))) ^ (a + b)) x = 0 := by
      rw [add_comm, pow_add, Module.End.mul_apply, ha, map_zero]
    have e2 : ((LinearMap.baseChange (Qp p) (BstMonodromy (p := p))) ^ (a + b)) y = 0 := by
      rw [pow_add, Module.End.mul_apply, hb, map_zero]
    rw [map_add, e1, e2, add_zero]
end

open RegularReciprocity.St in
theorem rank_one_monodromy_vanishes (p : ℕ) [Fact p.Prime] : RankOneMonodromyVanishes p := by
  intro H ρ r N h
  obtain ⟨-, H', W, -, -, -, hN, -⟩ := h
  set D := LinearMap.baseChange (PadicHodge.Qp p) (PadicHodge.BstMonodromy (p := p))
  set c := N 0 0
  set w := W.1 0 0
  have hw : D w = c • w := by
    have := congrFun (congrFun hN 0) 0
    simp only [Matrix.map_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at this
    rw [this, mul_comm]
    exact (Algebra.smul_def _ _).symm
  have hk : ∀ k : ℕ, (D ^ k) w = c ^ k • w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Module.End.mul_apply, hw, map_smul, ih, smul_smul, pow_succ, mul_comm]
  have hu : IsUnit w := by
    have := (Matrix.isUnit_iff_isUnit_det _).1 W.isUnit
    rwa [Matrix.det_fin_one] at this
  obtain ⟨k, hk0⟩ := monodromy_locally_nilpotent w
  rw [hk] at hk0
  have c0 : c = 0 := by
    by_contra hc
    have := nontrivial_tensor_Bst (p := p)
    have h1 : (c ^ k) • (1 : PadicHodge.Qp p ⊗[ℤ_[p]] PadicHodge.Bst p) = 0 := by
      have := congrArg (· * hu.unit⁻¹.val) hk0
      simpa [smul_mul_assoc] using this
    have h2 : algebraMap (PadicHodge.Qp p) (PadicHodge.Qp p ⊗[ℤ_[p]] PadicHodge.Bst p) (c ^ k) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one]; exact h1
    exact ((IsUnit.mk0 _ (pow_ne_zero k hc)).map (algebraMap (PadicHodge.Qp p) _)).ne_zero h2
  ext i j
  fin_cases i; fin_cases j
  simpa using c0

end ArtinGaloisProofs.F8B_hecke
