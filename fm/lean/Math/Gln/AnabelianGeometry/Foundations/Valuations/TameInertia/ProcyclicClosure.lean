import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.InertiaClosed
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.ProRPartOfInertia

noncomputable section

namespace PadicSections
namespace G
namespace ClosureOfAutomorphismPowers

variable {C : Type} [Field C]

def R (a : HE.Cl C) : Set (HE.Cl C) := (minpoly C a).rootSet (HE.Cl C)

theorem mem_R_self (a : HE.Cl C) : a ∈ R a := by
  rw [R, Polynomial.mem_rootSet]
  exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral a), minpoly.aeval C a⟩

theorem map_R (g : HE.GK C) {a x : HE.Cl C} (hx : x ∈ R a) : g x ∈ R a := by
  rw [R, Polynomial.mem_rootSet] at *
  refine ⟨hx.1, ?_⟩
  rw [show g x = (g : HE.Cl C →ₐ[C] HE.Cl C) x from rfl, Polynomial.aeval_algHom_apply, hx.2,
    map_zero]

theorem approx {σ z : HE.GK C} (hz : z ∈ closure (Subgroup.zpowers σ : Set (HE.GK C)))
    (a : HE.Cl C) : ∃ j : ℤ, ∀ x ∈ R a, z x = (σ ^ j) x := by
  have : Finite (R a) := (Polynomial.rootSet_finite _ _).to_subtype
  have : FiniteDimensional C (IntermediateField.adjoin C (R a)) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  obtain ⟨j, hj⟩ := exists_inv_mul_zpow_mem_of_mem_closure hz _ (IntermediateField.adjoin C (R a)).fixingSubgroup_isOpen
  refine ⟨j, fun x hx => ?_⟩
  have h := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hj x
    (IntermediateField.subset_adjoin C _ hx)
  have h2 : z.symm ((σ ^ j) x) = x := h
  rw [AlgEquiv.symm_apply_eq] at h2
  exact h2.symm

theorem zpow_fix (h : HE.GK C) (a : HE.Cl C) (ha : h a = a) : ∀ m : ℤ, (h ^ m) a = a := by
  intro m
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, AlgEquiv.mul_apply, ha, ih]
  | pred i ih =>
      rw [zpow_sub_one, AlgEquiv.mul_apply]
      have : h⁻¹ a = a := by
        conv_lhs => rw [← ha]
        exact h.symm_apply_apply a
      rw [this, ih]

theorem pow_on_R {σ z : HE.GK C} {a : HE.Cl C} {j : ℤ} (hj : ∀ x ∈ R a, z x = (σ ^ j) x) :
    ∀ m : ℕ, ∀ x ∈ R a, (z ^ m) x = ((σ ^ j) ^ m) x := by
  intro m
  induction m with
  | zero => intro x _; simp
  | succ m ih =>
      intro x hx
      rw [pow_succ, AlgEquiv.mul_apply, hj x hx, ih _ (map_R _ hx), pow_succ, AlgEquiv.mul_apply]

theorem isProPrimeElement_of_mem_closure_zpowers {r : ℕ} {σ z : HE.GK C} (hσ : IsProPrimeElement r (σ : GaloisClosureAutGroup C (HE.Cl C)))
    (hz : z ∈ closure (Subgroup.zpowers σ : Set (HE.GK C))) :
    IsProPrimeElement r (z : GaloisClosureAutGroup C (HE.Cl C)) := by
  intro a
  obtain ⟨j, hj⟩ := approx hz a
  obtain ⟨k, hk⟩ := hσ a
  refine ⟨k, ?_⟩
  show (z ^ (r ^ k)) a = a
  rw [pow_on_R hj _ a (mem_R_self a), ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
    zpow_natCast]
  exact zpow_fix _ a hk j

theorem comm {σ z g : HE.GK C} (hg : Commute g σ)
    (hz : z ∈ closure (Subgroup.zpowers σ : Set (HE.GK C))) : Commute g z := by
  ext a
  obtain ⟨j, hj⟩ := approx hz a
  show g (z a) = z (g a)
  rw [hj a (mem_R_self a), hj (g a) (map_R g (mem_R_self a))]
  have := (hg.zpow_right j).eq
  exact congrArg (fun f : HE.GK C => f a) this

end ClosureOfAutomorphismPowers
end G
end PadicSections
