import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.CoordinateContinuity
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.HomomorphismLifting
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftingAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Function Gal

section
variable {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R)

theorem gmul_mk_one_right (g : El n R) (e : Fin n → R) : groupLaw₂ t g ⟨1, e⟩ = ⟨g.y, fun j => g.e j + g.a t j * e j⟩ := by
  refine El.ext (by simp) (funext fun j => ?_)
  simp only [groupLaw₂, El.a, (defect_one t j g.y).2, minor_one]; ring

theorem gmul_mk_one_left (g : El n R) (e : Fin n → R) : groupLaw₂ t ⟨1, e⟩ g = ⟨g.y, fun j => g.e j + g.a t j * e j⟩ := by
  refine El.ext (by simp) (funext fun j => ?_)
  simp only [groupLaw₂, El.a, (defect_one t j g.y).1, minor_one]; ring

theorem e1_e1 (a b : Fin n → R) (h : ∀ j, a j * b j = 0) : groupLaw₂ t ⟨1, a⟩ ⟨1, b⟩ = ⟨1, a + b⟩ := by
  rw [gmul_mk_one_right]
  refine El.ext rfl (funext fun j => ?_)
  simp only [El.a, minor_one, Pi.add_apply]
  linear_combination (-t j) * h j

theorem gt_e1_comm (e : Fin n → R) (x : TriangularMonoid t) : TriangularMonoid.of t ⟨1, e⟩ * x = x * TriangularMonoid.of t ⟨1, e⟩ := by
  obtain ⟨g, rfl⟩ := (TriangularMonoid.of t).surjective x
  rw [← TriangularMonoid.of_groupMul, ← TriangularMonoid.of_groupMul, gmul_mk_one_right, gmul_mk_one_left]

variable {V : Type} [AddCommGroup V] (ε : V →+ R)

def centralUnit (sq : ∀ a b, ε a * ε b = 0) (m : Fin n → V) : (TriangularMonoid t)ˣ where
  val := TriangularMonoid.of t ⟨1, ε ∘ m⟩
  inv := TriangularMonoid.of t ⟨1, ε ∘ (-m)⟩
  val_inv := by
    rw [← TriangularMonoid.of_groupMul, e1_e1 t (ε ∘ m) (ε ∘ (-m)) fun j => sq _ _]
    refine congrArg _ (El.ext rfl (funext fun j => ?_))
    simp
  inv_val := by
    rw [← TriangularMonoid.of_groupMul, e1_e1 t (ε ∘ (-m)) (ε ∘ m) fun j => sq _ _]
    refine congrArg _ (El.ext rfl (funext fun j => ?_))
    simp

theorem centralUnit_val (sq : ∀ a b, ε a * ε b = 0) (m : Fin n → V) : (centralUnit t ε sq m).val = TriangularMonoid.of t ⟨1, ε ∘ m⟩ := rfl

theorem centralUnit_mul (sq : ∀ a b, ε a * ε b = 0) (a b : Fin n → V) : centralUnit t ε sq a * centralUnit t ε sq b = centralUnit t ε sq (a + b) := by
  refine Units.ext ?_
  rw [Units.val_mul, centralUnit_val, centralUnit_val, centralUnit_val, ← TriangularMonoid.of_groupMul, e1_e1 t (ε ∘ a) (ε ∘ b) fun j => sq _ _]
  refine congrArg _ (El.ext rfl (funext fun j => ?_))
  simp

theorem centralUnit_comm (sq : ∀ a b, ε a * ε b = 0) (m : Fin n → V) (g : (TriangularMonoid t)ˣ) : centralUnit t ε sq m * g = g * centralUnit t ε sq m :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, centralUnit_val, gt_e1_comm])

theorem centralUnit_injective (sq : ∀ a b, ε a * ε b = 0) (inj : Injective ε) : Injective (centralUnit t ε sq) := by
  intro a b h
  have h' := congrArg (fun g : (TriangularMonoid t)ˣ => ((TriangularMonoid.of t).symm g.val).e) h
  simp only [centralUnit_val, Equiv.symm_apply_apply] at h'
  funext j
  exact inj (congrFun h' j)
end

end ArtinAllFieldsProofs.LiftingAtP
