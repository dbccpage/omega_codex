import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.ThreeClauses

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open Filter ProPGrothendieck.SurfaceGroupOuterActions
open scoped Matrix
theorem polynomial_two_of_hom {p : ℕ} [Fact p.Prime] {X : Fr p} {O : Subgroup X.Q} {f : X.F} (h : C.IsZeroExtendedHom O f) : SurfaceGroupOuterActions.IsKilledByAugmentationPower O 2 f := by
  refine ⟨h.1, fun l hl m => ?_⟩
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hl
  have hx : x ∈ O := m x (by simp)
  have hy : y ∈ O := m y (by simp)
  funext z
  change f (y * (x * z)) - f (x * z) - (f (y * z) - f z) = 0
  by_cases hz : z ∈ O
  · rw [h.2.2 y hy _ (mul_mem hx hz), h.2.2 y hy z hz]; ring
  · have h1 : x * z ∉ O := by rwa [mul_mem_cancel_left hx]
    rw [h.2.1 _ h1, h.2.1 z hz, h.2.1 (y * (x * z)) (by rwa [mul_mem_cancel_left hy]), h.2.1 (y * z) (by rwa [mul_mem_cancel_left hy])]; ring
theorem openImage_T0 : LogarithmFamilyExists → T0 := by
  intro ln p _ X d hd O hO
  obtain ⟨ν, n, cm, z⟩ := ln p X d hd
  obtain ⟨T, o, -⟩ := inducedOperatorExists_holds p X 0 ν n
  obtain ⟨-, r, ρ, φ, tf, hm⟩ := (C.layerCohomology_holds.1 p X O).2 hO
  obtain ⟨-, -, -, -, -, inj, sp, -⟩ := C.layerCohomology_holds.2 p X _ ρ φ O tf hm
  obtain ⟨l, w, -, -, mb⟩ := metabelian_and_weightsZeroOne_and_noFixedCyclicClass.1 p X ν T n cm o O 2 hO.1
  have h0 : ∀ c, ν _ ρ *ᵥ c = 0 := fun c => inj (by
    have hf := (sp _).1 ⟨c, rfl⟩
    funext v
    have e : cb φ 0 v = 0 := by simp [cb]
    rw [e]
    by_cases hv : v ∈ O
    · rw [← o _ ρ φ tf c]
      exact (mb _ (polynomial_two_of_hom hf) hf.2.1).1 (Algebra.subset_adjoin ⟨hf.1.comp continuous_subtype_val, fun a b => hf.2.2 _ a.2 _ b.2⟩) v hv
    · exact ((sp _).1 ⟨_, rfl⟩).2.1 v hv)
  have h1 : ν _ ρ = 0 := Matrix.ext fun i k => by simpa using congrFun (h0 (Pi.single k 1)) i
  obtain ⟨k, hk⟩ := (z _ ρ tf.1 h1).exists
  refine ⟨k, fun f hf q => ?_⟩
  obtain ⟨c, rfl⟩ := (sp f).2 hf
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := (tf.2 i).2 (d ^ p ^ k) (X.κ (d ^ p ^ k) q)
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply, hk] at h2
  rw [h2]
  simp [Matrix.one_apply]
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
