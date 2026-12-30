import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.ProjectorNormCriterion

namespace AbsoluteGrothendieck.UniformWeights.TensorInduction₃
open PiTensorProduct
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {B : Type} [AddCommGroup B] [Module (ZMod p) B]

theorem tensorPower_map_eq_zero_of_factor_eq_zero {A : Type} [AddCommGroup A] [Module (ZMod p) A] (f : ZMod p → A →ₗ[ZMod p] B)
    (q : ZMod p) (hq : f q = 0) : map f = (0 : primeTensorPower p A →ₗ[ZMod p] primeTensorPower p B) := by
  classical
  apply PiTensorProduct.ext; apply MultilinearMap.ext; intro b
  simp only [LinearMap.compMultilinearMap_apply, map_tprod, LinearMap.zero_apply]
  exact (PiTensorProduct.tprod (ZMod p)).map_coord_zero q (by rw [hq, LinearMap.zero_apply])

def tensorPowerProjector (e : Module.End (ZMod p) B) (S : Finset (ZMod p)) : Module.End (ZMod p) (primeTensorPower p B) :=
  map (fun q => if q ∈ S then e else 1 - e)

variable (e : Module.End (ZMod p) B)

theorem tensorPowerProjector_mul (he : e * e = e) (S T : Finset (ZMod p)) :
    tensorPowerProjector e S * tensorPowerProjector e T = if S = T then tensorPowerProjector e S else 0 := by
  classical
  have h1 : (1 - e) * (1 - e) = 1 - e := by
    rw [sub_mul, mul_sub, mul_sub, he]; simp
  have h2 : e * (1 - e) = 0 := by rw [mul_sub, he]; simp
  have h3 : (1 - e) * e = 0 := by rw [sub_mul, he]; simp
  rw [tensorPowerProjector, tensorPowerProjector, ← PiTensorProduct.map_mul]
  split_ifs with hST
  · subst hST
    congr 1; funext q
    split_ifs
    · exact he
    · exact h1
  · obtain ⟨q, hq⟩ : ∃ q, ¬ (q ∈ S ↔ q ∈ T) := by
      by_contra h
      push Not at h
      exact hST (Finset.ext h)
    apply tensorPower_map_eq_zero_of_factor_eq_zero _ q
    by_cases hS : q ∈ S
    · have hT : q ∉ T := fun hT => hq ⟨fun _ => hT, fun _ => hS⟩
      simp [hS, hT, h2]
    · have hT : q ∈ T := by by_contra hT; exact hq ⟨fun h => absurd h hS, fun h => absurd h hT⟩
      simp [hS, hT, h3]

theorem sum_tensorPowerProjector : ∑ S : Finset (ZMod p), tensorPowerProjector e S = 1 := by
  classical
  have h := (mapMultilinear (ZMod p) (fun _ : ZMod p => B) (fun _ : ZMod p => B)).map_add_univ
    (fun _ => e) (fun _ => 1 - e)
  simp only [mapMultilinear_apply] at h
  have h0 : (fun _ : ZMod p => e) + (fun _ : ZMod p => 1 - e) = fun _ => 1 := by
    funext q; simp
  rw [h0, PiTensorProduct.map_one] at h
  rw [h]
  rfl

theorem P_flag (X : ZMod p → Module.End (ZMod p) B) (hX : ∀ q, (1 - e) * X q * e = 0)
    (S S' : Finset (ZMod p)) (h : ¬ S ⊆ S') : tensorPowerProjector e S' * map X * tensorPowerProjector e S = 0 := by
  classical
  rw [tensorPowerProjector, tensorPowerProjector, ← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  obtain ⟨q, hq, hq'⟩ := Finset.not_subset.1 h
  apply tensorPower_map_eq_zero_of_factor_eq_zero _ q
  simp [hq, hq', hX q]

def tensorPowerShift (c : ZMod p) : Module.End (ZMod p) (primeTensorPower p B) :=
  (reindex (ZMod p) (fun _ : ZMod p => B) (Equiv.addRight c)).toLinearMap

theorem tensorPowerShift_mul_tensorPowerProjector (c : ZMod p) (S : Finset (ZMod p)) : tensorPowerShift c * tensorPowerProjector e S = tensorPowerProjector e (translateFinsetZMod c S) * tensorPowerShift c := by
  classical
  have h := map_comp_reindex_eq (R := ZMod p) (s := fun _ : ZMod p => B) (t := fun _ : ZMod p => B)
    (fun q => if q ∈ S then e else 1 - e) (Equiv.addRight c)
  have hs : (fun i => if (Equiv.addRight c).symm i ∈ S then e else 1 - e) =
      fun i => if i ∈ translateFinsetZMod c S then e else 1 - e := by
    funext i
    have : (Equiv.addRight c).symm i = i - c := Equiv.symm_apply_eq _ |>.2 (by simp)
    rw [this]; simp only [mem_translateFinsetZMod]
  rw [hs] at h
  exact h.symm

theorem tensorPowerProjector_mul_tensorPowerShift (c : ZMod p) (S : Finset (ZMod p)) : tensorPowerProjector e S * tensorPowerShift c = tensorPowerShift c * tensorPowerProjector e (translateFinsetZMod (-c) S) := by
  rw [tensorPowerShift_mul_tensorPowerProjector, translateFinsetZMod_translateFinsetZMod, neg_add_cancel, translateFinsetZMod_zero]

variable {G : Type} [Group G] {U : Subgroup G} (F : normalisedCyclicCharacter p G U) (r : Representation (ZMod p) U B)

theorem tensorInduction_eq_mul_map (g : G) : tensorInducedRep F r g = tensorPowerShift (F.χ g) * map (fun q => r (sectionCocycle F g q)) := rfl

theorem sub_sh (c : ZMod p) (S S' : Finset (ZMod p)) : translateFinsetZMod c S ⊆ S' ↔ S ⊆ translateFinsetZMod (-c) S' := by
  constructor
  · intro h a ha
    rw [mem_translateFinsetZMod, sub_neg_eq_add]
    exact h ((mem_translateFinsetZMod _ _ _).2 (by simpa using ha))
  · intro h a ha
    rw [mem_translateFinsetZMod] at ha
    have := (mem_translateFinsetZMod _ _ _).1 (h ha)
    simpa using this

theorem projector_mul_tensorInduction_mul_projector_eq_zero (hr : ∀ u : U, (1 - e) * r u * e = 0) (g : G) (S S' : Finset (ZMod p))
    (h : ¬ translateFinsetZMod (F.χ g) S ⊆ S') : tensorPowerProjector e S' * tensorInducedRep F r g * tensorPowerProjector e S = 0 := by
  rw [tensorInduction_eq_mul_map, ← mul_assoc, tensorPowerProjector_mul_tensorPowerShift, mul_assoc, mul_assoc, ← mul_assoc (tensorPowerProjector e _),
    P_flag e _ (fun q => hr _) S _ (by rwa [← sub_sh]), mul_zero]

end
end AbsoluteGrothendieck.UniformWeights.TensorInduction₃
