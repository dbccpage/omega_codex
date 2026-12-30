import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q

section A
variable {Pk Ph WK : Type} [CommRing Pk] [Field Ph] [CommRing WK] (π : Pk →+* Ph) (c : Pk →+* WK) (e : Pk)

def CoeffCombination {I : Type} [Fintype I] (g : I → WK) (v : I → Pk) : WK := ∑ p, c (v p) * g p

theorem coeffCombination_mul {I : Type} [Fintype I] (g : I → WK) (a : Pk) (v : I → Pk) :
    CoeffCombination c g (fun p => a * v p) = c a * CoeffCombination c g v := by
  unfold CoeffCombination; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [map_mul]; ring

theorem coeffCombination_zero {I : Type} [Fintype I] (g : I → WK) : CoeffCombination c g (fun _ => (0 : Pk)) = 0 := by
  simp [CoeffCombination]

theorem proj_eq_iff_idempotent_mul_coeffCombination_eq (hπe : ∀ x, π x = 0 ↔ e * x = 0) {I : Type} [Fintype I] (g : I → WK)
    (hinj : ∀ v, CoeffCombination c g v = 0 → v = 0) (v w : I → Pk) :
    (fun p => π (v p)) = (fun p => π (w p)) ↔ c e * CoeffCombination c g v = c e * CoeffCombination c g w := by
  have key : c e * CoeffCombination c g v - c e * CoeffCombination c g w = CoeffCombination c g (fun p => e * (v p - w p)) := by
    unfold CoeffCombination; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [map_mul, map_sub]; ring
  constructor
  · intro h
    rw [← sub_eq_zero, key]
    have h0 : (fun p => e * (v p - w p)) = fun _ => 0 := funext fun p =>
      (hπe _).1 (by rw [map_sub, sub_eq_zero]; exact congrFun h p)
    rw [h0, coeffCombination_zero]
  · intro h
    rw [← sub_eq_zero, key] at h
    have h2 := hinj _ h
    funext p
    have h3 := congrFun h2 p
    rw [← sub_eq_zero, ← map_sub]
    exact (hπe _).2 h3

theorem exists_lift_of_mem_systemKernel (hs : Function.Surjective π) (hπe : ∀ x, π x = 0 ↔ e * x = 0) (he1 : π e = 1)
    {I : Type} [Fintype I] (E : Set (I → Pk)) (w : I → Ph) (hw : w ∈ SystemKernel₂ π E) :
    ∃ v : I → Pk, (∀ r0 ∈ E, ∑ i, r0 i * v i = 0) ∧ ∀ i, π (v i) = w i := by
  choose v0 hv0 using fun i => hs (w i)
  refine ⟨fun i => e * v0 i, fun r0 hr0 => ?_, fun i => ?_⟩
  · have h1 : π (∑ i, r0 i * v0 i) = 0 := by
      rw [map_sum]; simp only [map_mul, hv0]; exact hw r0 hr0
    rw [hπe, Finset.mul_sum] at h1
    rw [← h1]; exact Finset.sum_congr rfl fun i _ => by ring
  · rw [map_mul, he1, hv0, one_mul]

theorem proj_mem_systemKernel {I : Type} [Fintype I] (E : Set (I → Pk)) (v : I → Pk)
    (hv : ∀ r0 ∈ E, ∑ i, r0 i * v i = 0) : (fun i => π (v i)) ∈ SystemKernel₂ π E := by
  intro r0 hr0
  have := congrArg π (hv r0 hr0)
  rw [map_sum, map_zero] at this
  simpa only [map_mul] using this

theorem smul_mem_systemKernel_proj {I : Type} [Fintype I] (E : Set (I → Pk)) (w : I → Ph) (a : Ph)
    (hw : w ∈ SystemKernel₂ π E) : a • w ∈ SystemKernel₂ π E := by
  intro r0 hr0
  have := hw r0 hr0
  simp only [Pi.smul_apply, smul_eq_mul]
  calc ∑ i, π (r0 i) * (a * w i) = a * ∑ i, π (r0 i) * w i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [this, mul_zero]

theorem coeffCombination_structure_constants {IA IB IC : Type} [Fintype IA] [Fintype IB] [Fintype IC] (gA : IA → WK) (gB : IB → WK) (gC : IC → WK)
    (μ : IA → IB → IC → Pk) (hμ : ∀ a b, gA a * gB b = CoeffCombination c gC (μ a b)) (x : IA → Pk) (y : IB → Pk) :
    CoeffCombination c gC (fun cc => ∑ a, ∑ b, μ a b cc * x a * y b) = CoeffCombination c gA x * CoeffCombination c gB y := by
  rw [CoeffCombination, CoeffCombination, CoeffCombination, Finset.sum_mul_sum]
  simp only [map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [show c (x a) * gA a * (c (y b) * gB b) = c (x a) * c (y b) * (gA a * gB b) by ring, hμ, CoeffCombination, Finset.mul_sum]
  exact Finset.sum_congr rfl fun cc _ => by ring

end A
end PadicSections.G.LocalCurveModels.Q
