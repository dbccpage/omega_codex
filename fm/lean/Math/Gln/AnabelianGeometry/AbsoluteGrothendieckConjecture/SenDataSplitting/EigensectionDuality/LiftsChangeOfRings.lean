import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Statement

namespace AbsoluteGrothendieck.W71.EigensectionDuality₂
open Matrix
noncomputable section
variable {Z S : Type} [CommRing Z] [CommRing S] {g n R : ℕ} (θ : Z →+* S) {Dm : ProPSurfaceGroupDuality.Gen g n → Fin R → Z}
  {N : Fin R → ProPSurfaceGroupDuality.Gen g n → Z}

def baseChangeSectionLift (N : Fin R → ProPSurfaceGroupDuality.Gen g n → Z) (v : Fin R → S) : ProPSurfaceGroupDuality.Gen g n → S := fun t => ∑ i, v i * θ (N i t)

theorem sum_baseChangeSectionLift_mul (hN : ∀ i r, ∑ t, N i t * Dm t r = if i = r then 1 else 0) (v : Fin R → S) (r : Fin R) :
    ∑ t, baseChangeSectionLift θ N v t * θ (Dm t r) = v r := by
  simp only [baseChangeSectionLift, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ i, ∑ t, v i * θ (N i t) * θ (Dm t r) = v i * θ (∑ t, N i t * Dm t r) := fun i => by
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [map_mul]; ring
  simp only [e, hN, apply_ite θ, map_one, map_zero, mul_ite, mul_one, mul_zero]
  simp

theorem bd_dotProduct_sectionLift (hN : ∀ i r, ∑ t, N i t * Dm t r = if i = r then 1 else 0) (uZ : ProPSurfaceGroupDuality.Gen g n → Zˣ)
    (eZ : Fin R → Z) (hd : ∀ t, (uZ t : Z) - 1 = ∑ r, Dm t r * eZ r) (uS : ProPSurfaceGroupDuality.Gen g n → Sˣ)
    (huS : ∀ t, (uS t : S) = θ (uZ t)) (v : Fin R → S) :
    ProPSurfaceGroupDuality.bd uS ⬝ᵥ baseChangeSectionLift θ N v = ∑ i, v i * θ (eZ i) := by
  have e1 : ∀ t, ProPSurfaceGroupDuality.bd uS t = ∑ r, θ (Dm t r) * θ (eZ r) := fun t => by
    rw [ProPSurfaceGroupDuality.bd, huS, ← map_one θ, ← map_sub, hd, map_sum]
    simp only [map_mul]
  have e2 : ∀ i, ∑ t, θ (N i t) * ∑ r, θ (Dm t r) * θ (eZ r) = θ (eZ i) := fun i => by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have e3 : ∀ r, ∑ t, θ (N i t) * (θ (Dm t r) * θ (eZ r)) = θ (∑ t, N i t * Dm t r) * θ (eZ r) := fun r => by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by rw [map_mul]; ring
    simp only [e3, hN, apply_ite θ, map_one, map_zero, ite_mul, one_mul, zero_mul]
    simp
  simp only [dotProduct, e1, baseChangeSectionLift, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e2 i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem comp_sectionLift {S' : Type} [CommRing S'] (φ : S →+* S') (v : Fin R → S) :
    φ ∘ baseChangeSectionLift θ N v = baseChangeSectionLift (φ.comp θ) N (φ ∘ v) := by
  funext t
  simp [baseChangeSectionLift, map_sum, map_mul]

end
end AbsoluteGrothendieck.W71.EigensectionDuality₂
