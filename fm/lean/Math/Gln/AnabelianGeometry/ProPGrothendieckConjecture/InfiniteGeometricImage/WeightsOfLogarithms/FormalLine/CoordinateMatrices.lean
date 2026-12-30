import Mathlib

namespace ProPGrothendieck.SO.F
open Matrix
variable {R I : Type} [CommRing R] [Fintype I] [DecidableEq I] (i₀ i₁ : I)
abbrev twoPointComplement : Type := {i : I // i ≠ i₀ ∧ i ≠ i₁}
def coordinateProjectionMatrix (η : I → R) : Matrix (twoPointComplement i₀ i₁) I R := of fun i j => (if j = i.1 then 1 else 0) - if j = i₀ then η i.1 else 0
def coordinateSectionMatrix (r : I → R) (ρ : R) : Matrix I (twoPointComplement i₀ i₁) R := of fun j i => (if j = i.1 then 1 else 0) - if j = i₁ then ρ * r i.1 else 0
theorem coordinateProjection_mul_coordinateSection (ne : i₀ ≠ i₁) {r η : I → R} {ρ : R} (h1 : r i₁ = ρ) (h2 : ρ * ρ = 1) (h3 : η i₀ = 1) (h4 : r ⬝ᵥ η = 0) :
    coordinateProjectionMatrix i₀ i₁ η *ᵥ η = 0 ∧ coordinateProjectionMatrix i₀ i₁ η * coordinateSectionMatrix i₀ i₁ r ρ = 1 ∧ (∀ w, r ⬝ᵥ (coordinateSectionMatrix i₀ i₁ r ρ *ᵥ w) = 0) ∧ ∀ v, r ⬝ᵥ v = 0 → v = coordinateSectionMatrix i₀ i₁ r ρ *ᵥ (coordinateProjectionMatrix i₀ i₁ η *ᵥ v) + v i₀ • η := by
  have q (v i) : (coordinateProjectionMatrix i₀ i₁ η *ᵥ v) i = v i.1 - η i.1 * v i₀ := by simp [coordinateProjectionMatrix, mulVec, dotProduct, sub_mul]
  have o (w) : r ⬝ᵥ (coordinateSectionMatrix i₀ i₁ r ρ *ᵥ w) = 0 := by
    rw [dotProduct_mulVec, show r ᵥ* coordinateSectionMatrix i₀ i₁ r ρ = 0 from funext fun i => by simp [coordinateSectionMatrix, vecMul, dotProduct, mul_sub, h1, ← mul_assoc, h2], zero_dotProduct]
  refine ⟨funext fun i => by simp [q, h3], ext fun i j => (q (coordinateSectionMatrix i₀ i₁ r ρ · j) i).trans (by simp [coordinateSectionMatrix, one_apply, ne, i.2.2, j.2.1.symm, Subtype.ext_iff]), o, fun v h => sub_eq_zero.1 ?_⟩
  have z : r ⬝ᵥ (v - (coordinateSectionMatrix i₀ i₁ r ρ *ᵥ (coordinateProjectionMatrix i₀ i₁ η *ᵥ v) + v i₀ • η)) = 0 := by simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, h, o, h4]; simp
  have a (j) (n : j ≠ i₁) : (v - (coordinateSectionMatrix i₀ i₁ r ρ *ᵥ (coordinateProjectionMatrix i₀ i₁ η *ᵥ v) + v i₀ • η)) j = 0 := by
    rw [Pi.sub_apply, Pi.add_apply, mulVec, dotProduct]
    by_cases e : j = i₀
    · rw [Finset.sum_eq_zero fun i _ => by simp [coordinateSectionMatrix, e, ne, i.2.1.symm]]; simp [e, h3]
    · rw [Finset.sum_eq_single ⟨j, e, n⟩ (fun i _ b => by simp [coordinateSectionMatrix, n, show j ≠ i.1 from fun c => b (Subtype.ext c.symm)]) (by simp), q]; simp [coordinateSectionMatrix, n, mul_comm]
  generalize v - _ = y at z a
  rw [dotProduct, Finset.sum_eq_single i₁ (fun j _ n => by rw [a j n, mul_zero]) (by simp), h1] at z
  exact funext fun j => (em (j = i₁)).elim (fun e => by rw [e, ← one_mul (y _), ← h2, mul_assoc, z, mul_zero]; rfl) (a j)
omit [Fintype I] in
theorem coordinateProjectionMatrix_map {S : Type} [CommRing S] (f : R →+* S) (η : I → R) : (coordinateProjectionMatrix i₀ i₁ η).map f = coordinateProjectionMatrix i₀ i₁ (f ∘ η) := ext fun _ _ => by simp [coordinateProjectionMatrix, apply_ite f]
omit [Fintype I] in
theorem coordinateSectionMatrix_map {S : Type} [CommRing S] (f : R →+* S) (r : I → R) (ρ : R) : (coordinateSectionMatrix i₀ i₁ r ρ).map f = coordinateSectionMatrix i₀ i₁ (f ∘ r) (f ρ) := ext fun _ _ => by simp [coordinateSectionMatrix, apply_ite f]
end ProPGrothendieck.SO.F
