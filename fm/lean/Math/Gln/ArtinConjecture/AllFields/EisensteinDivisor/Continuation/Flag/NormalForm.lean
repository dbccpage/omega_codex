import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Flag.Parameters
namespace ArtinAllFields.EisensteinContinuation₃.FlagBlowupChart
open IsLocalRing Matrix
variable {B Λ : Type} [CommRing B] [CommRing Λ] [IsLocalRing B] {h : ℕ}

structure Form (π : B →+* Λ) (N : Ideal B) (y : Fin h → B) (p : B) where
  (q y₁ y₂ r₁ r₂ ω : B)
  U : Fin 3 → B
  𝔢 : Ideal B
  onto : Function.Surjective π
  pow : ∃ e, q = p ^ (e + 1)
  coord : IsCoord (π ∘ Sum.elim y ![p, r₁, r₂, ω])
  y₁_eq : ∃ c : Fin h → B, ∑ i, c i * y i = y₁ ∧ ∃ i, IsUnit (c i)
  y₂_mem : y₂ ∈ ideal y
  eis : ∀ b, b ∈ N ⊔ ideal U ↔ π b ∈ Ideal.span {π (y₁ * r₂ - y₂ * r₁), π (r₂ + ω * (y₁ + q))}
  rel₁ : y₁ * U 0 + r₁ * U 1 ∈ N ⊔ ideal U * ideal U
  rel₂ : y₂ * U 0 + r₂ * U 1 ∈ N ⊔ ideal U * ideal U
  rel₃ : -y₂ * U 1 + (y₁ + q) * U 2 ∈ N ⊔ ideal U * ideal U
  prime : 𝔢.IsPrime
  le : N ≤ 𝔢
  not_le : ¬ ideal U ≤ 𝔢
  contains : ∀ b ∈ 𝔢, q * b ∈ N ⊔ ideal U ⊔ ideal y
  coll : ideal y ≤ 𝔢 ⊔ ideal U
  det : ∃ l ∈ 𝔢 ⊔ ideal U, y₁ * r₂ - y₂ * r₁ - q * l ∈ 𝔢 ⊔ ideal U * ideal U
  gen : U 0 ∈ Ideal.span {y₁, y₂} ⊔ (𝔢 ⊔ maximalIdeal B * ideal U)

namespace Form
variable {π : B →+* Λ} {N : Ideal B} {y : Fin h → B} {p : B} (n : Form π N y p)

theorem y₁_mem : n.y₁ ∈ ideal y := let ⟨c, e, _⟩ := n.y₁_eq; Ideal.mem_span_range_iff_exists_fun.2 ⟨c, e⟩
theorem L_mem : n.y₁ * n.r₂ - n.y₂ * n.r₁ ∈ N ⊔ ideal n.U := (n.eis _).2 (Ideal.subset_span (.inl rfl))
theorem L'_mem : n.r₂ + n.ω * (n.y₁ + n.q) ∈ N ⊔ ideal n.U := (n.eis _).2 (Ideal.subset_span (.inr rfl))
theorem ker_le : RingHom.ker π ≤ N ⊔ ideal n.U := fun b (hb : π b = 0) => (n.eis b).2 (hb ▸ zero_mem _)

def ev : Ideal B := N ⊔ ideal n.U ⊔ ideal y

def vertex : Ideal B := Ideal.span {n.r₁, n.ω} ⊔ n.ev

theorem U_le : ideal n.U ≤ n.ev := le_sup_right.trans le_sup_left
theorem y_le : ideal y ≤ n.ev := le_sup_right
theorem r₂_mem : n.r₂ + n.q * n.ω ∈ n.ev := by
  convert n.ev.sub_mem (Ideal.mem_sup_left n.L'_mem) (n.ev.mul_mem_left n.ω (n.y_le n.y₁_mem)) using 1
  ring
end ArtinAllFields.EisensteinContinuation₃.FlagBlowupChart.Form
