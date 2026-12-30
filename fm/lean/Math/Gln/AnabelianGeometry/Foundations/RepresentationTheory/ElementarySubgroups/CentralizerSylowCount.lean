import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.SylowConjugateCount
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.CentralizerSylow

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Subgroup

theorem inv_mul_mul_pow_eq {G : Type} [Group G] (x y : G) (n : ℕ) :
    (x⁻¹ * y * x) ^ n = x⁻¹ * y ^ n * x := by
  have := conj_pow (a := x⁻¹) (b := y) (i := n)
  simpa using this

theorem conj_regular_part_eq_of_mem_centralizerSylow {G : Type} [Group G] [Finite G] (q : ℕ) [Fact q.Prime] (k M e : ℕ)
    (hKM : q ^ k * M = Nat.card G) (hcop : Nat.Coprime q M)
    (he1 : ∀ a : G, a ^ M = 1 → a ^ e = a) (he2 : ∀ b : G, b ^ (q ^ k) = 1 → b ^ e = 1)
    (s : G) (hs : s ^ M = 1) (x y : G) (hx : s⁻¹ * (x⁻¹ * y * x) ∈ CentralizerSylow q s) :
    x⁻¹ * y ^ e * x = s := by
  set b := s⁻¹ * (x⁻¹ * y * x) with hb
  have hz : x⁻¹ * y * x = s * b := by rw [hb, mul_inv_cancel_left]
  rw [← inv_mul_mul_pow_eq, hz, (commute_of_mem_centralizerSylow q s b hx).mul_pow, he1 s hs,
    he2 b (pow_prime_pow_eq_one_of_mem_centralizerSylow q k M hKM hcop s b hx), mul_one]

theorem card_conj_centralizerSylow_eq_mul_not_dvd {G : Type} [Group G] [Finite G] (q : ℕ) [Fact q.Prime] (k M e f : ℕ)
    (hKM : q ^ k * M = Nat.card G) (hcop : Nat.Coprime q M)
    (he1 : ∀ a : G, a ^ M = 1 → a ^ e = a) (he2 : ∀ b : G, b ^ (q ^ k) = 1 → b ^ e = 1)
    (hf : ∀ y : G, (y ^ f) ^ (q ^ k) = 1) (hef : ∀ y : G, y ^ e * y ^ f = y)
    (s : G) (hs : s ^ M = 1) (x0 y : G) (h0 : x0⁻¹ * y ^ e * x0 = s) :
    ∃ F : ℕ, Nat.card {x : G // s⁻¹ * (x⁻¹ * y * x) ∈ CentralizerSylow q s} =
      Nat.card (CentralizerSylow q s) * F ∧ ¬ q ∣ F := by
  set z := x0⁻¹ * y * x0 with hzdef
  have hze : z ^ e = s := by rw [hzdef, inv_mul_mul_pow_eq]; exact h0
  set u := z ^ f with hudef
  have hzu : z = s * u := by rw [← hze]; exact (hef z).symm
  have huC : u ∈ centralizer {s} := by
    rw [mem_centralizer_singleton_iff, ← hze]
    exact (Commute.pow_pow_self z f e).eq
  set P := (Classical.arbitrary (Sylow q (centralizer {s})) : Sylow q (centralizer {s})) with hP
  have hu1 : (⟨u, huC⟩ : centralizer {s}) ^ (q ^ k) = 1 := Subtype.ext (by simpa using hf z)
  obtain ⟨F, hF, hFq⟩ := card_conj_mem_sylow_eq_card_mul_not_dvd q P ⟨u, huC⟩ k hu1
  refine ⟨F, ?_, hFq⟩
  rw [card_centralizerSylow, ← hF]
  have key : ∀ c : G, c ∈ centralizer {s} →
      s⁻¹ * ((x0 * c)⁻¹ * y * (x0 * c)) = c⁻¹ * u * c := by
    intro c hc
    have hc1 : c * s = s * c := mem_centralizer_singleton_iff.1 hc
    have hc' : c⁻¹ * s = s * c⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hc1, mul_assoc, mul_inv_cancel, mul_one]
    rw [show (x0 * c)⁻¹ * y * (x0 * c) = c⁻¹ * z * c by rw [hzdef]; group, hzu,
      show c⁻¹ * (s * u) * c = (c⁻¹ * s) * u * c by group, hc']
    group
  have memC : ∀ x : G, s⁻¹ * (x⁻¹ * y * x) ∈ CentralizerSylow q s → x0⁻¹ * x ∈ centralizer {s} := by
    intro x hx
    have hx1 := conj_regular_part_eq_of_mem_centralizerSylow q k M e hKM hcop he1 he2 s hs x y hx
    rw [mem_centralizer_singleton_iff]
    calc x0⁻¹ * x * s = x0⁻¹ * x * (x⁻¹ * y ^ e * x) := by rw [hx1]
      _ = (x0⁻¹ * y ^ e * x0) * (x0⁻¹ * x) := by group
      _ = s * (x0⁻¹ * x) := by rw [h0]
  have coe3 : ∀ c : centralizer {s}, ((c⁻¹ * ⟨u, huC⟩ * c : centralizer {s}) : G) =
      (c : G)⁻¹ * u * c := fun c => rfl
  exact Nat.card_congr
    { toFun := fun x => ⟨⟨x0⁻¹ * x.1, memC x.1 x.2⟩, by
        rw [← coe_mem_centralizerSylow_iff, coe3]
        have := key (x0⁻¹ * x.1) (memC x.1 x.2)
        rw [mul_inv_cancel_left] at this
        rw [← this]; exact x.2⟩
      invFun := fun c => ⟨x0 * c.1, by
        rw [key c.1 c.1.2, ← coe3, coe_mem_centralizerSylow_iff]; exact c.2⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun c => Subtype.ext (Subtype.ext (by simp)) }

end GreenBrauerCharacters
end G
end PadicSections
