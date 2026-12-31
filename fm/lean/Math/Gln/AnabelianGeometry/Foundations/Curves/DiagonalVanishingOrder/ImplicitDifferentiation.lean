import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.CompositeSpecialization

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaVarieties.SpecializationComposition Finset

namespace ImplicitDifferentiationAtPlace

variable {Ω : Type} [Field Ω]

theorem to_add (s : Sp Ω) {a b a' b' : Ω} (h1 : s.SpecializesTo₂ a b) (h2 : s.SpecializesTo₂ a' b') : s.SpecializesTo₂ (a + a') (b + b') := by
  obtain ⟨ha, rfl⟩ := h1
  obtain ⟨ha', rfl⟩ := h2
  exact ⟨add_mem ha ha', by rw [← map_add]; rfl⟩

theorem to_neg (s : Sp Ω) {a b : Ω} (h1 : s.SpecializesTo₂ a b) : s.SpecializesTo₂ (-a) (-b) := by
  obtain ⟨ha, rfl⟩ := h1
  exact ⟨neg_mem ha, by rw [← map_neg]; rfl⟩

theorem to_nat (s : Sp Ω) (n : ℕ) : s.SpecializesTo₂ (n : Ω) (n : Ω) := by
  refine ⟨natCast_mem s.w n, ?_⟩
  have e : (⟨(n : Ω), natCast_mem s.w n⟩ : s.w) = (n : s.w) := by ext; simp
  rw [e, map_natCast]

theorem to_one (s : Sp Ω) : s.SpecializesTo₂ 1 1 := by simpa using to_nat s 1

theorem to_zero (s : Sp Ω) : s.SpecializesTo₂ 0 0 := by simpa using to_nat s 0

theorem to_pow (s : Sp Ω) {a b : Ω} (h : s.SpecializesTo₂ a b) (n : ℕ) : s.SpecializesTo₂ (a ^ n) (b ^ n) := by
  induction n with
  | zero => simpa using to_one s
  | succ n ih => rw [pow_succ, pow_succ]; exact to_mul s ih h

theorem to_sum {ι : Type} (s : Sp Ω) (S : Finset ι) (f g : ι → Ω) (h : ∀ i ∈ S, s.SpecializesTo₂ (f i) (g i)) :
    s.SpecializesTo₂ (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => simpa using to_zero s
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact to_add s (h a (mem_insert_self a S)) (ih fun i hi => h i (mem_insert_of_mem hi))

def P (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → Ω) (x y : Ω) : Ω := ∑ n ∈ S, c n * x ^ n.1 * y ^ n.2
def PartialDerivX (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → Ω) (x y : Ω) : Ω :=
  ∑ n ∈ S, c n * ((n.1 : Ω) * x ^ (n.1 - 1)) * y ^ n.2
def PartialDerivativeSecondVariable (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → Ω) (x y : Ω) : Ω :=
  ∑ n ∈ S, c n * x ^ n.1 * ((n.2 : Ω) * y ^ (n.2 - 1))

def GeomSumTwo (n : ℕ) (x y : Ω) : Ω := ∑ i ∈ range n, x ^ i * y ^ (n - 1 - i)

theorem G_mul (n : ℕ) (x y : Ω) : (x - y) * GeomSumTwo n x y = x ^ n - y ^ n :=
  (Commute.all x y).mul_geom_sum₂ n

theorem to_G (s : Sp Ω) {a₁ a₂ : Ω} (h : s.SpecializesTo₂ a₁ a₂) (h2 : s.SpecializesTo₂ a₂ a₂) (n : ℕ) :
    s.SpecializesTo₂ (GeomSumTwo n a₁ a₂) ((n : Ω) * a₂ ^ (n - 1)) := by
  rw [← geom_sum₂_self]
  exact to_sum s _ _ _ fun i _ => to_mul s (to_pow s h i) (to_pow s h2 _)

theorem to_implicit (s : Sp Ω) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → Ω) (hc : ∀ n ∈ S, s.SpecializesTo₂ (c n) (c n))
    {a₁ a₂ b₁ b₂ : Ω} (ha : s.SpecializesTo₂ a₁ a₂) (ha2 : s.SpecializesTo₂ a₂ a₂) (hb : s.SpecializesTo₂ b₁ b₂) (hb2 : s.SpecializesTo₂ b₂ b₂)
    (h1 : P S c a₁ b₁ = 0) (h2 : P S c a₂ b₂ = 0) (hy : PartialDerivativeSecondVariable S c a₂ b₂ ≠ 0) (hne : a₁ ≠ a₂) :
    s.SpecializesTo₂ ((b₁ - b₂) / (a₁ - a₂)) (-(PartialDerivX S c a₂ b₂) / PartialDerivativeSecondVariable S c a₂ b₂) := by
  set A := ∑ n ∈ S, c n * GeomSumTwo n.1 a₁ a₂ * b₁ ^ n.2 with hA
  set B := ∑ n ∈ S, c n * a₂ ^ n.1 * GeomSumTwo n.2 b₁ b₂ with hB
  have key : P S c a₁ b₁ - P S c a₂ b₂ = (a₁ - a₂) * A + (b₁ - b₂) * B := by
    simp only [P, hA, hB, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    have e1 := G_mul n.1 a₁ a₂
    have e2 := G_mul n.2 b₁ b₂
    linear_combination (-(c n * b₁ ^ n.2)) * e1 - (c n * a₂ ^ n.1) * e2
  rw [h1, h2, sub_zero] at key
  have tA : s.SpecializesTo₂ A (PartialDerivX S c a₂ b₂) :=
    to_sum s _ _ _ fun n hn => to_mul s (to_mul s (hc n hn) (to_G s ha ha2 n.1)) (to_pow s hb n.2)
  have tB : s.SpecializesTo₂ B (PartialDerivativeSecondVariable S c a₂ b₂) :=
    to_sum s _ _ _ fun n hn => to_mul s (to_mul s (hc n hn) (to_pow s ha2 n.1)) (to_G s hb hb2 n.2)
  have hB0 : B ≠ 0 := by
    rintro hB0
    rw [hB0] at tB
    exact hy (to_unique s tB (to_zero s))
  have hsub : a₁ - a₂ ≠ 0 := sub_ne_zero.2 hne
  have e : (b₁ - b₂) / (a₁ - a₂) = -A / B := by
    rw [div_eq_div_iff hsub hB0]
    linear_combination (-1 : Ω) * key
  rw [e]
  exact to_div s (to_neg s tA) tB hy

end ImplicitDifferentiationAtPlace

end PadicSections.G
