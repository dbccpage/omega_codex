import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

section
variable {K K' Y : Type} [Field K] [Field K'] [Field Y] [Algebra K Y] [Algebra K' Y]

def ConstAutOfRangeEq (hS : Set.range (algebraMap K Y) = Set.range (algebraMap K' Y))
    (s : ConstantPreservingAut₃ K' Y) : ConstantPreservingAut₃ K Y where
  σ := s.σ
  keep c := by
    have h : algebraMap K Y c ∈ Set.range (algebraMap K' Y) := hS ▸ ⟨c, rfl⟩
    obtain ⟨c1, hc1⟩ := h
    obtain ⟨c2, hc2⟩ := s.keep c1
    have h2 : algebraMap K' Y c2 ∈ Set.range (algebraMap K Y) := hS.symm ▸ ⟨c2, rfl⟩
    obtain ⟨c3, hc3⟩ := h2
    exact ⟨c3, by rw [← hc1, hc2, hc3]⟩
  keep_symm c := by
    have h : algebraMap K Y c ∈ Set.range (algebraMap K' Y) := hS ▸ ⟨c, rfl⟩
    obtain ⟨c1, hc1⟩ := h
    obtain ⟨c2, hc2⟩ := s.keep_symm c1
    have h2 : algebraMap K' Y c2 ∈ Set.range (algebraMap K Y) := hS.symm ▸ ⟨c2, rfl⟩
    obtain ⟨c3, hc3⟩ := h2
    exact ⟨c3, by rw [← hc1, hc2, hc3]⟩

def ConstAutRefl : ConstantPreservingAut₃ K Y := ⟨RingEquiv.refl Y, fun c => ⟨c, rfl⟩, fun c => ⟨c, rfl⟩⟩

theorem pic0_push_constAutRefl (x : PicardZero K Y) :
    PicardZero.push placeDegreeAutInvariant_holds.{0} (ConstAutRefl (K := K) (Y := Y)) x = x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    simp only [PicardZero.push, QuotientAddGroup.map_mk]
    congr 1
    apply Subtype.ext
    change Finsupp.mapDomain (HPlace.push ConstAutRefl) D.1 = D.1
    have : HPlace.push (ConstAutRefl (K := K) (Y := Y)) = id := by
      funext V
      apply Subtype.ext
      ext a
      simp [HPlace.push, ConstAutRefl, ValuationSubring.mem_comap]
    rw [this, Finsupp.mapDomain_id]
end

theorem mem_valuationSubring_of_pow_eq_self₃ {A : Type} [Field A] (w : ValuationSubring A) {x : A} {q : ℕ}
    (hq : 2 ≤ q) (hx : x ^ q = x) : x ∈ w := by
  by_contra hxw
  have h1 : 1 < w.valuation x := by
    rw [← not_le, w.valuation_le_one_iff]; exact hxw
  have hx0 : w.valuation x ≠ 0 := ne_of_gt (lt_trans zero_lt_one h1)
  have h2 : w.valuation x ^ (q - 1) * w.valuation x = w.valuation x := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), ← map_pow, hx]
  have h3 : w.valuation x ^ (q - 1) = 1 := by
    have := mul_right_cancel₀ hx0 (h2.trans (one_mul _).symm)
    exact this
  have h4 : 1 < w.valuation x ^ (q - 1) := one_lt_pow₀ h1 (by omega)
  rw [h3] at h4
  exact lt_irrefl _ h4

theorem residue_eq_of_valuation_sub_lt_one₂ {A : Type} [Field A] (w : ValuationSubring A) {a b : A} (ha : a ∈ w)
    (hb : b ∈ w) (h : w.valuation (a - b) < 1) :
    IsLocalRing.residue w ⟨a, ha⟩ = IsLocalRing.residue w ⟨b, hb⟩ := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  exact h

end G
end PadicSections
