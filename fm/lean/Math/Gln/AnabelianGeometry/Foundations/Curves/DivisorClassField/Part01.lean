import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.UniformizerPowers
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.NegativeDegree

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties.DivisorClassFieldPart01

variable {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F]

theorem bpf (hF : B.IsFunField Ω F) {g : ℕ} (hg : B.IsGenus Ω F g) {D : B.HDiv Ω F}
    (hD : 2 * (g : ℤ) ≤ D.deg) (V : B.HPlace Ω F) :
    ¬ (B.LSp D ≤ B.LSp (D - Finsupp.single V 1)) := by
  intro hle
  have h1 := RiemannRochInterpolation.riemannRoch_of_two_mul_genus_sub_two_lt_deg hF hg (X := D) (by linarith)
  have h2 := RiemannRochInterpolation.riemannRoch_of_two_mul_genus_sub_two_lt_deg hF hg (X := D - Finsupp.single V 1)
    (by rw [DivisorDegreeRank.divisor_deg_sub₁₀, DivisorDegreeRank.divisor_deg_single_eq_coeff hF]; linarith)
  rw [DivisorDegreeRank.divisor_deg_sub₁₀, DivisorDegreeRank.divisor_deg_single_eq_coeff hF] at h2
  haveI := (hg.1 (D - Finsupp.single V 1)).1
  have h3 := (Nat.cast_le (α := ℤ)).2 (Submodule.finrank_mono hle)
  linarith

theorem exact_ord {V : B.HPlace Ω F} {t x : F} (ht : B.IsUnif V t) (m : ℤ)
    (hx : V.1.valuation x ≤ V.1.valuation t ^ m) (hn : ¬ V.1.valuation x ≤ V.1.valuation t ^ (m + 1)) :
    V.1.valuation x = V.1.valuation t ^ m := by
  have ha0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V ht
  set u := x * t ^ (-m) with hudef
  have hu : V.1.valuation u = V.1.valuation x * V.1.valuation t ^ (-m) := by
    rw [hudef, map_mul, map_zpow₀]
  have key : V.1.valuation x = V.1.valuation u * V.1.valuation t ^ m := by
    rw [hu, mul_assoc, ← zpow_add₀ ha0, neg_add_cancel, zpow_zero, mul_one]
  have hle : V.1.valuation u ≤ 1 := by
    rw [hu]
    calc V.1.valuation x * V.1.valuation t ^ (-m) ≤ V.1.valuation t ^ m * V.1.valuation t ^ (-m) :=
          mul_le_mul_left hx _
      _ = 1 := by rw [← zpow_add₀ ha0, add_neg_cancel, zpow_zero]
  have hge : ¬ V.1.valuation u < 1 := by
    intro hlt
    apply hn
    rw [key, zpow_add_one₀ ha0, mul_comm (V.1.valuation t ^ m)]
    exact mul_le_mul_left (ht.2 u hlt) _
  have h1 : V.1.valuation u = 1 := le_antisymm hle (not_lt.1 hge)
  rw [key, h1, one_mul]

theorem inL_pow {D : B.HDiv Ω F} {x : F} (hx : B.InL D x) (n : ℕ) : B.InL (n • D) (x ^ n) := by
  intro V t ht
  rw [map_pow]
  have e : V.1.valuation t ^ (-((n • D) V)) = (V.1.valuation t ^ (-(D V))) ^ n := by
    rw [Finsupp.smul_apply, nsmul_eq_mul, ← zpow_natCast, ← zpow_mul]
    congr 1; ring
  rw [e]
  exact pow_le_pow_left' (hx V t ht) n

theorem pow_not_mem {A : B.HDiv Ω F} {x : F} {V : B.HPlace Ω F} (hxA : B.InL A x)
    (hx : ¬ B.InL (A - Finsupp.single V 1) x) (n : ℕ) :
    ¬ B.InL (n • A - Finsupp.single V 1) (x ^ n) := by
  unfold B.InL at hx
  push_neg at hx
  obtain ⟨W, t, ht, hW⟩ := hx
  by_cases hWV : W = V
  · subst hWV
    have h0 : W.1.valuation x ≤ W.1.valuation t ^ (-(A W)) := hxA W t ht
    have hn : ¬ W.1.valuation x ≤ W.1.valuation t ^ (-(A W) + 1) := by
      intro h; apply not_le.2 hW
      simpa [Finsupp.sub_apply, neg_sub, sub_eq_neg_add, add_comm] using h
    have hex := exact_ord ht _ h0 hn
    intro hin
    have h2 := hin W t ht
    rw [map_pow, hex, ← zpow_natCast, ← zpow_mul] at h2
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_same, nsmul_eq_mul] at h2
    rw [RiemannRochSpaceMembership₂.valuation_zpow_le_zpow_iff_of_isUnif₃ ht] at h2
    linarith
  · exfalso
    apply not_le.2 hW
    have : (A - Finsupp.single V (1 : ℤ) : B.HDiv Ω F) W = A W := by
      simp [Finsupp.sub_apply, Finsupp.single_apply, Ne.symm hWV]
    rw [this]
    exact hxA W t ht

end PadicSections.G.ThetaVarieties.DivisorClassFieldPart01
