import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisor

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem exists_pole_of_not_isAlgebraic (hL0 : Module.finrank K (LSp (0 : HDiv K F)) = 1) {f : F}
    (hf : ¬ IsAlgebraic K f) : ∃ V : HPlace K F, 1 < V.1.valuation f := by
  by_contra h
  push_neg at h
  have hin : ∀ x : F, (∀ V : HPlace K F, V.1.valuation x ≤ 1) → x ∈ LSp (0 : HDiv K F) := by
    intro x hx
    apply Submodule.subset_span
    intro V t _
    simpa using hx V
  have h1 : (1 : F) ∈ LSp (0 : HDiv K F) := hin 1 (fun V => by simp)
  have hf1 : f ∈ LSp (0 : HDiv K F) := hin f h
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, h1⟩ : LSp (0 : HDiv K F))
    (by intro h0; exact one_ne_zero (congrArg Subtype.val h0))).1 hL0 ⟨f, hf1⟩
  have hc' : c • (1 : F) = f := congrArg Subtype.val hc
  apply hf
  rw [← hc', Algebra.smul_def, mul_one]
  exact isAlgebraic_algebraMap c

theorem valuation_zpow_lt_of_isUnif {V : HPlace K F} {t : F} (ht : IsUnif V t) {m n : ℤ} (h : m < n) :
    V.1.valuation t ^ n < V.1.valuation t ^ m :=
  zpow_right_strictAnti₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1 h

theorem poleOrder_add_le {a b : F} {Ea Eb E : HDiv K F} (ha : IsDivOf K F a Ea) (hb : IsDivOf K F b Eb)
    (hab : IsDivOf K F (a + b) E) (V : HPlace K F) (t : F) (ht : IsUnif V t) :
    max 0 (-(E V)) ≤ max 0 (-(Ea V)) + max 0 (-(Eb V)) := by
  have h := V.1.valuation.map_add a b
  rw [hab V t ht, ha V t ht, hb V t ht] at h
  rcases le_max_iff.1 h with h1 | h1
  · have : Ea V ≤ E V := by
      by_contra hc; push_neg at hc; exact absurd h1 (not_le.2 (valuation_zpow_lt_of_isUnif ht hc))
    omega
  · have : Eb V ≤ E V := by
      by_contra hc; push_neg at hc; exact absurd h1 (not_le.2 (valuation_zpow_lt_of_isUnif ht hc))
    omega

theorem poleOrder_mul_le₃ {a b : F} {Ea Eb E : HDiv K F} (ha : IsDivOf K F a Ea) (hb : IsDivOf K F b Eb)
    (hab : IsDivOf K F (a * b) E) (V : HPlace K F) (t : F) (ht : IsUnif V t) :
    max 0 (-(E V)) ≤ max 0 (-(Ea V)) + max 0 (-(Eb V)) := by
  have h := V.1.valuation.map_mul a b
  rw [hab V t ht, ha V t ht, hb V t ht, ← zpow_add₀ (B.Voc_unif_ne_zero V ht)] at h
  have : E V = Ea V + Eb V :=
    (zpow_right_strictAnti₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1).injective h
  omega

theorem divisor_deg_nonneg {D : HDiv K F} (hD : ∀ V, 0 ≤ D V) : 0 ≤ D.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_nonneg (fun V _ => mul_nonneg (hD V) (Int.natCast_nonneg _))

theorem divisor_deg_mono {D1 D2 : HDiv K F} (h : ∀ V, D1 V ≤ D2 V) : D1.deg ≤ D2.deg := by
  have e : D2.deg = D1.deg + (D2 - D1).deg := by
    have := (degHom K F).map_add D1 (D2 - D1)
    rw [add_sub_cancel] at this
    exact this
  have := divisor_deg_nonneg (D := D2 - D1) (fun V => by simp [h V])
  omega

theorem divisor_deg_add₁₃ (D1 D2 : HDiv K F) : (D1 + D2).deg = D1.deg + D2.deg := by
  exact (degHom K F).map_add D1 D2

theorem divisor_deg_single₇ (V : HPlace K F) (n : ℤ) : HDiv.deg (Finsupp.single V n : HDiv K F) = n * V.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_single_index (zero_mul _)

end UltralimitFunctionField
end G
end PadicSections
