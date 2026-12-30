import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements

noncomputable section

namespace PadicSections
namespace K

open B V

section Gen

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem valuation_pos_of_isUnif₁₀ (V : HPlace K L) {t : L} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 (Voc_unif_ne_zero V ht)

theorem valuation_unif_zpow_le_iff₃ (V : HPlace K L) {t : L} (ht : IsUnif V t) {m n : ℤ} :
    V.1.valuation t ^ m ≤ V.1.valuation t ^ n ↔ n ≤ m :=
  zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos_of_isUnif₁₀ V ht) ht.1

theorem inL_add_mul₂ {B₁ B₂ : HDiv K L} {x y : L} (hx : InL B₁ x) (hy : InL B₂ y) :
    InL (B₁ + B₂) (x * y) := by
  intro V t ht
  rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ (Voc_unif_ne_zero V ht)]
  exact mul_le_mul' (hx V t ht) (hy V t ht)

theorem inL_of_inL_of_le {B B' : HDiv K L} {x : L} (hx : InL B x) (hB : B ≤ B') : InL B' x := by
  intro V t ht
  refine (hx V t ht).trans ?_
  rw [valuation_unif_zpow_le_iff₃ V ht]
  exact neg_le_neg (hB V)

theorem inL_neg_smul_pow_of_isDivOf {f : L} {D : HDiv K L} (hD : IsDivOf K L f D) (k : ℕ) :
    InL (-((k : ℤ) • D)) (f ^ k) := by
  intro V t ht
  rw [map_pow, hD V t ht, Finsupp.neg_apply, neg_neg, Finsupp.smul_apply, smul_eq_mul, mul_comm,
    zpow_mul, zpow_natCast]

theorem inL_sum_prod {ι : Type} (s : Finset ι) (B : ι → HDiv K L) (x : ι → L)
    (hx : ∀ i ∈ s, InL (B i) (x i)) : InL (∑ i ∈ s, B i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro V t _
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact inL_add_mul₂ (hx a (Finset.mem_insert_self a s))
      (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

theorem mem_place_of_inL_of_apply_eq_zero {B : HDiv K L} {x : L} (hx : InL B x) {V : HPlace K L} (hV : B V = 0)
    {t : L} (ht : IsUnif V t) : x ∈ V.1 := by
  have := hx V t ht
  rw [hV, neg_zero, zpow_zero] at this
  exact (V.1.valuation_le_one_iff x).1 this

theorem divisor_apply_nonneg_of_mem_place {f : L} {D : HDiv K L} (hD : IsDivOf K L f D) {V : HPlace K L}
    (hf : f ∈ V.1) {t : L} (ht : IsUnif V t) : 0 ≤ D V := by
  have h1 := (V.1.valuation_le_one_iff f).2 hf
  rw [hD V t ht, ← zpow_zero (V.1.valuation t), valuation_unif_zpow_le_iff₃ V ht] at h1
  exact h1

theorem divisor_eq_zero_of_nonneg_of_deg_eq_zero₆ (hdeg : ∀ W : HPlace K L, W.deg = 1) {X : HDiv K L}
    (hX : ∀ W, 0 ≤ X W) (h0 : HDiv.deg X = 0) : X = 0 := by
  have hs : HDiv.deg X = ∑ W ∈ X.support, X W := by
    unfold HDiv.deg Finsupp.sum
    refine Finset.sum_congr rfl fun W _ => ?_
    show X W * (W.deg : ℤ) = X W
    rw [hdeg W, Nat.cast_one, mul_one]
  rw [hs] at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun W _ => hX W).1 h0
  ext W
  by_cases hW : W ∈ X.support
  · exact h1 W hW
  · simpa using hW

end Gen

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

open Classical in
theorem redDiv_apply_eq_sum_support₃ (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique)
    (hdeg : ∀ V : HPlace E F, V.deg = 1) (D : HDiv E F)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) :
    G.redDiv2 h D W = ∑ V ∈ D.support, if G.redPt2 h V (hdeg V) = W then D V else 0 := by
  classical
  unfold GoodRed.redDiv2
  rw [Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [dif_pos (hdeg V), Finsupp.singleAddHom_apply, Finsupp.single_apply]

end K
end PadicSections
