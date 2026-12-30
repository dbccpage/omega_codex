import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

universe u

namespace PadicSections
namespace G
namespace V

open PadicSections.V

open B

section Gen

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem valuation_pos_and_lt_one_of_isUnif {V : HPlace k F} {t : F} (ht : IsUnif V t) :
    0 < V.1.valuation t ∧ V.1.valuation t < 1 :=
  ⟨zero_lt_iff.2 (Voc_unif_ne_zero V ht), ht.1⟩

theorem isDivOf_unique_of_exists_unif (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F}
    {X Y : HDiv k F} (hX : IsDivOf k F f X) (hY : IsDivOf k F f Y) : X = Y := by
  ext V
  obtain ⟨t, ht⟩ := hunif V
  have h1 := (hX V t ht).symm.trans (hY V t ht)
  exact zpow_right_injective₀ (valuation_pos_and_lt_one_of_isUnif ht).1 (valuation_pos_and_lt_one_of_isUnif ht).2.ne h1

theorem add_nonneg_of_inL_of_isDivOf (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F}
    {X Y : HDiv k F} (hX : InL X f) (hY : IsDivOf k F f Y) (V : HPlace k F) : 0 ≤ X V + Y V := by
  obtain ⟨t, ht⟩ := hunif V
  have h1 := hX V t ht
  rw [hY V t ht, zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos_and_lt_one_of_isUnif ht).1 (valuation_pos_and_lt_one_of_isUnif ht).2] at h1
  omega

theorem inL_of_isDivOf_of_add_nonneg {f : F} {X Y : HDiv k F} (hY : IsDivOf k F f Y)
    (hXY : ∀ V, 0 ≤ X V + Y V) : InL X f := fun V t ht => by
  rw [hY V t ht, zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos_and_lt_one_of_isUnif ht).1 (valuation_pos_and_lt_one_of_isUnif ht).2]
  have := hXY V
  omega

theorem inL_one_of_nonneg {X : HDiv k F} (hX : ∀ V, 0 ≤ X V) : InL X (1 : F) :=
  inL_of_isDivOf_of_add_nonneg (Y := 0) (fun V t _ => by simp) (fun V => by simpa using hX V)

theorem isDivOf_algebraMap_zero₂ {c : k} (hc : c ≠ 0) : IsDivOf k F (algebraMap k F c) 0 := fun V t _ => by
  rw [Finsupp.zero_apply, zpow_zero, CPDeg1_vconst V hc]

theorem divisor_eq_zero_of_mem_line_riemannRochSpace (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {X Y : HDiv k F}
    (hl : Module.finrank k (LSp X) = 1) (hX : ∀ V, 0 ≤ X V) {f : F} (hf : f ∈ LSp X)
    (hf0 : f ≠ 0) (hY : IsDivOf k F f Y) : Y = 0 := by
  have h1 : (⟨1, Submodule.subset_span (inL_one_of_nonneg hX)⟩ : LSp X) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hl ⟨f, hf⟩
  have hc' : f = algebraMap k F c := by
    have := congrArg Subtype.val hc
    simp only [SetLike.val_smul] at this
    rw [← this, Algebra.smul_def, mul_one]
  have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hc'; exact hf0 hc'
  rw [hc'] at hY
  exact (isDivOf_unique_of_exists_unif hunif hY (isDivOf_algebraMap_zero₂ hc0))

end Gen


section Red

variable {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F] [Algebra E F]
  {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

open Classical in
theorem redDiv_apply_eq_sum_support (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique)
    (hall : ∀ V : HPlace E F, V.deg = 1) (D : HDiv E F)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) :
    G.redDiv2 h D W = ∑ V ∈ D.support, if G.redPt2 h V (hall V) = W then D V else 0 := by
  unfold GoodRed.redDiv2
  rw [Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro V _
  rw [dif_pos (hall V), Finsupp.singleAddHom_apply, Finsupp.single_apply]

theorem redDiv_single_of_deg_eq_one (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) (V : HPlace E F)
    (hV : V.deg = 1) (n : ℤ) :
    G.redDiv2 h (Finsupp.single V n) = Finsupp.single (G.redPt2 h V hV) n := by
  unfold GoodRed.redDiv2
  rw [Finsupp.liftAddHom_apply_single, dif_pos hV]
  rfl

theorem sum_single_one_apply_self_of_injective {X : Type u} {g : ℕ} (Q : Fin g → X) (i : Fin g)
    (hQ : Function.Injective Q) :
    (∑ j, Finsupp.single (Q j) (1 : ℤ)) (Q i) = 1 := by
  classical
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Finsupp.single_apply, if_neg (fun h => hj (hQ h))]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem sum_single_one_apply_eq_zero₂ {X : Type u} {g : ℕ} (Q : Fin g → X) (V : X)
    (hV : ∀ j, Q j ≠ V) : (∑ j, Finsupp.single (Q j) (1 : ℤ)) V = 0 := by
  classical
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [Finsupp.single_apply, if_neg (hV j)]

theorem exists_eq_of_sum_single_one_apply_ne_zero {X : Type u} {g : ℕ} (Q : Fin g → X) (V : X)
    (hV : (∑ j, Finsupp.single (Q j) (1 : ℤ)) V ≠ 0) : ∃ j, Q j = V := by
  by_contra hc
  simp only [not_exists] at hc
  exact hV (sum_single_one_apply_eq_zero₂ Q V hc)

end Red


section Struct

variable {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F] [Algebra E F]
  {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem exists_lift_points_eq_sum_single (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique)
    (hall : ∀ V : HPlace E F, V.deg = 1) {g : ℕ}
    (Pb : Fin g → HPlace (IsLocalRing.ResidueField O) Fb) (hPb : Function.Injective Pb)
    (D : HDiv E F) (hD : ∀ V, 0 ≤ D V)
    (hred : G.redDiv2 h D = ∑ i, Finsupp.single (Pb i) (1 : ℤ)) :
    ∃ Q : Fin g → HPlace E F, (∀ i, G.redPt2 h (Q i) (hall (Q i)) = Pb i) ∧
      D = ∑ i, Finsupp.single (Q i) (1 : ℤ) := by
  classical
  have hsum : ∀ i, ∑ V ∈ D.support.filter (fun V => G.redPt2 h V (hall V) = Pb i), D V = 1 := by
    intro i
    have h1 := DFunLike.congr_fun hred (Pb i)
    rw [redDiv_apply_eq_sum_support G h hall, sum_single_one_apply_self_of_injective Pb i hPb, ← Finset.sum_filter] at h1
    exact h1
  have hS : ∀ i, ∃ Q, D.support.filter (fun V => G.redPt2 h V (hall V) = Pb i) = {Q} := by
    intro i
    have hpos : ∀ V ∈ D.support.filter (fun V => G.redPt2 h V (hall V) = Pb i), (1 : ℤ) ≤ D V :=
      fun V hV => by
        have h1 := (Finset.mem_filter.1 hV).1
        rw [Finsupp.mem_support_iff] at h1
        have := hD V
        omega
    have hcard := Finset.card_nsmul_le_sum _ _ (1 : ℤ) hpos
    rw [hsum i, nsmul_one] at hcard
    have hne : (D.support.filter (fun V => G.redPt2 h V (hall V) = Pb i)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      have := hsum i
      rw [he, Finset.sum_empty] at this
      exact zero_ne_one this
    exact Finset.card_eq_one.1 (le_antisymm (by exact_mod_cast hcard) (Finset.card_pos.2 hne))
  choose Q hQ using hS
  have hQmem : ∀ i, Q i ∈ D.support ∧ G.redPt2 h (Q i) (hall (Q i)) = Pb i := fun i =>
    Finset.mem_filter.1 (by rw [hQ i]; exact Finset.mem_singleton_self _)
  have hDQ : ∀ i, D (Q i) = 1 := fun i => by
    have := hsum i
    rwa [hQ i, Finset.sum_singleton] at this
  have hQinj : Function.Injective Q := fun i j hij => by
    have h1 := (hQmem i).2
    rw [hij] at h1
    exact hPb (h1.symm.trans (hQmem j).2)
  refine ⟨Q, fun i => (hQmem i).2, ?_⟩
  ext V
  by_cases hV : V ∈ D.support
  · have hW : ∃ i, G.redPt2 h V (hall V) = Pb i := by
      by_contra hc
      simp only [not_exists] at hc
      have h1 := DFunLike.congr_fun hred (G.redPt2 h V (hall V))
      rw [sum_single_one_apply_eq_zero₂ Pb _ (fun j hj => hc j hj.symm), redDiv_apply_eq_sum_support G h hall] at h1
      have h2 := Finset.single_le_sum (f := fun V' => if G.redPt2 h V' (hall V') =
        G.redPt2 h V (hall V) then D V' else 0) (fun V' _ => by
          split_ifs
          · exact hD V'
          · exact le_refl 0) hV
      simp only [if_true] at h2
      rw [h1] at h2
      have h3 : D V ≠ 0 := Finsupp.mem_support_iff.1 hV
      have := hD V
      omega
    obtain ⟨i, hi⟩ := hW
    have hVQ : V = Q i := by
      have h1 : V ∈ D.support.filter (fun V => G.redPt2 h V (hall V) = Pb i) :=
        Finset.mem_filter.2 ⟨hV, hi⟩
      rw [hQ i] at h1
      exact Finset.mem_singleton.1 h1
    rw [hVQ, hDQ i, sum_single_one_apply_self_of_injective Q i hQinj]
  · rw [Finsupp.notMem_support_iff.1 hV,
      sum_single_one_apply_eq_zero₂ Q V (fun j hj => hV (hj ▸ (hQmem j).1))]

theorem eq_sum_single_of_sub_mem_prin {k K : Type u} [Field k] [Field K] [Algebra k K]
    (hunif : ∀ W : HPlace k K, ∃ t : K, IsUnif W t) {g : ℕ} (Pb : Fin g → HPlace k K)
    (hl : Module.finrank k (LSp (∑ i, Finsupp.single (Pb i) (1 : ℤ))) = 1) (X : HDiv k K)
    (hX : ∀ W, 0 ≤ X W) (hp : X - ∑ i, Finsupp.single (Pb i) (1 : ℤ) ∈ Prin k K) :
    X = ∑ i, Finsupp.single (Pb i) (1 : ℤ) := by
  classical
  obtain ⟨φ, hφ0, hφ⟩ := hp
  have hE0 : ∀ W, 0 ≤ (∑ i, Finsupp.single (Pb i) (1 : ℤ)) W := fun W => by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun i _ => by rw [Finsupp.single_apply]; split_ifs <;> norm_num
  have hφL : φ ∈ LSp (∑ i, Finsupp.single (Pb i) (1 : ℤ)) :=
    Submodule.subset_span (inL_of_isDivOf_of_add_nonneg hφ fun W => by rw [Finsupp.sub_apply]; have := hX W; omega)
  exact sub_eq_zero.1 (divisor_eq_zero_of_mem_line_riemannRochSpace hunif hl hE0 hφL hφ0 hφ)

end Struct


section Core

variable {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F] [Algebra E F]
  {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem exists_sum_points_repr_of_trivial_reduction (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique)
    (hall : ∀ V : HPlace E F, V.deg = 1)
    (hunifE : ∀ V : HPlace E F, ∃ t : F, IsUnif V t)
    (hdivE : ∀ f : F, f ≠ 0 → ∃ D : HDiv E F, IsDivOf E F f D)
    (hunifB : ∀ W : HPlace (IsLocalRing.ResidueField O) Fb, ∃ t : Fb, IsUnif W t)
    (hsemi : ∀ D : HDiv E F, (∀ V ∈ D.support, V.deg = 1) → Module.finrank E (LSp D) ≤
      Module.finrank (IsLocalRing.ResidueField O) (LSp (G.redDiv2 h D)))
    (g : ℕ) (P0 : Fin g → HPlace E F) (hP0 : ∀ i, (P0 i).deg = 1)
    (hinj : Function.Injective (fun i => G.redPt2 h (P0 i) (hP0 i)))
    (hl : Module.finrank (IsLocalRing.ResidueField O)
      (LSp (∑ i, Finsupp.single (G.redPt2 h (P0 i) (hP0 i)) (1 : ℤ))) = 1)
    (hgen : (G.genus : ℤ) = g)
    (hd : ∀ D ∈ DegreeZeroDivisors E F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
    (hp : ∀ D ∈ Prin E F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb)
    (c : PicardZero E F) (hc : G.pic0Red2 h hd hp c = 0) :
    ∃! Q : Fin g → HPlace E F, (∀ i, (Q i).deg = 1 ∧ G.RedAt (Q i) (G.redPt2 h (P0 i) (hP0 i))) ∧
      ∃ hD : (∑ i, (Finsupp.single (Q i) (1 : ℤ) - Finsupp.single (P0 i) 1)) ∈ DegreeZeroDivisors E F,
        c = DegreeZeroClass ⟨_, hD⟩ := by
  classical
  have hredAt : ∀ (V : HPlace E F) (hV : V.deg = 1) (W : HPlace (IsLocalRing.ResidueField O) Fb),
      G.RedAt V W → G.redPt2 h V hV = W := fun V hV W hW =>
    (h V hV).2 _ _ (h V hV).1.choose_spec.1 hW
  have hreducedDivisorEq : G.redDiv2 h (∑ i, Finsupp.single (P0 i) (1 : ℤ)) =
      ∑ i, Finsupp.single (G.redPt2 h (P0 i) (hP0 i)) (1 : ℤ) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => redDiv_single_of_deg_eq_one G h _ (hP0 i) 1
  have hdegS : ∀ V : HPlace E F, degHom E F (Finsupp.single V 1) = 1 := fun V => by
    change HDiv.deg _ = 1
    unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp), hall V]
    simp
  have hdiv0 : ∀ Q : Fin g → HPlace E F,
      (∑ i, (Finsupp.single (Q i) (1 : ℤ) - Finsupp.single (P0 i) 1)) ∈ DegreeZeroDivisors E F := fun Q => by
    simp only [DegreeZeroDivisors, AddMonoidHom.mem_ker, map_sum, map_sub, hdegS, sub_self,
      Finset.sum_const_zero]
  have hnn : ∀ (Q : Fin g → HPlace E F) (V : HPlace E F),
      0 ≤ (∑ i, Finsupp.single (Q i) (1 : ℤ)) V := fun Q V => by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun i _ => by rw [Finsupp.single_apply]; split_ifs <;> norm_num
  obtain ⟨D0, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hdeg : HDiv.deg ((D0 : HDiv E F) + ∑ i, Finsupp.single (P0 i) (1 : ℤ)) = g := by
    change degHom E F _ = _
    rw [map_add, (AddMonoidHom.mem_ker).1 D0.2, zero_add, map_sum]
    simp [hdegS]
  have hRR := (G.genus_F.1 ((D0 : HDiv E F) + ∑ i, Finsupp.single (P0 i) (1 : ℤ))).2
  rw [hdeg, hgen] at hRR
  have hne : ∃ f, InL ((D0 : HDiv E F) + ∑ i, Finsupp.single (P0 i) (1 : ℤ)) f ∧ f ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have h1 : LSp ((D0 : HDiv E F) + ∑ i, Finsupp.single (P0 i) (1 : ℤ)) = ⊥ :=
      Submodule.span_eq_bot.2 fun f hf => hcon f hf
    rw [h1, finrank_bot] at hRR
    omega
  obtain ⟨f, hfL, hf0⟩ := hne
  obtain ⟨Df, hDf⟩ := hdivE f hf0
  obtain ⟨D, hDdef⟩ : ∃ D : HDiv E F,
      D = (D0 : HDiv E F) + ∑ i, Finsupp.single (P0 i) (1 : ℤ) + Df := ⟨_, rfl⟩
  have hDnn : ∀ V, 0 ≤ D V := fun V => by
    have := add_nonneg_of_inL_of_isDivOf hunifE hfL hDf V
    rw [hDdef, Finsupp.add_apply]
    exact this
  have hD0p : G.redDiv2 h (D0 : HDiv E F) ∈ Prin (IsLocalRing.ResidueField O) Fb := by
    have h2 := hc
    simp only [GoodRed.pic0Red2, QuotientAddGroup.map_mk] at h2
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h2
    exact h2
  have hredD : G.redDiv2 h D = ∑ i, Finsupp.single (G.redPt2 h (P0 i) (hP0 i)) (1 : ℤ) := by
    apply eq_sum_single_of_sub_mem_prin hunifB (fun i => G.redPt2 h (P0 i) (hP0 i)) hl
    · intro W
      rw [redDiv_apply_eq_sum_support G h hall]
      exact Finset.sum_nonneg fun V _ => by
        split_ifs
        · exact hDnn V
        · exact le_refl 0
    · have e : G.redDiv2 h D - ∑ i, Finsupp.single (G.redPt2 h (P0 i) (hP0 i)) (1 : ℤ) =
          G.redDiv2 h (D0 : HDiv E F) + G.redDiv2 h Df := by
        rw [hDdef, map_add, map_add, hreducedDivisorEq]; abel
      rw [e]
      exact add_mem hD0p (hp Df ⟨f, hf0, hDf⟩)
  obtain ⟨Q, hQred, hDQ⟩ := exists_lift_points_eq_sum_single G h hall _ hinj D hDnn hredD
  have hclQ : (QuotientAddGroup.mk D0 : PicardZero E F) = DegreeZeroClass ⟨_, hdiv0 Q⟩ := by
    unfold DegreeZeroClass
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    have e : ((-D0 + ⟨_, hdiv0 Q⟩ : DegreeZeroDivisors E F) : HDiv E F) = Df := by
      change -(D0 : HDiv E F) + ∑ i, (Finsupp.single (Q i) (1 : ℤ) - Finsupp.single (P0 i) 1) = Df
      rw [Finset.sum_sub_distrib, ← hDQ, hDdef]
      abel
    rw [e]
    exact ⟨f, hf0, hDf⟩
  refine ⟨Q, ⟨fun i => ⟨hall (Q i), ?_⟩, hdiv0 Q, hclQ⟩, ?_⟩
  · have h1 : G.RedAt (Q i) (G.redPt2 h (Q i) (hall (Q i))) := (h (Q i) (hall (Q i))).1.choose_spec.1
    rw [hQred i] at h1
    exact h1
  · rintro Q' ⟨hQ'1, hD', hcl'⟩
    have hQ'red : ∀ i, G.redPt2 h (Q' i) (hall (Q' i)) = G.redPt2 h (P0 i) (hP0 i) := fun i =>
      hredAt _ _ _ (hQ'1 i).2
    have hQ'inj : Function.Injective Q' := fun i j hij => hinj (by
      have h1 := hQ'red i
      rw [hij] at h1
      exact h1.symm.trans (hQ'red j))
    have hpr : ∑ i, Finsupp.single (Q' i) (1 : ℤ) - ∑ i, Finsupp.single (Q i) (1 : ℤ) ∈
        Prin E F := by
      have h1 := hcl'.symm.trans hclQ
      unfold DegreeZeroClass at h1
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h1
      have e : ((-⟨_, hD'⟩ + ⟨_, hdiv0 Q⟩ : DegreeZeroDivisors E F) : HDiv E F) =
          -(∑ i, Finsupp.single (Q' i) (1 : ℤ) - ∑ i, Finsupp.single (Q i) (1 : ℤ)) := by
        change -(∑ i, (Finsupp.single (Q' i) (1 : ℤ) - Finsupp.single (P0 i) 1)) +
          ∑ i, (Finsupp.single (Q i) (1 : ℤ) - Finsupp.single (P0 i) 1) = _
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        abel
      rw [e] at h1
      have h2 := (Prin E F).neg_mem h1
      rwa [neg_neg] at h2
    obtain ⟨ψ, hψ0, hψ⟩ := hpr
    have hψL : ψ ∈ LSp D := Submodule.subset_span (inL_of_isDivOf_of_add_nonneg hψ fun V => by
      rw [Finsupp.sub_apply, hDQ]
      have := hnn Q' V
      omega)
    have hfin := (G.genus_F.1 D).1
    have hl1 : Module.finrank E (LSp D) = 1 := by
      have h1 := hsemi D (fun V _ => hall V)
      rw [hredD, hl] at h1
      have h2 : Module.finrank E (LSp D) ≠ 0 := by
        intro h0
        rw [Submodule.finrank_eq_zero] at h0
        have h3 : (1 : F) ∈ LSp D := Submodule.subset_span (inL_one_of_nonneg hDnn)
        rw [h0, Submodule.mem_bot] at h3
        exact one_ne_zero h3
      omega
    have hDD := divisor_eq_zero_of_mem_line_riemannRochSpace hunifE hl1 hDnn hψL hψ0 hψ
    have hXX : ∑ i, Finsupp.single (Q' i) (1 : ℤ) = D := by
      rw [hDQ]; exact sub_eq_zero.1 hDD
    funext i
    have h1 : D (Q' i) ≠ 0 := by
      rw [← hXX, sum_single_one_apply_self_of_injective Q' i hQ'inj]; exact one_ne_zero
    rw [hDQ] at h1
    obtain ⟨j, hj⟩ := exists_eq_of_sum_single_one_apply_ne_zero Q _ h1
    have h2 := hQred j
    rw [hj] at h2
    have hji : j = i := hinj (h2.symm.trans (hQ'red i))
    subst hji
    exact hj.symm

end Core

section Main

def RiemannRochDimSemicontinuity : Prop := ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F]
    [Algebra E F] (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → PerfectField (IsLocalRing.ResidueField O) →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (D : HDiv E F),
      (∀ V ∈ D.support, V.deg = 1) → Module.finrank E (LSp D) ≤
        Module.finrank (IsLocalRing.ResidueField O) (LSp (G.redDiv2 h D))

theorem reductionKernelRep_of_semicontinuity (hBase : CurveBasicProperties.{0}) (hsemi : RiemannRochDimSemicontinuity) : ReductionKernelRepAlgClosed := by
  intro E _ O F _ _ Fb _ _ _ hR hcl G hND h g P0 hP0 t hinj hl _ _ _ hgen hd hp c hc
  obtain ⟨hEac, -, -, hRac, -⟩ := id hcl
  obtain ⟨-, hunifE, hdivE, -, -, hallE, -⟩ := hBase E F G.fun_F
  obtain ⟨-, hunifB, -, -, -, -, -⟩ := hBase _ Fb G.isFunField_reduction
  exact exists_sum_points_repr_of_trivial_reduction G h hallE hunifE hdivE hunifB (hsemi E O F Fb hcl hR G hND h) g P0 hP0
    hinj hl hgen hd hp c hc

end Main

end V
end G
end PadicSections
