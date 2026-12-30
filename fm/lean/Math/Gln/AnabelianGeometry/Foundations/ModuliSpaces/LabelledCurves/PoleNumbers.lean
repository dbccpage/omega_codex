import Gln.AnabelianGeometry.Foundations.Curves.PoleNumbers.PoleNumberCount
import Gln.AnabelianGeometry.Foundations.Curves.SeriesEvaluation.ValuesAtPlace
import Gln.AnabelianGeometry.Foundations.Curves.PointsOverFiniteFields.FinitePoles
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNormalForm.BasePoints
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.LargeReducedDivisor
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

namespace PadicSections
namespace G
namespace ModCC1A

open B PoleOrderAtPlace

set_option linter.unusedSectionVars false

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem valAt_iff {V : HPlace k F} {f : F} (hf : f ∈ V.1) {a : k} : HR.ValAt V f a ↔ HValAt V f a :=
  ⟨fun h => h.1 hf, fun h => ⟨fun _ => h, fun h' => absurd hf h'⟩⟩

theorem valAt_exists (hF : IsFunField k F) (V : HPlace k F) (f : F) : ∃ a, HR.ValAt V f a := by
  by_cases hf : f ∈ V.1
  · exact ⟨UniformizerSeriesValues.ev V f, (valAt_iff hf).2
      (UniformizerSeriesValues.ev_spec (place_deg_eq_one_of_isAlgClosed₂ hF V) ((V.1.valuation_le_one_iff f).2 hf))⟩
  · exact ⟨0, fun h => absurd h hf, fun _ => rfl⟩

theorem deg_sum (hF : IsFunField k F) {n : ℕ} (S : Fin n → HPlace k F) (s : Finset (Fin n)) :
    HDiv.deg (∑ i ∈ s, Finsupp.single (S i) (1 : ℤ)) = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HDiv.deg]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, divisor_deg_add₈, ih, divisor_deg_single₂ hF, Finset.card_insert_of_notMem ha]
    push_cast; ring


theorem inj (hF : IsFunField k F) {n : ℕ} (S : Fin (n + 1) → HPlace k F) (hS : Function.Injective S)
    (m : ℕ) (hn : m + 1 ≤ n) {f : F} (hf : f ∈ LSp (PlaceMultipleDivisor₄ (S 0) (m : ℤ)))
    (h0 : ∀ i : Fin n, (S i.succ).1.valuation f < 1) : f = 0 := by
  classical
  set D : HDiv k F := PlaceMultipleDivisor₄ (S 0) (m : ℤ) - ∑ i : Fin n, Finsupp.single (S i.succ) (1 : ℤ) with hD
  have hdeg : D.deg < 0 := by
    rw [hD, divisor_deg_sub₈, PoleNumberCount.deg_placeMultiple hF, deg_sum hF (fun i : Fin n => S i.succ), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hmem : f ∈ LSp D := by
    refine mem_riemannRochSpace_iff_inL₃.2 fun V t ht => ?_
    have hfL := mem_riemannRochSpace_iff_inL₃.1 hf V t ht
    rw [hD, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
    simp only [Finsupp.single_apply]
    by_cases hex : ∃ i : Fin n, S i.succ = V
    · obtain ⟨i0, rfl⟩ := hex
      have hs : (∑ i : Fin n, if S i.succ = S i0.succ then (1 : ℤ) else 0) = 1 := by
        simp only [hS.eq_iff, Fin.succ_inj]
        simp
      have hz : PlaceMultipleDivisor₄ (S 0) (m : ℤ) (S i0.succ) = 0 := by
        rw [smul_single_apply, if_neg (fun h => Fin.succ_ne_zero i0 (hS h.symm))]
      rw [hs, hz, zero_sub, neg_neg, zpow_one]
      exact ht.2 f (h0 i0)
    · push Not at hex
      have hs : (∑ i : Fin n, if S i.succ = V then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => if_neg (hex i)
      rw [hs, sub_zero]
      exact hfL
  have := riemannRochSpace_eq_bot_of_deg_neg hF hdeg
  rw [this] at hmem
  exact (Submodule.mem_bot k).1 hmem

theorem span_of (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) (c : HPlace k F) (x : ℕ → F)
    (hx : ∀ j, HR.PoleEx c j (x j) ∨ (x j = 0 ∧ ∀ f, ¬ HR.PoleEx c j f)) :
    ∀ N : ℕ, ∀ f ∈ LSp (PlaceMultipleDivisor₄ c ((N : ℤ) - 1)), f ∈ Submodule.span k (x '' Set.Iio N) := by
  intro N
  induction N with
  | zero =>
    intro f hf
    rw [Nat.cast_zero, zero_sub, PoleNumberCount.riemannRochSpace_neg_one hF] at hf
    rw [(Submodule.mem_bot k).1 hf]; exact Submodule.zero_mem _
  | succ N ih =>
    intro f hf
    have hmono : Submodule.span k (x '' Set.Iio N) ≤ Submodule.span k (x '' Set.Iio (N + 1)) :=
      Submodule.span_mono (Set.image_mono fun a (ha : a < N) => (Nat.lt_succ_of_lt ha : a < N + 1))
    have hf' : f ∈ LSp (PlaceMultipleDivisor₄ c (N : ℤ)) := by
      have e : ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) := by push_cast; ring
      rwa [e] at hf
    by_cases h1 : f ∈ LSp (PlaceMultipleDivisor₄ c ((N : ℤ) - 1))
    · exact hmono (ih f h1)
    · have hP : HR.PoleEx c N f := ⟨hf', h1⟩
      have hxN : HR.PoleEx c N (x N) := by
        rcases hx N with h | h
        · exact h
        · exact absurd hP (h.2 f)
      obtain ⟨a, ha⟩ := lead hF hg hP hxN
      have e : f = (f - algebraMap k F a * x N) + a • x N := by rw [Algebra.smul_def]; ring
      rw [e]
      refine Submodule.add_mem _ (hmono (ih _ ha)) (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      exact ⟨N, Nat.lt_succ_self N, rfl⟩

theorem exists_add_of_two_poleNumbers (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) (c : HPlace k F) {j : ℕ}
    (hj : 2 * g + 2 ≤ j) : ∃ a, 1 ≤ a ∧ a < j ∧ PoleNumberCount.IsPoleNumber c a ∧ PoleNumberCount.IsPoleNumber c (j - a) := by
  classical
  set G := (Finset.range (2 * g + 1)).filter (fun a => ¬ PoleNumberCount.IsPoleNumber c a) with hG
  have hGc : G.card = g := by
    have h1 := PoleNumberCount.card_filter_isPoleNumber hF hg c
    have h2 : ((Finset.range (2 * g + 1)).filter (PoleNumberCount.IsPoleNumber c)).card + G.card = 2 * g + 1 := by
      rw [hG]
      convert Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g + 1)) (p := PoleNumberCount.IsPoleNumber c)
      simp
    omega
  have hgap : ∀ a, ¬ PoleNumberCount.IsPoleNumber c a → a ∈ G := by
    intro a ha
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ha⟩
    by_contra hlt
    exact ha (PoleNumberCount.isPoleNumber_of_two_mul_genus_le hF hg c (by omega))
  by_contra hno
  push Not at hno
  set A1 := (Finset.Ico 1 j).filter (fun a => ¬ PoleNumberCount.IsPoleNumber c a)
  set A2 := (Finset.Ico 1 j).filter (fun a => ¬ PoleNumberCount.IsPoleNumber c (j - a))
  have hsub : Finset.Ico 1 j ⊆ A1 ∪ A2 := by
    intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 ha
    by_cases hp : PoleNumberCount.IsPoleNumber c a
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha, fun h => hno a h1 h2 hp h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, hp⟩)
  have hA1 : A1.card ≤ g := hGc ▸ Finset.card_le_card fun a ha => hgap a (Finset.mem_filter.1 ha).2
  have hA2 : A2.card ≤ g := by
    rw [← hGc]
    refine Finset.card_le_card_of_injOn (fun a => j - a) (fun a ha => hgap _ (Finset.mem_filter.1 ha).2) ?_
    intro a ha b hb hab
    have := (Finset.mem_Ico.1 (Finset.mem_filter.1 ha).1).2
    have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hb).1).2
    simp only at hab
    omega
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_union_le A1 A2
  rw [Nat.card_Ico] at h3
  omega

end ModCC1A
end G
end PadicSections
