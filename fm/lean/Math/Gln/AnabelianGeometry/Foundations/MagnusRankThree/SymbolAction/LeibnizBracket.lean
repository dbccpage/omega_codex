import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.RingEndomorphism

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration PadicSections.MagnusFiltration.SurfaceWeightFiltration

section
variable {g : ℕ} {R : Type} [Ring R] (β : SL g → R)

theorem leib_single (M : Matrix (SL g) (SL g) ℤ) (l : List (SL g)) (c : ℤ) :
    s3leib M (Finsupp.single l c) =
      c • ∑ k : Fin l.length, ∑ b : SL g, Finsupp.single (l.set k b) (M b (l.get k)) := by
  simp [s3leib]

theorem wordEval_finset_sum {ι : Type} (t : Finset ι) (f : ι → IntWordComb (SL g)) :
    WordEval β (∑ i ∈ t, f i) = ∑ i ∈ t, WordEval β (f i) :=
  map_sum (WordEvalHom β) f t

theorem leibnizBracketEval_lb {p w n : ℕ} (β μ : SL g → SurfaceWordRing p g w n) (M : Matrix (SL g) (SL g) ℤ)
    (hμ : ∀ a, μ a = ∑ b, M b a • β b) : ∀ l : List (SL g),
    LeibnizSum β μ l = ∑ k : Fin l.length, ∑ b : SL g, M b (l.get k) • ((l.set k b).map β).prod
  | [] => by simp [LeibnizSum]
  | a :: l => by
    rw [LeibnizSum, leibnizBracketEval_lb β μ M hμ l, hμ a]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, List.set_cons_zero, List.set_cons_succ, List.get_eq_getElem,
      List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.prod_cons,
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

theorem leib_v {p w n : ℕ} (β μ : SL g → SurfaceWordRing p g w n) (M : Matrix (SL g) (SL g) ℤ)
    (hμ : ∀ a, μ a = ∑ b, M b a • β b) (s : IntWordComb (SL g)) :
    LeibnizSumHom β μ s = WordEval β (s3leib M s) := by
  have : LeibnizSumHom β μ = (WordEvalHom β).comp (s3leib M) := by
    refine Finsupp.addHom_ext fun l c => ?_
    rw [leibnizSumHom_single, AddMonoidHom.comp_apply, leib_single]
    show c • LeibnizSum β μ l = WordEval β _
    rw [wordEval_zsmul, wordEval_finset_sum, leibnizBracketEval_lb β μ M hμ l]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wordEval_finset_sum]
    exact Finset.sum_congr rfl fun b _ => (wordEval_single β _ _).symm
  rw [this]; rfl

theorem wordEval_mapDomain_cons (x : SL g) (s : IntWordComb (SL g)) :
    WordEval β (s.mapDomain (fun l => x :: l)) = β x * WordEval β s := by
  induction s using Finsupp.induction_linear with
  | zero => simp [WordEval]
  | add f f' hf hf' => rw [Finsupp.mapDomain_add, wordEval_add, wordEval_add, hf, hf', mul_add]
  | single l c =>
    rw [Finsupp.mapDomain_single, wordEval_single, wordEval_single, List.map_cons, List.prod_cons,
      mul_smul_comm]

theorem v_snoc (x : SL g) (s : IntWordComb (SL g)) :
    WordEval β (s.mapDomain (fun l => l ++ [x])) = WordEval β s * β x := by
  induction s using Finsupp.induction_linear with
  | zero => simp [WordEval]
  | add f f' hf hf' => rw [Finsupp.mapDomain_add, wordEval_add, wordEval_add, hf, hf', add_mul]
  | single l c =>
    rw [Finsupp.mapDomain_single, wordEval_single, wordEval_single, List.map_append,
      List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      smul_mul_assoc]

theorem v_ad (x : Fin 3 → SL g) (u : Fin 3 → ℤ) (s : IntWordComb (SL g)) :
    WordEval β (wordBracket x u s) = (∑ k, u k • β (x k)) * WordEval β s -
      WordEval β s * (∑ k, u k • β (x k)) := by
  unfold wordBracket
  rw [wordEval_finset_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wordEval_zsmul, wordEval_sub', wordEval_mapDomain_cons, v_snoc, smul_sub, smul_mul_assoc,
    mul_smul_comm]

end

theorem leib_mem (p : ℕ) {g : ℕ} (w : ℕ) (M : Matrix (SL g) (SL g) ℤ) {k : ℕ}
    {s : IntWordComb (SL g)} (hs : s ∈ WordWeightFiltration p (fun _ => w) k) : s3leib M s ∈ WordWeightFiltration p (fun _ => w) k := by
  classical
  have e : s3leib M s = ∑ e ∈ s.support, s e • ∑ i : Fin e.length, ∑ b : SL g,
      Finsupp.single (e.set i b) (M b (e.get i)) := by
    simp [s3leib, Finsupp.liftAddHom_apply, Finsupp.sum]
  rw [e]
  refine AddSubgroup.sum_mem _ fun e _ => ?_
  rw [Finset.smul_sum]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  rw [Finset.smul_sum]
  refine AddSubgroup.sum_mem _ fun b _ => ?_
  rw [Finsupp.smul_single, smul_eq_mul]
  intro l
  rw [Finsupp.single_apply]
  split_ifs with h
  · subst h
    rw [listWeight_const, List.length_set]
    have := hs e
    rw [listWeight_const] at this
    exact dvd_mul_of_dvd_left this _
  · exact dvd_zero _

theorem norm_cons {g : ℕ} (hg : 1 ≤ g) {x : SL g} (hx : x ≠ (⟨0, hg⟩, false)) :
    ∀ l : List (SL g), SNormal hg l → SNormal hg (x :: l)
  | [], _ => by simp [SNormal]
  | b :: e, h => ⟨fun h' => hx h'.1, h⟩

theorem norm_snoc {g : ℕ} (hg : 1 ≤ g) {x : SL g} (hx : x ≠ (⟨0, hg⟩, true)) :
    ∀ l : List (SL g), SNormal hg l → SNormal hg (l ++ [x])
  | [], _ => by simp [SNormal]
  | [a], _ => ⟨fun h' => hx h'.2, by simp [SNormal]⟩
  | a :: b :: e, h => ⟨h.1, norm_snoc hg hx (b :: e) h.2⟩

theorem rankThreeLetter_ne_index_zero {g : ℕ} (hg : 3 ≤ g) (k : Fin 3) (t : Bool) :
    rankThreeLetter g hg k ≠ (⟨0, by omega⟩, t) := by
  fin_cases k <;> simp [rankThreeLetter]

theorem normal_of_mem_support_wordBracket_rankThreeLetter {g : ℕ} (hg : 3 ≤ g) (u : Fin 3 → ℤ) {s : IntWordComb (SL g)}
    (hs : ∀ l ∈ s.support, SNormal (by omega) l) :
    ∀ l ∈ (wordBracket (rankThreeLetter g hg) u s).support, SNormal (by omega) l := by
  classical
  intro l hl
  unfold wordBracket at hl
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hl)
  have hk' := Finsupp.support_smul hk
  rcases Finset.mem_union.mp (Finsupp.support_sub hk') with h | h
  · obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
    exact norm_cons (by omega) (rankThreeLetter_ne_index_zero hg k false) l' (hs l' hl')
  · obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
    exact norm_snoc (by omega) (rankThreeLetter_ne_index_zero hg k true) l' (hs l' hl')

end MagnusRankThree
end PadicSections
