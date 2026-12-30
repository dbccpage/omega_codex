import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.WordOperator

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

theorem HzkLkaW3_twapp {W : Type} [CommRing W] {pW : W} {Sg : Type} (M : Model W pW Sg) (κ : ℕ)
    (u v : List Sg) : M.ModelWordOperator κ (u ++ v) = M.ModelWordOperator κ v * M.ModelWordOperator κ u := by
  unfold Model.ModelWordOperator
  rw [List.foldl_append]
  have key : ∀ (B : Module.End (PowerQuotientRing W pW κ) (M.A κ)) (v : List Sg),
      v.foldl (fun B d => M.T d κ * B) B = v.foldl (fun B d => M.T d κ * B) 1 * B := by
    intro B v
    induction v generalizing B with
    | nil => simp
    | cons d v ih =>
      rw [List.foldl_cons, List.foldl_cons, ih, ih (M.T d κ * 1), mul_one, mul_assoc]
  exact key _ v

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X)) (ist : Idx X.J X.t)

def BaseDigit (i pos : ℕ) : Fin (qq X) := ⟨i / qq X ^ pos % qq X, Nat.mod_lt _ (NeZero.pos _)⟩

def WordWithDigits (w : List (LetterTuple X)) (i : ℕ) : List (LetterTuple X) :=
  List.ofFn (fun pos : Fin w.length => Function.update (w.get pos) ist (BaseDigit X i pos))

theorem length_wordWithDigits (w : List (LetterTuple X)) (i : ℕ) : (WordWithDigits X ist w i).length = w.length :=
  List.length_ofFn

theorem wordValue_wordWithDigits_eq_update (w : List (LetterTuple X)) (i : ℕ) (hi : i < qq X ^ w.length) :
    DigitWordValue (qq X) ((WordWithDigits X ist w i).map (LetterToNat X)) =
      Function.update (DigitWordValue (qq X) (w.map (LetterToNat X))) ist i := by
  funext j
  rw [digitWordValue_eq_sum_range, List.length_map, length_wordWithDigits]
  by_cases hj : j = ist
  · subst hj
    rw [Function.update_self]
    conv_rhs => rw [← Nat.mod_eq_of_lt hi, ← sum_digits_mul_pow_eq_mod]
    refine Finset.sum_congr rfl fun pos hpos => ?_
    rw [Finset.mem_range] at hpos
    rw [List.getD_eq_getElem _ _ (by simp [length_wordWithDigits, hpos])]
    congr 1
    unfold WordWithDigits
    rw [List.getElem_map, List.getElem_ofFn]
    simp [LetterToNat, BaseDigit]
  · rw [Function.update_of_ne hj, digitWordValue_eq_sum_range, List.length_map]
    refine Finset.sum_congr rfl fun pos hpos => ?_
    rw [Finset.mem_range] at hpos
    rw [List.getD_eq_getElem _ _ (by simp [length_wordWithDigits, hpos]),
      List.getD_eq_getElem _ _ (by simp [hpos])]
    congr 1
    unfold WordWithDigits
    rw [List.getElem_map, List.getElem_ofFn, List.getElem_map]
    simp [LetterToNat, Function.update_of_ne hj]

theorem Tht_digitWordValue_eq_Tw_wordWithDigits (hGt : Gt.IsGeometricModel) (κ : ℕ) (w : List (LetterTuple X)) (i : ℕ) (hi : i < qq X ^ w.length)
    (a : Gt.A (κ + 1)) :
    LevelThetaOperator X om Gt ist κ w.length (DigitWordValue (qq X) (w.map (LetterToNat X))) i a =
      Gt.toModel.ModelWordOperator (κ + 1) (WordWithDigits X ist w i) a := by
  rw [wordOperator_eq_iterate_psi_prod_pow X om Gt hGt, length_wordWithDigits, wordValue_wordWithDigits_eq_update X ist w i hi]
  rfl

theorem action_digitWordValue_eq_model_word_action (hGt : Gt.IsGeometricModel) (κ : ℕ) (w : List (LetterTuple X)) (a : Gt.A (κ + 1)) :
    LevelThetaOperator X om Gt ist κ w.length (DigitWordValue (qq X) (w.map (LetterToNat X)))
      (DigitWordValue (qq X) (w.map (LetterToNat X)) ist) a = Gt.toModel.ModelWordOperator (κ + 1) w a := by
  rw [wordOperator_eq_iterate_psi_prod_pow X om Gt hGt]
  unfold LevelThetaOperator
  rw [Function.update_eq_self]

theorem foldr_eq_twoAdicTraceWeights_wordWithDigits (hGt : Gt.IsGeometricModel) (κ : ℕ) (w : List (LetterTuple X)) (l : List ℕ)
    (hl : ∀ i ∈ l, i < qq X ^ w.length) (a : Gt.A (κ + 1)) :
    l.foldr (fun i a => LevelThetaOperator X om Gt ist κ w.length (DigitWordValue (qq X) (w.map (LetterToNat X))) i a) a =
      Gt.toModel.ModelWordOperator (κ + 1) ((l.map (WordWithDigits X ist w)).reverse.flatten) a := by
  induction l with
  | nil => simp [Model.ModelWordOperator]; rfl
  | cons i l ih =>
    have h1 := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    have h2 := Tht_digitWordValue_eq_Tw_wordWithDigits X om Gt ist hGt κ w i (hl i List.mem_cons_self)
      (show Gt.A (κ + 1) from Gt.toModel.ModelWordOperator (κ + 1) ((l.map (WordWithDigits X ist w)).reverse.flatten) a)
    rw [List.foldr_cons, h1]
    refine h2.trans ?_
    rw [List.map_cons, List.reverse_cons, List.flatten_append, HzkLkaW3_twapp, List.flatten_singleton]
    rfl

theorem mem_of_mem_wordWithDigits (j : Fin X.J) (hist : (∃ i, ist = Sum.inr i) ∨ ∃ j', j' ≠ j ∧ ist = Sum.inl (j', 0))
    (w : List (LetterTuple X)) (hw : ∀ d ∈ w, d ∈ Slj X j) (i : ℕ) : ∀ d ∈ WordWithDigits X ist w i, d ∈ Slj X j := by
  intro d hd
  obtain ⟨pos, rfl⟩ := List.mem_ofFn.1 hd
  have h0 := hw _ (List.get_mem w pos)
  have hne : ∀ (j'' : Fin X.J) (c : Fin 3), (j'' = j ∨ c ≠ 0) → (Sum.inl (j'', c) : Idx X.J X.t) ≠ ist := by
    intro j'' c hc h
    rcases hist with ⟨i', hi'⟩ | ⟨j', hj', hi'⟩
    · rw [hi'] at h; cases h
    · rw [hi'] at h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      rcases hc with hc | hc
      · exact hj' (h.1.symm.trans hc)
      · exact hc h.2
  have hp : ∀ (j'' : Fin X.J) (c : Fin 3), (j'' = j ∨ c ≠ 0) →
      prj X j'' (Function.update (w.get pos) ist (BaseDigit X i pos)) c = prj X j'' (w.get pos) c := by
    intro j'' c hc
    simp only [prj]
    rw [Function.update_of_ne (hne j'' c hc)]
  refine ⟨?_, fun j' hj' => ?_⟩
  · have : prj X j (Function.update (w.get pos) ist (BaseDigit X i pos)) = prj X j (w.get pos) :=
      funext fun c => hp j c (Or.inl rfl)
    rw [this]; exact h0.1
  · have h1 := h0.2 j' hj'
    simp only [BackgroundLetterSet, Set.mem_setOf_eq] at h1 ⊢
    rw [hp j' 1 (Or.inr (by decide)), hp j' 2 (Or.inr (by decide))]
    exact h1

theorem map_proj_wordWithDigits (j : Fin X.J) (hist : (∃ i, ist = Sum.inr i) ∨ ∃ j', j' ≠ j ∧ ist = Sum.inl (j', 0))
    (w : List (LetterTuple X)) (i : ℕ) : (WordWithDigits X ist w i).map (prj X j) = w.map (prj X j) := by
  unfold WordWithDigits
  rw [List.map_ofFn]
  conv_rhs => rw [← List.ofFn_get w, List.map_ofFn]
  congr 1
  funext pos
  funext c
  simp only [Function.comp, prj]
  rw [Function.update_of_ne]
  intro h
  rcases hist with ⟨i', hi'⟩ | ⟨j', hj', hi'⟩
  · rw [hi'] at h; cases h
  · rw [hi'] at h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    exact hj' h.1.symm

end

end Hzk
end G
end PadicSections
