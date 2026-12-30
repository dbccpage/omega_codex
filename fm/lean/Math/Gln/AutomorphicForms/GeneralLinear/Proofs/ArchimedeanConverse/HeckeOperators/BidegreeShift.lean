import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeveralPlaceOperators

open Finset
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeOperatorTranslateSum
open GeneralLinearForms.EigenvectorFromZeros

variable {m : ℕ}

abbrev ExponentVectorPair (m : ℕ) := (Fin m → ℤ) × (Fin m → ℤ)
def deg (x : ExponentVectorPair m) : ℤ × ℤ := (∑ i, x.1 i, ∑ i, x.2 i)
abbrev BidegreeShiftOperator (m : ℕ) : Fin m ⊕ Fin m → (ExponentVectorPair m → ℂ) → ExponentVectorPair m → ℂ := Sum.elim (fun i : Fin m => EsL (i.val + 1)) fun i : Fin m => EsR (i.val + 1)
def wt (i : Fin m ⊕ Fin m) : ℤ × ℤ := Sum.elim (fun i : Fin m => ((i.val + 1 : ℤ), (0 : ℤ))) (fun i : Fin m => ((0 : ℤ), (i.val + 1 : ℤ))) i

def Loc (T : (ExponentVectorPair m → ℂ) → ExponentVectorPair m → ℂ) (w : ℤ × ℤ) : Prop := T 0 = 0 ∧ ∀ F F' l, (∀ x, deg x = deg l - w → F x = F' x) → T F l = T F' l

theorem loc_id : Loc (m := m) id 0 := ⟨rfl, fun F F' l h => h l (by simp)⟩

theorem loc_comp {T T' : (ExponentVectorPair m → ℂ) → ExponentVectorPair m → ℂ} {w w' : ℤ × ℤ} (h : Loc T w) (h' : Loc T' w') : Loc (T ∘ T') (w + w') :=
  ⟨by show T (T' 0) = 0; rw [h'.1, h.1], fun F F' l H => h.2 _ _ l fun x hx => h'.2 _ _ x fun y hy => H y (by rw [hy, hx]; abel)⟩

theorem loc_iter {T : (ExponentVectorPair m → ℂ) → ExponentVectorPair m → ℂ} {w : ℤ × ℤ} (h : Loc T w) (N : ℕ) : Loc T^[N] (N • w) := by
  induction N with
  | zero => simpa using loc_id
  | succ N ih => rw [Function.iterate_succ', succ_nsmul']; exact loc_comp h ih

def WW (L : List (Fin m ⊕ Fin m)) (n : Fin m ⊕ Fin m → ℕ) : ℤ × ℤ := (L.map fun i => n i • wt i).sum

theorem loc_fold (e : Fin m ⊕ Fin m → (ExponentVectorPair m → ℂ) → ExponentVectorPair m → ℂ) (he : ∀ i, Loc (e i) (wt i)) (n : Fin m ⊕ Fin m → ℕ) (L : List (Fin m ⊕ Fin m)) :
    Loc (fun F => L.foldr (fun i G => (e i)^[n i] G) F) (WW L n) := by
  induction L with
  | nil => exact loc_id
  | cons i L ih => exact loc_comp (loc_iter (he i) (n i)) ih

theorem sum_sub (l : Fin m → ℤ) {i : ℕ} {I : Finset (Fin m)} (hI : I ∈ powersetCard i (univ : Finset (Fin m))) :
    ∑ j, (l j - if j ∈ I then 1 else 0) = ∑ j, l j - i := by
  rw [sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, (mem_powersetCard.1 hI).2]; simp

theorem loc_E (i : Fin m ⊕ Fin m) : Loc (BidegreeShiftOperator m i) (wt i) := by
  rcases i with i | i
  · refine ⟨?_, fun F F' l H => ?_⟩
    · funext l; simp [EsL, ElementaryShiftOnSequences]
    · simp only [Sum.elim_inl, EsL, ElementaryShiftOnSequences]
      split_ifs
      · refine sum_congr rfl fun I hI => H _ ?_
        simp only [deg, wt, Sum.elim_inl, sum_sub l.1 hI]
        ext <;> simp
      · rfl
  · refine ⟨?_, fun F F' l H => ?_⟩
    · funext l; simp [EsR, ElementaryShiftOnSequences]
    · simp only [Sum.elim_inr, EsR, ElementaryShiftOnSequences]
      split_ifs
      · refine sum_congr rfl fun I hI => H _ ?_
        simp only [deg, wt, Sum.elim_inr, sum_sub l.2 hI]
        ext <;> simp
      · rfl

abbrev dd (m : ℕ) : ExponentVectorPair m → ℂ := fun x => d0 x.1 * d0 x.2

theorem zero_of {x : Fin m → ℤ} (h : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 0) : x = 0 :=
  funext fun i => (sum_eq_zero_iff_of_nonneg fun i _ => h i).1 hs i (mem_univ i)

theorem neg_of {x : Fin m → ℤ} (hs : ∑ i, x i < 0) : ∃ i, x i < 0 := by
  by_contra h
  push Not at h
  exact absurd (sum_nonneg fun i _ => h i) (not_le.2 hs)

end GeneralLinearForms.Proofs₂.HeckeOperatorTranslateSum
