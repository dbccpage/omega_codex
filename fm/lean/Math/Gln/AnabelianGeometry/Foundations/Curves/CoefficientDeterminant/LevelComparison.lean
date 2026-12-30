import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.AdjacentPairs

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem coeffMatrix_det_add_single_two (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {A B₁ : C.Dv} (V : C.CurvePlace₂) (hA : A ≤ B₁) {n : ℕ}
    (f₁ : Module.Basis (Fin n) Ω (B.LSp B₁))
    (f₂ : Module.Basis (Fin (n + 2)) Ω (B.LSp (B₁ + Finsupp.single V 2)))
    (hf : ∀ j, (f₂ (Fin.castSucc (Fin.castSucc j)) : C.F) = f₁ j)
    (h11 : C.cf V (Φ.t V) (B₁ V + 1) (f₂ (Fin.last n).castSucc) = 1)
    (h12 : C.cf V (Φ.t V) (B₁ V + 2) (f₂ (Fin.last n).castSucc) = 0)
    (h21 : C.cf V (Φ.t V) (B₁ V + 1) (f₂ (Fin.last (n + 1))) = 0)
    (h22 : C.cf V (Φ.t V) (B₁ V + 2) (f₂ (Fin.last (n + 1))) = 1)
    (e₁ : Fin n ≃ C.I A B₁) (e₂ : Fin (n + 2) ≃ C.I A (B₁ + Finsupp.single V 2))
    (m₁ : Φ.Mono (fun i => (e₁ i).1)) (m₂ : Φ.Mono (fun i => (e₂ i).1)) :
    (Φ.mat (fun i => (e₂ i).1) fun j => (f₂ j : C.F)).det =
      (Φ.mat (fun i => (e₁ i).1) fun j => (f₁ j : C.F)).det := by
  haveI := Φ.isStrictTotalOrder_frame_lex
  obtain ⟨k, hk1, hk2⟩ := exists_adjacent_positions_of_monotone_enumeration Φ V hA e₂ m₂
  have hlow : ∀ (j : Fin n) (i : ℤ), B₁ V < i → C.cf V (Φ.t V) i (f₂ (Fin.castSucc (Fin.castSucc j))) = 0 := by
    intro j i hi
    rw [hf]
    exact laurentCoeff_eq_zero_of_lt hc Φ (f₁ j).2 V i hi
  have hne : ∀ j : Fin n, Fin.castSucc (Fin.castSucc j) ≠ (Fin.last n).castSucc := by
    intro j h
    exact (Fin.castSucc_lt_last j).ne (Fin.castSucc_injective _ h)
  have hne2 : ∀ j : Fin (n + 1), Fin.castSucc j ≠ Fin.last (n + 1) := fun j => (Fin.castSucc_lt_last j).ne
  rw [det_eq_det_submatrix_of_adjacent_rows _ k]
  · congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Frm.mat, Matrix.of_apply, hf]
    have hrow : (fun i => (e₂ ((k.castSucc).succAbove (k.succAbove i))).1) = fun i => (e₁ i).1 := by
      refine eq_of_rel_monotone_of_range_eq Φ.lex _ _ ?_ m₁ ?_
      · intro i i' h
        exact m₂ _ _ ((Fin.strictMono_succAbove _) ((Fin.strictMono_succAbove _) h))
      · ext x
        constructor
        · rintro ⟨i, rfl⟩
          set s := (k.castSucc).succAbove (k.succAbove i)
          have hs := (mem_range_succAbove_succAbove_iff k s).1 ⟨i, rfl⟩
          set y := e₂ s
          have hy1 : y.1 ≠ (V, B₁ V + 1) := by
            intro h
            apply hs.1
            rw [← e₂.symm_apply_apply s, ← e₂.symm_apply_apply k.castSucc]
            congr 1
            exact Subtype.ext (h.trans hk1.symm)
          have hy2 : y.1 ≠ (V, B₁ V + 2) := by
            intro h
            apply hs.2
            rw [← e₂.symm_apply_apply s, ← e₂.symm_apply_apply k.succ]
            congr 1
            exact Subtype.ext (h.trans hk2.symm)
          have hyI : A y.1.1 < y.1.2 ∧ y.1.2 ≤ B₁ y.1.1 := by
            refine ⟨y.2.1, ?_⟩
            have h2 := y.2.2
            rw [add_single_two_apply] at h2
            by_cases hW : y.1.1 = V
            · rw [if_pos hW] at h2
              have a1 : y.1.2 ≠ B₁ V + 1 := fun h => hy1 (Prod.ext hW h)
              have a2 : y.1.2 ≠ B₁ V + 2 := fun h => hy2 (Prod.ext hW h)
              rw [hW] at h2 ⊢
              omega
            · rw [if_neg hW] at h2
              omega
          let z : C.I A B₁ := ⟨y.1, hyI⟩
          refine ⟨e₁.symm z, ?_⟩
          show (e₁ (e₁.symm z)).1 = y.1
          rw [Equiv.apply_symm_apply]
        · rintro ⟨i, rfl⟩
          have hz := (e₁ i).2
          have hB : (e₁ i).1.2 ≤ (B₁ + Finsupp.single V 2 : C.Dv) (e₁ i).1.1 := by
            rw [add_single_two_apply]
            split_ifs <;> omega
          let y : C.I A (B₁ + Finsupp.single V 2) := ⟨(e₁ i).1, hz.1, hB⟩
          have hy1 : e₂.symm y ≠ k.castSucc := by
            intro h
            have h' : (e₂ (e₂.symm y)).1 = (e₂ k.castSucc).1 := by rw [h]
            rw [Equiv.apply_symm_apply, hk1] at h'
            have h3 := hz.2
            rw [show (e₁ i).1 = (V, B₁ V + 1) from h'] at h3
            simp only at h3
            omega
          have hy2 : e₂.symm y ≠ k.succ := by
            intro h
            have h' : (e₂ (e₂.symm y)).1 = (e₂ k.succ).1 := by rw [h]
            rw [Equiv.apply_symm_apply, hk2] at h'
            have h3 := hz.2
            rw [show (e₁ i).1 = (V, B₁ V + 2) from h'] at h3
            simp only at h3
            omega
          obtain ⟨i', hi'⟩ := (mem_range_succAbove_succAbove_iff k (e₂.symm y)).2 ⟨hy1, hy2⟩
          refine ⟨i', ?_⟩
          simp only at hi' ⊢
          rw [hi', Equiv.apply_symm_apply]
    have hri : (e₂ ((k.castSucc).succAbove (k.succAbove i))).1 = (e₁ i).1 := congrFun hrow i
    rw [hri]
  · intro j
    simp only [Frm.mat, Matrix.of_apply, hk1]
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [if_neg (hne2 _).symm, h21]
    · refine Fin.lastCases ?_ (fun j'' => ?_) j'
      · rw [if_pos rfl, h11]
      · rw [if_neg (hne j''), hlow j'' _ (by omega)]
  · intro j
    simp only [Frm.mat, Matrix.of_apply, hk2]
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [if_pos rfl, h22]
    · rw [if_neg (hne2 j')]
      refine Fin.lastCases ?_ (fun j'' => ?_) j'
      · exact h12
      · exact hlow j'' _ (by omega)

end Cv

end PadicSections.G.ThetaVarieties
