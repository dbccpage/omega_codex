import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaLevelOne.CoefficientRelation
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.PrincipalDegree
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.NegativeDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace EffectiveDecomposition

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem sum_pnt_apply_of_injective {m : ℕ} (Q : Fin m → C.CurvePlace₂) (hQ : Function.Injective Q) (V : C.CurvePlace₂) :
    (∑ k, C.pnt (Q k)) V = if V ∈ Set.range Q then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp only [Cv.pnt, Finsupp.single_apply]
  split_ifs with h
  · obtain ⟨k0, rfl⟩ := h
    rw [Finset.sum_eq_single k0 (fun k _ hk => if_neg fun h => hk (hQ h)) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun k _ => if_neg fun h' => h ⟨k, h'⟩

theorem eq_zero_of_deg_lt_card_zeros [IsAlgClosed Ω] (hF : B.IsFunField Ω C.F)
    (hCf : ∀ (V : C.CurvePlace₂) (t : C.F), B.IsUnif V t → ∀ (f : C.F) (N : ℤ),
      (V.1.valuation f ≤ V.1.valuation t ^ (-N) ↔ ∀ j, N < j → C.cf V t j f = 0))
    (τ : C.CurvePlace₂ → C.F) (hτ : ∀ V, B.IsUnif V (τ V)) {Z : C.Dv} {G : C.F} (hG : G ∈ B.LSp Z)
    {m : ℕ} (Q : Fin m → C.CurvePlace₂) (hQ : Function.Injective Q) (hm : Z.deg < m)
    (hz : ∀ k, C.cf (Q k) (τ (Q k)) (Z (Q k)) G = 0) : G = 0 := by
  have hInL := Cv.curveDivisor_inL_of_mem_riemannRochSpace hG
  have hL : G ∈ B.LSp (Z - ∑ k, C.pnt (Q k)) := by
    apply Submodule.subset_span
    intro V t ht
    rw [Finsupp.sub_apply, sum_pnt_apply_of_injective Q hQ V]
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h
      rw [UniformizerValuationRelation.unif_val_eq ht (hτ (Q k))]
      have h1 := (hCf _ _ (hτ (Q k)) G (Z (Q k))).1 (hInL _ _ (hτ (Q k)))
      refine (hCf _ _ (hτ (Q k)) G (Z (Q k) - 1)).2 fun j hj => ?_
      rcases eq_or_lt_of_le (show Z (Q k) ≤ j by omega) with h2 | h2
      · rw [← h2]; exact hz k
      · exact h1 j h2
    · simpa using hInL V t ht
  have hdeg : (Z - ∑ k, C.pnt (Q k)).deg < 0 := by
    have hd1 : ∀ W : C.CurvePlace₂, B.degHom Ω C.F (C.pnt W) = 1 :=
      Cv.deg_single_one_of_place_deg_one₂ (fun W => PadicSections.V.CPDeg1_main Ω C.F hF W)
    change B.degHom Ω C.F _ < 0
    rw [map_sub, map_sum]
    simp only [hd1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    change Z.deg - _ < 0
    simp; omega
  rw [PrincipalDivisorDegreeZero₃.riemannRochSpace_eq_bot_of_deg_neg₄ hF _ hdeg] at hL
  exact (Submodule.mem_bot _).1 hL

theorem eff_decomp [IsAlgClosed Ω] (hF : B.IsFunField Ω C.F) :
    ∀ (m : ℕ) (E : C.Dv), 0 ≤ E → E.deg = m → ∃ w : Fin m → C.CurvePlace₂, E = ∑ j, C.pnt (w j) := by
  have hd1 : ∀ W : C.CurvePlace₂, B.degHom Ω C.F (C.pnt W) = 1 :=
    Cv.deg_single_one_of_place_deg_one₂ (fun W => PadicSections.V.CPDeg1_main Ω C.F hF W)
  intro m
  induction m with
  | zero =>
    intro E hE hd
    refine ⟨Fin.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    by_contra hne
    obtain ⟨V, hV⟩ := Finsupp.ne_iff.1 hne
    have hpos : 0 < E V := lt_of_le_of_ne (hE V) (Ne.symm (by simpa using hV))
    have := DivisorDegreeRank.divisor_deg_nonneg_of_nonneg₅ hF (show 0 ≤ E - C.pnt V from fun W => by
      by_cases h : W = V
      · subst h; simp [Cv.pnt]; omega
      · simp [Cv.pnt, Ne.symm h]; exact hE W)
    have h2 : (E - C.pnt V).deg = E.deg - 1 := by
      change B.degHom Ω C.F _ = B.degHom Ω C.F E - 1
      rw [map_sub, hd1]
    rw [h2, hd] at this; simp at this
  | succ k ih =>
    intro E hE hd
    have hne : E ≠ 0 := by rintro rfl; simp [B.HDiv.deg] at hd; omega
    obtain ⟨V, hV⟩ := Finsupp.ne_iff.1 hne
    have hpos : 0 < E V := lt_of_le_of_ne (hE V) (Ne.symm (by simpa using hV))
    have hE' : 0 ≤ E - C.pnt V := fun W => by
      by_cases h : W = V
      · subst h; simp [Cv.pnt]; omega
      · simp [Cv.pnt, Ne.symm h]; exact hE W
    have hd' : (E - C.pnt V).deg = k := by
      change B.degHom Ω C.F _ = _
      rw [map_sub, hd1]; change E.deg - 1 = _; rw [hd]; push_cast; ring
    obtain ⟨w, hw⟩ := ih _ hE' hd'
    refine ⟨Fin.cons V w, ?_⟩
    rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [← hw]; abel

end EffectiveDecomposition

end PadicSections.G.ThetaVarieties
