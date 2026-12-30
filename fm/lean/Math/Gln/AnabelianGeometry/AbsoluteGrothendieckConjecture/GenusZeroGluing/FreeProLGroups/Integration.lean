import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.FreeProLGroups.WreathProduct

namespace AbsoluteGrothendieck.GenusZeroProLGluing
variable (l : ℕ) [Fact l.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_continuous_basis_diff {r : ℕ} {b : Fin r → F} (hF : Fre l b) (fi : Fin r → F → ℤ_[l])
    (hfi : ∀ i, Continuous (fi i)) :
    ∃ f : F → ℤ_[l], Continuous f ∧ f 1 = 0 ∧ ∀ i y, f (y * b i) = f y + fi i y := by
  have hlc : ∀ (k : ℕ) (i : Fin r), IsLocallyConstant (fun y => PadicInt.toZModPow k (fi i y)) :=
    fun k i => (AbsoluteGrothendieck.SecondMomentDistributions.MM.isLocallyConstant_toZModPow₄ l k).comp_continuous (hfi i)
  choose c hc1 hc2 hc3 using fun k => exists_locallyConstant_basis_diff l hF k (fun i y => PadicInt.toZModPow k (fi i y)) (hlc k)
  have hcomp : ∀ k y, ((c (k + 1) y).cast : ZMod (l ^ k)) = c k y := by
    intro k
    have := locallyConstant_eq_of_basis_diff l hF (fun y => ((c (k + 1) y).cast : ZMod (l ^ k))) (c k)
      ((hc1 (k + 1)).comp _) (hc1 k) (by simp only [hc2, ZMod.cast_zero]) (fun i y => by
        simp only [hc3, ZMod.cast_add (pow_dvd_pow l k.le_succ), add_sub_cancel_left,
          PadicInt.cast_toZModPow _ _ k.le_succ])
    exact fun y => congrFun this y
  obtain ⟨L, hL⟩ := AbsoluteGrothendieck.CrossedHomProP.FiniteQuotientFoxCalculus.exists_padicInt_of_compatible_toZModPow l c hcomp
  refine ⟨L, AbsoluteGrothendieck.CrossedHomProP.FiniteQuotientFoxCalculus.continuous_of_isLocallyConstant_toZModPow l L fun k => ?_, ?_, fun i y => ?_⟩
  · have : (fun v => PadicInt.toZModPow k (L v)) = c k := funext (hL k)
    rw [this]; exact hc1 k
  · exact PadicInt.ext_of_toZModPow.1 fun k => by rw [hL, hc2, map_zero]
  · exact PadicInt.ext_of_toZModPow.1 fun k => by rw [map_add, hL, hL, hc3]

end
end AbsoluteGrothendieck.GenusZeroProLGluing
