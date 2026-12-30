import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Semicontinuity
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem genericDimension_of (hXt : PlaceDivisorEleventhStatement) (hJ8 : J8) (hJR : CurveWithFormFifthStatement) (hJ8L : J8L) (hAv : PlaceDivisorSixthStatement) (hPv : PlaceDivisorSecondStatement) : J6c := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hCm L P hL hP
  have hC : C.IsCurveModel := hCm.1
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hg : B.IsGenus Ω C.F (C.g : ℤ) := hC.2.1
  have hdeg : ∀ V : B.HPlace Ω C.F, V.deg = 1 := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.2.2.2.1
  have hκ : C.κ.deg = (C.g : ℤ) - 1 := hC.2.2.2.2.2.2.2.2.2.1
  have hinf : C.IsRationalPointOver ⊥ C.inf := hC.2.2.2.2.2.2.2.1
  have hκs : ∀ V ∈ C.κ.support, C.IsRationalPointOver ⊥ V := hC.2.2.2.2.2.2.2.2.1
  have hdg : ∀ D : C.Dv, D.deg = B.degHom Ω C.F D := fun _ => rfl
  have hd1 : ∀ V : C.CurvePlace₂, B.degHom Ω C.F (Finsupp.single V 1) = 1 := fun V => by
    show B.HDiv.deg _ = 1
    rw [PadicSections.G.RiemannRochInterpolation.deg_single, hdeg]
    simp
  have hdEP : ∀ R : Fin C.g → C.CurvePlace₂, (C.PlaceSumDivisor₂ R).deg = C.g := by
    intro R
    rw [hdg]
    unfold Cv.PlaceSumDivisor₂
    rw [map_sum]
    simp [hd1]
  have hdN : (C.nInf C.g).deg = C.g := by
    rw [hdg]
    unfold Cv.nInf
    rw [map_zsmul, hd1]
    simp
  obtain ⟨Kc, hKd, hRR⟩ := PadicSections.G.RiemannRochInterpolation.canon hF hg
  let Dd : C.Dv := Kc - C.κ + C.nInf C.g
  have hDd : Dd.deg = 2 * (C.g : ℤ) - 1 := by
    show (Kc - C.κ + C.nInf C.g).deg = _
    rw [hdg, map_add, map_sub, ← hdg, ← hdg, ← hdg, hKd, hκ, hdN]
    ring
  have hℓDd : C.ℓ Dd = C.g := by
    have h1 := hRR Dd
    have h2 : Kc - Dd = C.κ - C.nInf C.g := by
      show Kc - (Kc - C.κ + C.nInf C.g) = _
      abel
    have h3 : (C.κ - C.nInf C.g).deg < 0 := by
      rw [hdg, map_sub, ← hdg, ← hdg, hκ, hdN]
      omega
    rw [h2, PadicSections.G.RiemannRochInterpolation.finrank_zero hF h3, hDd] at h1
    unfold Cv.ℓ
    omega
  obtain ⟨Qn, -, -, hQn⟩ := hAv p K k Ω hp hU C hC {Dd} ∅
  have hQ0 : C.ℓ (Dd - ∑ i ∈ Finset.range C.g, C.pnt (Qn i)) = 0 := by
    rw [hQn Dd (Finset.mem_singleton_self _) C.g, hℓDd, Nat.sub_self]
  let Q : Fin C.g → C.CurvePlace₂ := fun j => Qn j
  have hEQ : C.PlaceSumDivisor₂ Q = ∑ i ∈ Finset.range C.g, C.pnt (Qn i) := by
    unfold Cv.PlaceSumDivisor₂ Cv.pnt
    exact Fin.sum_univ_eq_sum_range (fun i => Finsupp.single (Qn i) 1) C.g
  have hA : ∀ V ∈ (C.κ - C.nInf C.g).support, C.IsRationalPointOver L V := by
    intro V hV
    have hbot : C.IsRationalPointOver ⊥ V := by
      rcases Finset.mem_union.1 (Finsupp.support_sub hV) with h | h
      · exact hκs V h
      · have hs : (C.nInf C.g).support ⊆ {C.inf} := by
          unfold Cv.nInf
          exact (Finsupp.support_smul).trans Finsupp.support_single_subset
        rw [Finset.mem_singleton.1 (hs h)]
        exact hinf
    refine (hPv p K k Ω hp hU C hC L V).2 fun f hf hfV => ?_
    exact (bot_le (a := L)) (((hPv p K k Ω hp hU C hC ⊥ V).1 hbot) f hf hfV)
  have hsemi := ell_add_generic_tupleDivisor_le hXt hJ8 hJR hJ8L hp hU C hC L hL P hP (C.κ - C.nInf C.g) hA Q
  have hQℓ : C.ℓ (C.κ - C.nInf C.g + C.PlaceSumDivisor₂ Q) = 0 := by
    have h1 := hRR (C.κ - C.nInf C.g + C.PlaceSumDivisor₂ Q)
    have h2 : Kc - (C.κ - C.nInf C.g + C.PlaceSumDivisor₂ Q) = Dd - C.PlaceSumDivisor₂ Q := by
      show _ = Kc - C.κ + C.nInf C.g - C.PlaceSumDivisor₂ Q
      abel
    have h3 : (C.κ - C.nInf C.g + C.PlaceSumDivisor₂ Q).deg = (C.g : ℤ) - 1 := by
      rw [hdg, map_add, map_sub, ← hdg, ← hdg, ← hdg, hκ, hdN, hdEP]
      ring
    rw [h2, h3] at h1
    have h4 : C.ℓ (Dd - C.PlaceSumDivisor₂ Q) = 0 := by rw [hEQ]; exact hQ0
    unfold Cv.ℓ at h4 ⊢
    rw [h4] at h1
    omega
  have e : C.κ + C.PlaceSumDivisor₂ P - C.nInf C.g = C.κ - C.nInf C.g + C.PlaceSumDivisor₂ P := by abel
  rw [e]
  exact Nat.le_zero.1 (hQℓ ▸ hsemi)

end PadicSections.G.ThetaVarieties
