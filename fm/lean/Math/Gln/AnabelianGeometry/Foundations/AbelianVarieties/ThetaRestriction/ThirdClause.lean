import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.Clauses
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.PushforwardPoints
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.DivisorIndependence
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.NonvanishingDenominator
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThirdClause

open GaloisBlockDivisor

theorem thetaRestrictionThirdClause_of (hJh : PlaceDivisorSeventhStatement) (hAv : PlaceDivisorSixthStatement) (hAc : PlaceDivisorThirdStatement) : Clauses₂.SplittingNonvanishingCover := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T Φ d η i L n A f e hJ hL hn hA hf he Y V
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨hF, hgen, -, -, -, -, -, hinf, -, hκ, -⟩ := hC.1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hd1 : ∀ W : C.CurvePlace₂, B.degHom Ω C.F (C.pnt W) = 1 :=
    Cv.deg_single_one_of_place_deg_one₂ (fun W => PadicSections.V.CPDeg1_main Ω C.F hF W)
  have hdg : ∀ X : C.Dv, X.deg = B.degHom Ω C.F X := fun X => rfl
  obtain ⟨Kc, hKcd, hRR⟩ := RiemannRochInterpolation.canon hF hgen
  obtain ⟨-, hdz, -⟩ := hJh p K k Ω hp hU C hC.1 Φ d hJ.2.1
  have hdeg0 : ∀ X : T.M, B.degHom Ω C.F (i X : C.Dv) = 0 := fun X => (i X).2
  have hE : B.degHom Ω C.F (C.κ + (i Y : C.Dv) + C.pnt C.inf - C.pnt V) = (C.g : ℤ) - 1 := by
    rw [map_sub, map_add, map_add, hdeg0, hd1, hd1, ← hdg, hκ]; ring
  have hth : ∀ X : T.M, C.ℓ (C.κ + (i Y : C.Dv) + C.pnt C.inf - C.pnt V + (i X : C.Dv)) = 0 →
      T.ϑ (Y + e V + X) ≠ 0 := by
    intro X h0
    rw [hJ.2.2.2.1]
    refine mul_ne_zero (Units.ne_zero _) ?_
    have heq : C.κ + (i (Y + e V + X) : C.Dv) =
        C.κ + (i Y : C.Dv) + C.pnt C.inf - C.pnt V + (i X : C.Dv) := by
      rw [map_add, map_add, AddSubgroup.coe_add, AddSubgroup.coe_add, he V]; abel
    rw [heq]
    intro hz
    have hdD : (C.κ + (i Y : C.Dv) + C.pnt C.inf - C.pnt V + (i X : C.Dv)).deg = (C.g : ℤ) - 1 := by
      rw [hdg, map_add, hE, hdeg0]; ring
    exact ((hdz _ hdD).1 hz) h0

  obtain ⟨E, hEd⟩ : ∃ E : C.Dv, E = C.κ + (i Y : C.Dv) + C.pnt C.inf - C.pnt V := ⟨_, rfl⟩
  rw [← hEd] at hE hth
  have hD1 : B.degHom Ω C.F (E + C.g • C.pnt C.inf) = 2 * (C.g : ℤ) - 1 := by
    rw [map_add, map_nsmul, hE, hd1]; simp; ring
  have hl1 : C.ℓ (E + C.g • C.pnt C.inf) = C.g := by
    have h := RiemannRochInterpolation.riemannRoch_of_two_mul_genus_sub_two_lt_deg hF hgen (X := E + C.g • C.pnt C.inf) (by rw [hdg, hD1]; omega)
    rw [hdg, hD1] at h
    unfold Cv.ℓ; omega
  obtain ⟨Q, -, hQp, hQl⟩ := hAv p K k Ω hp hU C hC.1 {E + C.g • C.pnt C.inf} ∅
  obtain ⟨X1d, hyp337⟩ : ∃ X : C.Dv, X = C.g • C.pnt C.inf - ∑ j ∈ Finset.range C.g, C.pnt (Q j) :=
    ⟨_, rfl⟩
  have hX1d : X1d ∈ B.DegreeZeroDivisors Ω C.F := by rw [hyp337]; exact deg_blk hd1 _ _ _
  have hl_1 : C.ℓ (E + X1d) = 0 := by
    have h := hQl _ (Finset.mem_singleton_self _) C.g
    rw [hl1, Nat.sub_self] at h
    have h2 : E + X1d = E + C.g • C.pnt C.inf - ∑ j ∈ Finset.range C.g, C.pnt (Q j) := by
      rw [hyp337]; abel
    rw [h2]; exact h
  have hX1deg : B.degHom Ω C.F X1d = 0 := hX1d
  obtain ⟨D2, hyp125⟩ : ∃ D : C.Dv, D = Kc - E - ((i A : C.Dv) - m • X1d) + C.g • C.pnt C.inf :=
    ⟨_, rfl⟩
  have hD2 : B.degHom Ω C.F D2 = 2 * (C.g : ℤ) - 1 := by
    rw [hyp125, map_add, map_sub, map_sub, map_sub, map_nsmul, map_nsmul, hE, hd1, hdeg0, hX1deg,
      ← hdg, hKcd]
    simp; ring
  have hl2 : C.ℓ D2 = C.g := by
    have h := RiemannRochInterpolation.riemannRoch_of_two_mul_genus_sub_two_lt_deg hF hgen (X := D2) (by rw [hdg, hD2]; omega)
    rw [hdg, hD2] at h
    unfold Cv.ℓ; omega
  obtain ⟨Q', -, hQ'p, hQ'l⟩ := hAv p K k Ω hp hU C hC.1 {E + C.g • C.pnt C.inf, D2} ∅
  obtain ⟨X2d, hyp340⟩ : ∃ X : C.Dv, X = C.g • C.pnt C.inf - ∑ j ∈ Finset.range C.g, C.pnt (Q' j) :=
    ⟨_, rfl⟩
  have hX2d : X2d ∈ B.DegreeZeroDivisors Ω C.F := by rw [hyp340]; exact deg_blk hd1 _ _ _
  have hX2deg : B.degHom Ω C.F X2d = 0 := hX2d
  have hl_2 : C.ℓ (E + X2d) = 0 := by
    have h := hQ'l (E + C.g • C.pnt C.inf) (by simp) C.g
    rw [hl1, Nat.sub_self] at h
    have h2 : E + X2d = E + C.g • C.pnt C.inf - ∑ j ∈ Finset.range C.g, C.pnt (Q' j) := by
      rw [hyp340]; abel
    rw [h2]; exact h
  have hl_3 : C.ℓ (E + ((i A : C.Dv) - m • X1d - X2d)) = 0 := by
    have h := hQ'l D2 (by simp) C.g
    rw [hl2, Nat.sub_self] at h
    have h2 : Kc - (E + ((i A : C.Dv) - m • X1d - X2d)) =
        D2 - ∑ j ∈ Finset.range C.g, C.pnt (Q' j) := by
      rw [hyp125, hyp340]; abel
    have h3 := hRR (E + ((i A : C.Dv) - m • X1d - X2d))
    have h4 : B.degHom Ω C.F (E + ((i A : C.Dv) - m • X1d - X2d)) = (C.g : ℤ) - 1 := by
      rw [map_add, map_sub, map_sub, map_nsmul, hE, hdeg0, hX1deg, hX2deg]; simp
    unfold Cv.ℓ at h
    rw [h2, h] at h3
    have h5 := h3
    rw [hdg, h4] at h5
    unfold Cv.ℓ; omega
  have hinfix : ∀ σ : Ω ≃ₐ[K] Ω, C.gp σ C.inf = C.inf := fun σ =>
    ((hAc p K k Ω hp hU C hC.1).2.2 σ).2.2 ⊥ C.inf hinf (fix_bot σ)
  have hfixP : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → ∀ W, C.IsRationalPointOver (k0 K k Ω) W → C.gp σ W = W :=
    fun σ hσ W hW => ((hAc p K k Ω hp hU C hC.1).2.2 σ).2.2 (k0 K k Ω) W hW
      (fun c hc => hσ c (baseFixedField_le_of_closed hU L hL hc))
  obtain ⟨X1, hX1i⟩ : ∃ X : T.M, (i X : C.Dv) = X1d := ⟨i.symm ⟨X1d, hX1d⟩, by simp⟩
  obtain ⟨X2, hX2i⟩ : ∃ X : T.M, (i X : C.Dv) = X2d := ⟨i.symm ⟨X2d, hX2d⟩, by simp⟩
  have hfix : ∀ X : T.M, (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) →
      C.gs σ (i X : C.Dv) = (i X : C.Dv)) → T.IsFixedOverSubfield L X := by
    intro X h σ hσ
    apply i.injective; apply Subtype.ext
    rw [hJ.2.2.2.2.2.1 σ X]; exact h σ hσ
  have hFx1 : T.IsFixedOverSubfield L X1 := hfix X1 fun σ hσ => by
    rw [hX1i, hyp337]; exact gs_nsmul_pnt_sub_sum_pnt σ _ _ _ (hinfix σ) (fun j => hfixP σ hσ _ (hQp j).1)
  have hFx2 : T.IsFixedOverSubfield L X2 := hfix X2 fun σ hσ => by
    rw [hX2i, hyp340]; exact gs_nsmul_pnt_sub_sum_pnt σ _ _ _ (hinfix σ) (fun j => hfixP σ hσ _ (hQ'p j).1)
  have hFxl : T.IsFixedOverSubfield L (A - m • X1 - X2) := by
    intro σ hσ
    have hn1 : σ • (m • X1) = m • (σ • X1) :=
      map_nsmul (DistribSMul.toAddMonoidHom T.M σ) m X1
    rw [smul_sub, smul_sub, hn1, hA σ hσ, hFx1 σ hσ, hFx2 σ hσ]
  have hil : (i (A - m • X1 - X2) : C.Dv) = (i A : C.Dv) - m • X1d - X2d := by
    rw [map_sub, map_sub, map_nsmul, AddSubgroup.coe_sub, AddSubgroup.coe_sub,
      AddSubgroup.coe_nsmul, hX1i, hX2i]
  refine ⟨Fin.cons (A - m • X1 - X2) (Fin.cons X2 (fun _ : Fin m => X1)), ?_, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) j
    · simpa using hFxl
    · simpa using hFx2
    · simpa using hFx1
  · rw [Fin.sum_cons, Fin.sum_cons, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; abel
  · unfold ThetaVarietyData.ThetaTranslateProduct
    rw [Finset.prod_ne_zero_iff]
    intro j _
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) j
    · simp only [Fin.cons_zero]; apply hth; rw [hil]; exact hl_3
    · simp only [Fin.cons_succ, Fin.cons_zero]; apply hth; rw [hX2i]; exact hl_2
    · simp only [Fin.cons_succ]; apply hth; rw [hX1i]; exact hl_1

end ThirdClause

end PadicSections.G.ThetaVarieties
