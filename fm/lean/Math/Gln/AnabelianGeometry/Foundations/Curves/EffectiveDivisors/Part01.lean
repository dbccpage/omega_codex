import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.Statement
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.SpecialDivisorStatements
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.PointFieldFinitelyGenerated
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem FixedIntegerMultiples.fieldOfDefinition_le_of_fixedOver {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {X : T.M}
    (hX : T.IsFixedOverSubfield L X) : T.fl X ≤ L := by
  intro a ha
  refine ((c0_of p K k Ω hp hU).2.1 L hL).2 a fun σ hσ => ?_
  have h0 : σ • X - X ∈ T.Λ := by rw [hX σ hσ, sub_self]; exact T.Λ.zero_mem
  exact hT.o5f X σ h0 a ha

theorem FixedIntegerMultiples.fx_zsmul_of_fx {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
    {L : IntermediateField K Ω} {X : T.M} (hX : T.IsFixedOverSubfield L X) (m : ℤ) : T.IsFixedOverSubfield L (m • X) := by
  intro σ hσ
  have e : σ • (m • X) = m • (σ • X) := map_zsmul (DistribSMul.toAddMonoidHom T.M σ) m X
  rw [e, hX σ hσ]

theorem FixedIntegerMultiples.y1I (hCo : SpecialDivisorStatements.GenericPointUniqueDifference) (hTk : SpecialDivisorStatements.DivisorFieldOfNonzeroMultiple) : EffectiveDivisorStatements.Y1I := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C hC T₀ Φ d η i hJd hT₀ ι hι n₀ hn₀ π hπ hg
  have hk : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have : IsAlgClosed Ω := hU.2.2.1
  have hdeg1 : ∀ V : C.CurvePlace₂, V.deg = 1 := (PadicSections.V.CBaseT_base Ω C.F hC.1).2.2.2.2.2.1
  have hmemV : ∀ V : C.CurvePlace₂, C.pnt V - C.pnt C.inf ∈ B.DegreeZeroDivisors Ω C.F := by
    intro V
    show B.degHom Ω C.F (C.pnt V - C.pnt C.inf) = 0
    rw [map_sub]
    show B.HDiv.deg (C.pnt V) - B.HDiv.deg (C.pnt C.inf) = 0
    unfold Cv.pnt B.HDiv.deg
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), hdeg1, hdeg1]
    simp
  let yV : C.CurvePlace₂ → T₀.M := fun V => i.symm ⟨_, hmemV V⟩
  have hiyV : ∀ V, (i (yV V) : C.Dv) = C.pnt V - C.pnt C.inf := fun V => by
    show ((i (i.symm ⟨_, hmemV V⟩)) : C.Dv) = _
    rw [AddEquiv.apply_symm_apply]
  have hπV : ∀ V, π V = ι (n₀ • ZarhinThetaJacobians.cl T₀ (yV V)) := fun V => hπ V (yV V) (hiyV V)
  have hiz : ∀ (m : ℤ) (y : T₀.M), (i (m • y) : C.Dv) = m • (i y : C.Dv) := by
    intro m y; rw [map_zsmul]; rfl
  have hisub : ∀ (y y' : T₀.M), (i (y - y') : C.Dv) = (i y : C.Dv) - (i y' : C.Dv) := by
    intro y y'; rw [map_sub]; rfl
  have hflT : ∀ y, T₀.fl y = C.fl (i y : C.Dv) := hJd.2.2.2.2.2.2.1
  have hkey : ∀ (m : ℤ) (y : T₀.M), ι (m • ZarhinThetaJacobians.cl T₀ y) = 0 → m • y ∈ T₀.Λ := by
    intro m y hy
    have h0 : m • ZarhinThetaJacobians.cl T₀ y = 0 := hι (hy.trans (map_zero ι).symm)
    have h1 : ZarhinThetaJacobians.cl T₀ (m • y) = 0 := by
      show (QuotientAddGroup.mk (m • y) : T₀.M ⧸ T₀.Λ) = 0
      rw [QuotientAddGroup.mk_zsmul]; exact h0
    exact (QuotientAddGroup.eq_zero_iff _).1 h1
  have hdiff : ∀ V W : C.CurvePlace₂, (i (yV V - yV W) : C.Dv) = C.pnt V - C.pnt W := by
    intro V W; rw [hisub, hiyV, hiyV]; abel
  have hmem2 : ∀ V W : C.CurvePlace₂, C.pnt V - C.pnt W ∈ B.DegreeZeroDivisors Ω C.F := by
    intro V W; rw [← hdiff]; exact (i (yV V - yV W)).2
  have hclsub : ∀ y y' : T₀.M, ZarhinThetaJacobians.cl T₀ (y - y') = ZarhinThetaJacobians.cl T₀ y - ZarhinThetaJacobians.cl T₀ y' := fun y y' =>
    QuotientAddGroup.mk_sub T₀.Λ y y'
  have hfix : ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → ∀ (m : ℤ), m ≠ 0 → ∀ V W : C.CurvePlace₂,
      T₀.fl (m • (yV V - yV W)) ≤ L → C.fl (C.pnt V - C.pnt W) ≤ L := by
    intro L hL m hm V W hle
    rw [hflT, hiz, hdiff] at hle
    exact hTk p K k Ω hp hU C hC T₀ Φ d η i hJd hT₀ L hL _ (hmem2 V W) m hm hle
  intro n hn
  have hnn : n * n₀ ≠ 0 := mul_ne_zero hn hn₀
  refine ⟨fun P V hP hPV => ?_, fun t ht => ?_⟩
  · have e : ι ((n * n₀) • ZarhinThetaJacobians.cl T₀ (yV V - yV P)) = 0 := by
      rw [hclsub, smul_sub, map_sub, mul_smul, mul_smul, map_zsmul ι n, map_zsmul ι n,
        ← hπV, ← hπV, hPV, sub_self]
    have hm := hkey _ _ e
    have hle : T₀.fl ((n * n₀) • (yV V - yV P)) ≤ k0 K k Ω := by
      rw [hT₀.o5c _ hm]; exact bot_le
    exact hCo p K k Ω hp hU C hC hg (k0 K k Ω) hk le_rfl P V hP (hfix _ hk _ hnn V P hle)
  · have hinf : π C.inf = 0 := by
      have h0 : (i 0 : C.Dv) = C.pnt C.inf - C.pnt C.inf := by rw [map_zero, sub_self]; rfl
      rw [hπ C.inf 0 h0]
      show ι (n₀ • (QuotientAddGroup.mk 0 : T₀.M ⧸ T₀.Λ)) = 0
      rw [QuotientAddGroup.mk_zero, smul_zero, map_zero]
    obtain ⟨V₀, hV₀⟩ := ht C.inf
    rw [hinf, smul_zero, zero_add] at hV₀
    obtain ⟨L, hL, hFx⟩ := hT₀.o5h (yV V₀)
    have hkL : k0 K k Ω ≤ L := ((c0_of p K k Ω hp hU).2.1 L hL).1
    obtain ⟨P, hP⟩ := ((JacobianConstruction.j6 jR_holds) p K k Ω hp hU C hC L hL).1
    have hg0 : 0 < C.g := by omega
    let P₀ : C.CurvePlace₂ := P ⟨0, hg0⟩
    have hP₀ : C.IsGenericPointOver L P₀ := generic_place_anti C le_sup_left P₀ (hP _)
    obtain ⟨V', hV'⟩ := ht P₀
    have e : ι ((n * n₀) • ZarhinThetaJacobians.cl T₀ (yV V' - yV P₀ - yV V₀)) = 0 := by
      rw [hclsub, hclsub, smul_sub, smul_sub, map_sub, map_sub, mul_smul, mul_smul, mul_smul,
        map_zsmul ι n, map_zsmul ι n, map_zsmul ι n, ← hπV, ← hπV, ← hπV, hV', ← hV₀]
      abel
    have hw := hkey _ _ e
    have hle : T₀.fl ((n * n₀) • (yV V' - yV P₀)) ≤ L := by
      have e2 : (n * n₀) • (yV V' - yV P₀) =
          (n * n₀) • yV V₀ - (-((n * n₀) • (yV V' - yV P₀ - yV V₀))) := by
        rw [smul_sub, smul_sub, smul_sub]; abel
      rw [e2]
      refine (hT₀.o5d _ _).trans ?_
      rw [hT₀.o5c _ (T₀.Λ.neg_mem hw), sup_bot_eq]
      exact FixedIntegerMultiples.fieldOfDefinition_le_of_fixedOver hp hU hT₀ hL (FixedIntegerMultiples.fx_zsmul_of_fx hFx _)
    have hV'P : V' = P₀ := hCo p K k Ω hp hU C hC hg L hL hkL P₀ V' hP₀ (hfix L hL _ hnn V' P₀ hle)
    rw [hV'P, sub_self, zero_sub, smul_neg] at hw
    have hw' := T₀.Λ.neg_mem hw
    rw [neg_neg] at hw'
    rw [← hV₀, hπV, ← map_zsmul, ← mul_smul]
    have h1 : (n * n₀) • ZarhinThetaJacobians.cl T₀ (yV V₀) = 0 := by
      show (n * n₀) • (QuotientAddGroup.mk (yV V₀) : T₀.M ⧸ T₀.Λ) = 0
      rw [← QuotientAddGroup.mk_zsmul]; exact (QuotientAddGroup.eq_zero_iff _).2 hw'
    rw [h1, map_zero]

end PadicSections.G.Mv
