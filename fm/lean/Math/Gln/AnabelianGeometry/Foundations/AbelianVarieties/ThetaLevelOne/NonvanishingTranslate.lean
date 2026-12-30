import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.RationalSection
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaLevelOne.ZeroSection

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaSectionDivisor

open Clauses₂

def dd {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (T : ThetaVarietyData K Ω)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (A : T.M) (f : T.M → Ω)
    (D : C.Dv) : Ω :=
  if h : D - C.κ - (i A : C.Dv) ∈ B.DegreeZeroDivisors Ω C.F then
    f (i.symm ⟨_, h⟩) / ((Additive.toMul (η (⟨_, h⟩ + i A)) : Ωˣ) : Ω) else 0

theorem dd_translate_eq_div {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (T : ThetaVarietyData K Ω)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (A : T.M) (f : T.M → Ω)
    (X : T.M) : dd C T i η A f (C.κ + (i X : C.Dv) + (i A : C.Dv)) =
      f X / ((Additive.toMul (η (i X + i A)) : Ωˣ) : Ω) := by
  have hm : C.κ + (i X : C.Dv) + (i A : C.Dv) - C.κ - (i A : C.Dv) ∈ B.DegreeZeroDivisors Ω C.F := by
    have : C.κ + (i X : C.Dv) + (i A : C.Dv) - C.κ - (i A : C.Dv) = (i X : C.Dv) := by abel
    rw [this]; exact (i X).2
  unfold dd
  rw [dif_pos hm]
  have hs : (⟨_, hm⟩ : ↥(B.DegreeZeroDivisors Ω C.F)) = i X := Subtype.ext (by simp only; abel)
  rw [hs, AddEquiv.symm_apply_apply]

theorem ex_good (hJh : PlaceDivisorSeventhStatement) (hAv : PlaceDivisorSixthStatement) (hAc : PlaceDivisorThirdStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModelWithThetaCharacteristic) (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω)
    (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F))
    (L : IntermediateField K Ω) (e : C.CurvePlace₂ → T.M) (hJ : C.IsJacobianData (k0 K k Ω) T Φ d η i) (hL : IsAlgClosedFiniteTrdeg L)
    (he : ∀ V : C.CurvePlace₂, (i (e V) : C.Dv) = C.pnt C.inf - C.pnt V) (Y : T.M) (V : C.CurvePlace₂) :
    ∃ Bm : T.M, T.IsFixedOverSubfield L Bm ∧ T.ϑ (Y + e V + Bm) ≠ 0 := by
  obtain ⟨Bs, hBs, -, hn⟩ := ThirdClause.thetaRestrictionThirdClause_of hJh hAv hAc p K k Ω hp hU C hC T Φ d η i L 2 0 0 e hJ hL
    le_rfl (fun σ _ => smul_zero σ) (ExactOrderQuotient.zero_sec T L 2 0) he Y V
  refine ⟨Bs 0, hBs 0, ?_⟩
  unfold ThetaVarietyData.ThetaTranslateProduct at hn
  rw [Fin.prod_univ_two] at hn
  exact left_ne_zero_of_mul hn

end ThetaSectionDivisor

end PadicSections.G.ThetaVarieties
