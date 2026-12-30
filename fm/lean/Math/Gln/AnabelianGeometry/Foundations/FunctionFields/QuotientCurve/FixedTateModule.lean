import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.Statement
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.PlaceRestriction
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.MatrixRelations
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.FixedSpaceRank
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.TateBasis
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.DivisorClasses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionCount
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.TorsionStructure
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TorsionClasses.PicardTorsion

noncomputable section

namespace PadicSections
namespace H

open PadicSections.B PadicSections.V

theorem tateModuleFixedPartQuotient_of_torsionStructure (hBase : CurveBasicProperties.{0}) (hDP : PrincipalDivisorDegreeZero₄.{0}) (hDiv : Pic0DivisibleCharZeroOrAlgOverFinite)
    (hT : PadicSections.K.PicZeroTorsionStructure) : TateModuleFixedPartQuotient := by
  intro p _ K FY F' _ _ _ _ _ _ _ _ _ hQ hFY hF' σ h g' g hh hσh hK hfix hg' φ M hφ hM
  obtain ⟨-, hU, hD, -, -, hD1, -⟩ := hBase K FY hFY
  obtain ⟨-, hU', hD', -, -, hD1', -⟩ := hBase K F' hF'
  have hsc : IsCharZeroOrAlgOverFinite K := Or.inl inferInstance
  have hint := YFixQuotA.integral σ.σ h hh hσh hfix
  have H : YFixQuotC.Hyp (F' := F') σ h :=
    ⟨hint, hU', hD, hU, hD', hσh, hfix, hDP K FY hFY,
      fun N hN x => hDiv K F' hsc hF' N hN (Nat.cast_ne_zero.2 (by omega)) x, hD1, hD1'⟩
  have hp : p.Prime := Fact.out
  have hpK : ((p ^ 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hp.ne_zero)
  obtain ⟨E⟩ := hT K F' hsc hF' g' hg' (p ^ 1) (Nat.one_le_pow _ _ hp.pos) hpK
  obtain ⟨ψ, hψ⟩ := YFixQuotC6.tate_basis p g'
    (fun x => hDiv K F' hsc hF' p hp.one_lt.le (Nat.cast_ne_zero.2 hp.ne_zero) x) E
  have hΩ : (h : PadicAlgCl p) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p))]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hh.ne')
  have key := YFixQuotC5.finrank_ker L9_toΩ M (YFixQuotC4.tatePullbackMatrix H φ ψ) (YFixQuotC4.tatePushforwardMatrix H φ ψ) h hΩ
    (YFixQuotC4.pushforward_pullback_mulVec H φ hφ ψ hψ) (YFixQuotC4.pullback_pushforward_mulVec H φ hφ ψ hψ M hM) (YFixQuotC4.mulVec_tatePullbackMatrix_mulVec H φ hφ ψ hψ M hM)
  rw [show PadicAlgClMatrix M = M.map L9_toΩ from rfl, key]
  simp [Fintype.card_prod, mul_comm]

theorem tateModuleFixedPartQuotient_of_torsionCard (hDiv : Pic0DivisibleCharZeroOrAlgOverFinite) (hC : PicTorsionCardCharZeroOrAlgOverFinite) : TateModuleFixedPartQuotient :=
  tateModuleFixedPartQuotient_of_torsionStructure CBaseT_base (principalDegreeZeroOfBaseFacts_holds CBaseT_base PadicSections.K.riemannRoch_algClosed) hDiv
    (PadicSections.K.picZeroTorsionStructure_of_count hC torsionStructureOfCard_universe_zero)

end H
end PadicSections
