import Gln.AlgebraicGeometry.Flattening.Purity
import Gln.AlgebraicGeometry.Flattening.BaseChange
import Gln.AlgebraicGeometry.Flattening.Localisation
import Gln.AlgebraicGeometry.Flattening.Criterion
import Gln.AlgebraicGeometry.Flattening.Syzygies
import Gln.AlgebraicGeometry.Flattening.Generators
import Gln.AlgebraicGeometry.Flattening.Descent
import Gln.AlgebraicGeometry.Flattening.ValuationRings
import Gln.AlgebraicGeometry.Flattening.FiniteGeneration
import Gln.AlgebraicGeometry.Flattening.Finiteness
import Gln.AlgebraicGeometry.Flattening.Zorn.FiniteLevel
import Gln.AlgebraicGeometry.Flattening.SaturationLocalisation
import Gln.AlgebraicGeometry.Flattening.ModulePresentation.BaseChange
import Gln.AlgebraicGeometry.Flattening.PresentationKernel
import Gln.AlgebraicGeometry.Flattening.Comap
import Gln.AlgebraicGeometry.Flattening.CartierDivisor
import Gln.AlgebraicGeometry.Flattening.Chart
import Gln.AlgebraicGeometry.Flattening.OpenBlowupPieces
import Gln.AlgebraicGeometry.Flattening.BlowupGluing
import Gln.AlgebraicGeometry.Flattening.Proper
import Gln.AlgebraicGeometry.Flattening.Extension.Part01
import Gln.AlgebraicGeometry.Flattening.Centre
import Gln.AlgebraicGeometry.Flattening.Flattening
import Gln.AlgebraicGeometry.Flattening.Monomorphism
import Gln.AlgebraicGeometry.Flattening.Blowup
import Gln.AlgebraicGeometry.Flattening.OpenAndDominate

universe u

namespace FlatteningTheory

theorem rows : (RowComap.{u} ∧ CartierLocalCriterion.{u} ∧ RowExt.{u} ∧ RowCentre.{u} ∧ RowCover.{u} ∧
    RowChart.{u} ∧ RowPieceOpen.{u} ∧ RowFlatten.{u} ∧ RowMono.{u} ∧ RowDesc.{u} ∧ RowAlg.{u}) ∧
    Top.{u} := by
  have : RowPure.{u} := by apply rowPure <;> assumption
  have : RowBC.{u} := by apply rowBC <;> assumption
  have : RowLoc.{u} := by apply rowLoc <;> assumption
  have : RowCrit.{u} := by apply rowCrit <;> assumption
  have : SyzygiesBaseChange.{u} := by apply rowSyz <;> assumption
  have : RowGen.{u} := by apply rowGen <;> assumption
  have : RowDesc.{u} := by apply rowDesc <;> assumption
  have : RowVal.{u} := by apply rowVal <;> assumption
  have : RowO.{u} := by apply rowO <;> assumption
  have : RowFin.{u} := by apply rowFin <;> assumption
  have : RowZorn.{u} := by apply rowZorn <;> assumption
  have : RowCore.{u} := by apply rowCore <;> assumption
  have : HeadModule.{u} := by apply headModule <;> assumption
  have : RowAlg.{u} := by apply rowAlg <;> assumption
  have : RowComap.{u} := by apply rowComap <;> assumption
  have : CartierLocalCriterion.{u} := by apply rowCart <;> assumption
  have : RowCover.{u} := by apply rowCover <;> assumption
  have : RowChart.{u} := by apply rowChart <;> assumption
  have : RowPieceOpen.{u} := by apply rowPieceOpen <;> assumption
  have : RowPieceGlue.{u} := by apply rowPieceGlue <;> assumption
  have : RowProper.{u} := by apply rowProper <;> assumption
  have : RowExt.{u} := by apply rowExt <;> assumption
  have : RowCentre.{u} := by apply rowCentre <;> assumption
  have : RowFlatten.{u} := by apply rowFlatten <;> assumption
  have : RowMono.{u} := by apply rowMono <;> assumption
  have : HeadBlowup.{u} := by apply headBlowup <;> assumption
  have : HeadFlatten.{u} := by apply headFlatten <;> assumption
  have : HeadOpen.{u} := by apply headOpen <;> assumption
  have : AdmissibleBlowupDomination.{u} := by apply headDominate <;> assumption
  exact ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩

theorem top : Top.{u} := rows.2

end FlatteningTheory
