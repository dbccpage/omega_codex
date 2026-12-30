import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Statement
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.Multivectors
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Transfer.BundlePurity
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slice.MeasureOfLayers
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slice.PurityTransfer
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Purity₂
open Mod.TowerClassicalPoints
variable {p : ℕ} [Fact p.Prime] {D : Setting p} [Fam.IsIso D.B] {X : R.Slice D.toR} {𝒯 : Fam.Tower D X.Λ} (𝔰 : Fam.Source D.B)

theorem pure (h : SliceTheory.Inst.Hyp 𝒯 (𝔰.values _)) (am : (SliceTheory.Meas.of 𝒯 (𝔰.values _)).Ample) : (SliceTheory.Meas.of 𝒯 (𝔰.values _)).Pure ∧ LagrangianBundles.Pure 𝒯 (𝔰.values _) :=
  have mv := Mod.hasMultivector_values_ultra 𝔰
  let _ : NormedAlgebra ℚ_[p] (Ultra ℂ_[p]) := .restrictScalars ℚ_[p] (PadicAlgCl p) _
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) (Ultra ℂ_[p]) := .of_algebraMap_eq' rfl
  ⟨Tr.pure (SliceTheory.Meas.of_laws h) am h.laws mv h.prim h.mu, Tr.lagrangianBundle_pure (SliceTheory.Meas.of_laws h) am h.laws mv h.prim h.mu⟩

end ArtinSoluble.L.Purity₂
