import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.Defs
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.Main
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open SliceTheory
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] (P : Mod.Point V 𝔏 ι) {Q : Finset D.Probe}

@[reducible] def site (T : SliceModulus D) (s : (G.Can.BundledLayer.K D.toR).Splits Q) : Site P.sys Q where
  S := T.S
  q q := q.1.toMarked
  level := by have := T.lv.level; change IsLevel P.K T.S; rwa [P.K_eq]
  deep q := by change Marked.IsDeep _ P.K.toSubgroup; rw [P.K_eq]; first | exact q.1.deep | exact q.1.isDeep
  notMem q := by simpa [PlaceAboveAuxiliaryPrime.w, lnK] using (lnK Q q).notMem T
  inj i j g m e := Subtype.ext (s.distinct _ i.2 _ j.2 (by have : g ∈ D.K := P.K_eq ▸ m; first | exact ⟨⟨g, this⟩, e⟩ | exact ⟨g, this, e⟩))

end ArtinSoluble.L.Purity₂.Tr
