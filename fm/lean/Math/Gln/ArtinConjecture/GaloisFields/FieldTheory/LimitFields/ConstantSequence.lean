import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.SliceTheoremFamilies
import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.BaseChangeFamilies
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor F0 Axis FiniteOrderDiamondBase Slice Seed IsLimField CanP Lies PadicComplexUltrapower)
open DworkFamily.St (Fld Gal AbsGaloisRat)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConstantFieldSequence
variable {J : ArtinGalois.Fam.Base} {D : Datum J}

theorem not_tildeField_le (A : F0 D) : ¬ A.TildeCompositumField ≤ D.K := by
  intro h
  obtain ⟨g, hg, -, hw⟩ := A.onto 0 (-1) (Or.inr rfl)
  have hgMt : g ∈ Gal A.Mt := IntermediateField.fixingSubgroup_antitone (le_sup_right.trans h) hg
  have h1 := ((A.hMt g).1 hgMt).2.2
  omega

theorem isLim_const (p : ℕ) (K : Fld) [FiniteDimensional ℚ K] : IsLimField p fun _ => K := by
  refine ⟨K, 0, inferInstance, Eventually.of_forall fun _ => ⟨K, 0, le_rfl, le_rfl, ?_, ?_, le_rfl, ∅, by simp, by simp, ?_⟩⟩
  · intro g hg x hx
    have e : g x = x := hg ⟨x, hx⟩
    rw [e]; exact hx
  · rw [Subgroup.relIndex_self, pow_zero]
  · exact fun _ _ _ => inf_le_right

theorem isFieldSeq_const (p : ℕ) (K : Fld) [FiniteDimensional ℚ K] :
    IsFieldSeq (LimitField.ofField p K).toSubgroup fun _ => Gal K := by
  intro s
  show toAbsoluteGalois p (ArtinSoluble.ofSeq p s) ∈ K.fixingSubgroup ↔ ∀ᶠ m in ArtinSoluble.NatHyperfilter, s m ∈ K.fixingSubgroup
  rw [toAbsGaloisRat_ofSeq]
  have hN := K.fixingSubgroup_isOpen
  exact ⟨fun h => tendsto_ultralimit s (hN.mem_nhds h),
    (K.fixingSubgroup.isClosed_of_isOpen hN).mem_of_tendsto (tendsto_ultralimit s)⟩

end ArtinGaloisProofs.ConstantFieldSequence

namespace ArtinGalois.ZW

theorem reachK_holds [CanP] : ArtinGalois.ZW.ReachK := by
  unfold ArtinGalois.ZW.ReachK AllSl
  intro J D c A 𝔊 φ0 𝓕 a b Sl Bz _ _ _
  have : FiniteDimensional ℚ D.K := inferInstance
  exact ⟨⟨LimitField.ofField J.p D.K, 0, fun _ _ => D.K, fun _ => 0, fun _ => D.nK,
    ArtinGaloisProofs.ConstantFieldSequence.isLim_const J.p D.K, ArtinGaloisProofs.ConstantFieldSequence.isFieldSeq_const J.p D.K,
    Eventually.of_forall fun _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i), ArtinGaloisProofs.ConstantFieldSequence.not_tildeField_le A⟩⟩, rfl, rfl⟩

end ArtinGalois.ZW

namespace ArtinGalois.ZX

theorem reachK_holds : ArtinGalois.ZX.ReachK := @fun _ => ArtinGalois.ZW.reachK_holds

end ArtinGalois.ZX
