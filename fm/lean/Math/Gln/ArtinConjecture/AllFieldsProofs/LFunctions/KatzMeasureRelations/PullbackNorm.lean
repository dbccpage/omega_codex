import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.AllPrimesStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.ReciprocityTransport
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField
open scoped Classical
namespace ArtinAllFieldsLemmas.ReciprocityPullbackNorm
open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsProofs.Z.G

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ Qb) [NumberField K] {S : Set QPlace}

theorem fn_out {f : GQ → ℂ_[p]} (hf : IsFn K.fixingSubgroup S f) (k : K.fixingSubgroup) :
    f (((k : K.fixingSubgroup ⧸ galKer K (levelOf K S)).out : K.fixingSubgroup) : GQ) = f k := by
  have h : k⁻¹ * (k : K.fixingSubgroup ⧸ galKer K (levelOf K S)).out ∈ galKer K (levelOf K S) :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
  have := ArtinAllFieldsLemmas.MeasureReciprocityTransport.galKer_le K hf h k
  simpa [mul_inv_cancel_left] using this

end ArtinAllFieldsLemmas.ReciprocityPullbackNorm

theorem ArtinAllFieldsProofs.Z.G.headPullNormAll_holds : ArtinAllFieldsProofs.Z.G.HeadPullNormAll := by
  unfold ArtinAllFieldsProofs.Z.G.HeadPullNormAll ArtinAllFieldsProofs.Z.G.HeadPullNorm
  intro p _ K K₁ _ _ h
  letI : Algebra K K₁ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  intro S _ rec rec₁ _ _ N hN f hf g
  have hx : ((rec₁ g).out : ArtinSoluble.GQ) ∈ K.fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone h (rec₁ g).out.2
  have e := hN g _ (rec₁ g).out.2 hx (QuotientGroup.out_eq' _).symm
  show f ((rec (N g)).out : ArtinSoluble.GQ) = f ((rec₁ g).out : ArtinSoluble.GQ)
  rw [e]
  exact ArtinAllFieldsLemmas.ReciprocityPullbackNorm.fn_out K hf ⟨_, hx⟩
