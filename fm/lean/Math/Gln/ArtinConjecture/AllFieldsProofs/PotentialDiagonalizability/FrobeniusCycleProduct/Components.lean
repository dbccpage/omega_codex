import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.ValueAtZeroDefs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.CycleProductIntegrality.Main
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.Left
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem comp (C : ArtinAllFields.EF.Const p) (w : ℕ) (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E)
    (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ}
    (st : Fin N → SgK B.𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin C.N) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h) (V : LRep p C.N)
    (hroot : C.B.j C.B.root ∈ B.𝒦) (hcrys : ArtinAllFields.EF.EveryFieldAutomorphy.IsCrys B.𝒦 (ArtinAllFields.EF.EveryFieldAutomorphy.hodge C w) V) (k : ℕ)
    (δ : Dat (liftLam (lamOfK C.N st)) (inc (le_refl E)))
    (hD : IsDatOf ((X.mat st h).map (toR (inc (le_refl E)))) δ) (ρV : Γ p → GL (Fin C.N) (OE E))
    (hρV : ∀ g ∈ B.𝒦.fixingSubgroup,
      toL ρV g = (Units.map (Matrix.scalar (Fin C.N)).toMonoidHom (epsPow k g)⁻¹) * V g)
    (hinv : ∀ g ∈ B.𝒦.fixingSubgroup, (ρV g).val.map ((rB p _).comp (aR p _)) * δ.P.map (mσ _ g).B = δ.P)
    (f : ℕ) (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides B.𝒦.fixingSubgroup f) (ψ : SpecialFibreComponents E) (e : IntegersTensorAinf E) (he : IsIdempotentElem e) (he1 : PadicHodge.red ψ e = 1) (he0 : ∀ ψ', ψ' ≠ ψ → PadicHodge.red ψ' e = 0) :
    ∃ At : Matrix (Fin C.N) (Fin C.N) (OE E),
      e • ThetaMeasures.Left.cyc ((X.mat st h).map (tensorAinfValueAtZero E)) (tensorAinfFrobenius E) f = e • At.map (algebraMap (OE E) (IntegersTensorAinf E)) ∧
      (ThetaMeasures.Left.cyc ((X.mat st h).map (tensorAinfValueAtZero E)) (tensorAinfFrobenius E) f).charpoly = (At.map (algebraMap (OE E) (IntegersTensorAinf E))).charpoly :=
  ArtinAllFieldsProofs.CycleProductIntegrality.comp_main B ϖ hE X st h (fun j a b => (hP.1 j a b).1) f hf ψ e he he1 he0
end ThetaMeasures.Left
