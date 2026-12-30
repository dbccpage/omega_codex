import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.Idempotents
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.Components
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.Minors
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.CharpolyFrobenius
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.Left
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]
theorem heart (C : ArtinAllFields.EF.Const p) (w : ℕ) (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E)
    (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ}
    (st : Fin N → SgK B.𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin C.N) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h) (V : LRep p C.N)
    (hroot : C.B.j C.B.root ∈ B.𝒦) (hcrys : ArtinAllFields.EF.EveryFieldAutomorphy.IsCrys B.𝒦 (ArtinAllFields.EF.EveryFieldAutomorphy.hodge C w) V) (k : ℕ)
    (δ : Dat (liftLam (lamOfK C.N st)) (inc (le_refl E)))
    (hD : IsDatOf ((X.mat st h).map (toR (inc (le_refl E)))) δ) (ρV : Γ p → GL (Fin C.N) (OE E))
    (hρV : ∀ g ∈ B.𝒦.fixingSubgroup,
      toL ρV g = (Units.map (Matrix.scalar (Fin C.N)).toMonoidHom (epsPow k g)⁻¹) * V g)
    (hinv : ∀ g ∈ B.𝒦.fixingSubgroup, (ρV g).val.map ((rB p _).comp (aR p _)) * δ.P.map (mσ _ g).B = δ.P)
    (f : ℕ) (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides B.𝒦.fixingSubgroup f) (ψ : SpecialFibreComponents E) :
    ∃ At : Matrix (Fin C.N) (Fin C.N) (OE E),
      (ThetaMeasures.Left.cyc ((X.mat st h).map (phiPi E)) (tensorAinfFrobenius E) f).charpoly =
        (At.map (algebraMap (OE E) (IntegersTensorAinf E))).charpoly ∧
      ∀ i, 0 < i → i < C.N → ∃ (c : Qp p) (Bt : Matrix {s : Finset (Fin C.N) // s.card = i}
          {s : Finset (Fin C.N) // s.card = i} (OE E)),
        ‖c‖ ^ 2 = (p : ℝ) ^ ((f : ℤ) * ((w : ℤ) + 2 * ∑ l ∈ Finset.univ.filter (fun l : Fin C.N => l.val < i),
          (C.h l - (k : ℤ)))) ∧
        (minorsM i At).map ((↑) : OE E → Qp p) = c • Bt.map ((↑) : OE E → Qp p) ∧
        ∀ Bm : SpecialFibreComponents E → Matrix {s : Finset (Fin C.N) // s.card = i} {s : Finset (Fin C.N) // s.card = i} (Fl p),
          (∀ ψ', minorsM i (((X.sf C.N st).mat (X.red st h) ψ').map X.S.subtype) =
            (∏ τ, (PadicHodge.red ψ' (X.ξ τ)) ^ sLeast i (lamOfK C.N st τ)) • Bm ψ') →
          Bt.map ψ = ((cycProd Bm ψ) ^ (f / Function.minimalPeriod frobeniusInvComponent ψ)).map (pi0 p) := by
  obtain ⟨e, he, he1, he0⟩ := idem B ϖ hE ψ
  obtain ⟨At, hAt, hc⟩ := comp C w B ϖ hE X hX st h hP V hroot hcrys k δ hD ρV hρV hinv f hf ψ e he he1 he0
  exact ⟨At, charpoly_phi (X.mat st h) At f hc, minors C w B ϖ hE X hX st h hP V hroot hcrys k δ hD ρV hρV hinv f hf ψ e he he1 he0 At hAt⟩
end ThetaMeasures.Left
