import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalPath.HodgeNumbers
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalPath.Norm
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability ThetaMeasures.Left
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem hodge_scale (C : ArtinAllFields.EF.Const p) (w : ℕ) (B : ArtinAllFieldsProofs.PotentialDiagonalisability.Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E)
    (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ}
    (st : Fin N → SgK B.𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin C.N) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h) (V : LRep p C.N)
    (hroot : C.B.j C.B.root ∈ B.𝒦) (hcrys : ArtinAllFields.EF.EveryFieldAutomorphy.IsCrys B.𝒦 (ArtinAllFields.EF.EveryFieldAutomorphy.hodge C w) V) (k : ℕ)
    (δ : PadicHodge.Dat (liftLam (lamOfK C.N st)) (inc (le_refl E)))
    (hD : IsDatOf ((X.mat st h).map (toR (inc (le_refl E)))) δ) (ρV : Γ p → GL (Fin C.N) (OE E))
    (hρV : ∀ g ∈ B.𝒦.fixingSubgroup, toL ρV g = (Units.map (Matrix.scalar (Fin C.N)).toMonoidHom (epsPow k g)⁻¹) * V g)
    (hinv : ∀ g ∈ B.𝒦.fixingSubgroup, (ρV g).val.map ((rB p _).comp (aR p _)) * δ.P.map (mσ _ g).B = δ.P)
    (f : ℕ) (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides B.𝒦.fixingSubgroup f) (ψ : SpecialFibreComponents E) (e : IntegersTensorAinf E) (he : IsIdempotentElem e) (he1 : PadicHodge.red ψ e = 1)
    (he0 : ∀ ψ', ψ' ≠ ψ → PadicHodge.red ψ' e = 0) (i : ℕ) (i0 : 0 < i) (iN : i < C.N) (c0 : OE E)
    (hc : e * (∏ m ∈ Finset.range f, (tensorAinfFrobenius E)^[m] (tensorAinfValueAtZero E (∏ j, X.ξ (st j).1 ^
      (Finset.univ.filter fun l : Fin C.N => l.val < (st j).2 ∧ C.N - i ≤ l.val).card))) = e * algebraMap (OE E) (IntegersTensorAinf E) c0) :
    ‖(c0 : Qp p)‖ ^ 2 = (p : ℝ) ^ ((f : ℤ) * ((w : ℤ) + 2 * ∑ l ∈ Finset.univ.filter (fun l : Fin C.N => l.val < i), (C.h l - (k : ℤ)))) := by
  have h1 := cycle_norm B ϖ hE X hX f hf ψ e he he1 he0 (fun j => (st j).1) _ c0 hc
  have h2 := steps_sum C w B ϖ hE X hX st h hP V hroot hcrys k δ hD ρV hρV hinv i i0 iN
  have : Nonempty (SgK B.𝒦 E) := ⟨AlgHom.codRestrict B.𝒦.val E.toSubalgebra (hE.split _)⟩
  refine (pow_left_inj₀ (by positivity) (by positivity) (Fintype.card_ne_zero (α := SgK B.𝒦 E))).1 ?_
  rw [pow_right_comm, h1]
  simp only [← zpow_natCast, ← zpow_neg, ← zpow_mul, Nat.cast_mul]
  congr 1
  linear_combination (-f : ℤ) * h2

end ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath
