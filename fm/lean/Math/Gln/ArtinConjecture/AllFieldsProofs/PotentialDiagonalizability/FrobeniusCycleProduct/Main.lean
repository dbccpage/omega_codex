import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.ValueAtZero
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.FrobeniusCommutes
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.Coefficients
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.CharpolyBound
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.Left
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]


theorem left (C : ArtinAllFields.EF.Const p) (w : ℕ) (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E)
    (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ}
    (st : Fin N → SgK B.𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin C.N) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h) (V : LRep p C.N)
    (hroot : C.B.j C.B.root ∈ B.𝒦) (hcrys : ArtinAllFields.EF.EveryFieldAutomorphy.IsCrys B.𝒦 (ArtinAllFields.EF.EveryFieldAutomorphy.hodge C w) V) (k : ℕ)
    (δ : Dat (liftLam (lamOfK C.N st)) (inc (le_refl E)))
    (hD : IsDatOf ((X.mat st h).map (toR (inc (le_refl E)))) δ) (ρV : Γ p → GL (Fin C.N) (OE E))
    (hρV : ∀ g ∈ B.𝒦.fixingSubgroup,
      toL ρV g = (Units.map (Matrix.scalar (Fin C.N)).toMonoidHom (epsPow k g)⁻¹) * V g)
    (hinv : ∀ g ∈ B.𝒦.fixingSubgroup, (ρV g).val.map ((rB p _).comp (aR p _)) * δ.P.map (mσ _ g).B = δ.P)
    (f : ℕ) (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides B.𝒦.fixingSubgroup f) (ψ : SpecialFibreComponents E) (G : BmaxPlusWithCoefficients p (OE E) →+* EichlerShimuraIwahori.BQ p)
    (hGa : ∀ a, G (rB p _ (aR p _ a)) = algebraMap (Qp p) _ a)
    (hGφ : ∀ z, G ((mφ p _).B z) = coeffTensorMap (Qp p) (φB (p := p)) (G z)) :
    ∃ At : Matrix (Fin C.N) (Fin C.N) (OE E),
      (ThetaMeasures.Left.cyc (δ.A0.val.map G) (coeffTensorMap (Qp p) φB).toRingHom f).charpoly =
        ((At.map ((↑) : OE E → Qp p)).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))).charpoly ∧
      ∀ i, 0 < i → i < C.N → ∃ (c : Qp p) (Bt : Matrix {s : Finset (Fin C.N) // s.card = i}
          {s : Finset (Fin C.N) // s.card = i} (OE E)),
        ‖c‖ ^ 2 = (p : ℝ) ^ ((f : ℤ) * ((w : ℤ) + 2 * ∑ l ∈ Finset.univ.filter (fun l : Fin C.N => l.val < i),
          (C.h l - (k : ℤ)))) ∧
        (minorsM i At).map ((↑) : OE E → Qp p) = c • Bt.map ((↑) : OE E → Qp p) ∧
        ∀ Bm : SpecialFibreComponents E → Matrix {s : Finset (Fin C.N) // s.card = i} {s : Finset (Fin C.N) // s.card = i} (Fl p),
          (∀ ψ', minorsM i (((X.sf C.N st).mat (X.red st h) ψ').map X.S.subtype) =
            (∏ τ, (PadicHodge.red ψ' (X.ξ τ)) ^ sLeast i (lamOfK C.N st τ)) • Bm ψ') →
          Bt.map ψ = ((cycProd Bm ψ) ^ (f / Function.minimalPeriod frobeniusInvComponent ψ)).map (pi0 p) := by
  obtain ⟨At, hc, hi⟩ := heart C w B ϖ hE X hX st h hP V hroot hcrys k δ hD ρV hρV hinv f hf ψ
  refine ⟨At, ?_, hi⟩
  set Γ : IntegersTensorAinf E →+* EichlerShimuraIwahori.BQ p := (G.comp (rB p (OE E))).comp (toR (inc (le_refl E))) with hΓ
  have hA0 : δ.A0.val.map G = ((X.mat st h).map (phiPi E)).map Γ := by
    rw [a0_eq _ δ hD, Matrix.map_map]; rfl
  have hcyc : ∀ (M : Matrix (Fin C.N) (Fin C.N) (IntegersTensorAinf E)) (m : ℕ),
      ThetaMeasures.Left.cyc (M.map Γ) (coeffTensorMap (Qp p) φB).toRingHom m = (ThetaMeasures.Left.cyc M (tensorAinfFrobenius E) m).map Γ := by
    intro M m
    induction m with
    | zero => simp [ThetaMeasures.Left.cyc, Matrix.map_one]
    | succ m ih =>
      simp only [ThetaMeasures.Left.cyc]
      rw [ih, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
      congr 2
      funext y
      exact (phi_comm G hGφ y).symm
  have hcoe : (At.map ((↑) : OE E → Qp p)).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) =
      (At.map (algebraMap (OE E) (IntegersTensorAinf E))).map Γ := by
    rw [Matrix.map_map, Matrix.map_map]
    congr 1
    funext a
    exact (coeff G hGa a).symm
  rw [hA0, hcyc, hcoe, Matrix.charpoly_map, Matrix.charpoly_map, hc]
end ThetaMeasures.Left
