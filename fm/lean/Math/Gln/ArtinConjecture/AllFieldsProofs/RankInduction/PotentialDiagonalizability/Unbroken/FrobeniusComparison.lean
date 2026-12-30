import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.CyclotomicPower
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.CrystallineComparison.FrobeniusConjugacy
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.Main
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem frobenius_matrix_comparison_at_point (C : ArtinAllFields.EF.Const p) (w : ℕ) (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E)
    (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ}
    (st : Fin N → SgK B.𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin C.N) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h) (V : LRep p C.N)
    (hroot : C.B.j C.B.root ∈ B.𝒦) (hcrys : ArtinAllFields.EF.EveryFieldAutomorphy.IsCrys B.𝒦 (ArtinAllFields.EF.EveryFieldAutomorphy.hodge C w) V) (k : ℕ)
    (δ : Dat (liftLam (lamOfK C.N st)) (inc (le_refl E)))
    (hD : IsDatOf ((X.mat st h).map (toR (inc (le_refl E)))) δ) (ρV : Γ p → GL (Fin C.N) (OE E))
    (hρV : ∀ g ∈ B.𝒦.fixingSubgroup,
      toL ρV g = (Units.map (Matrix.scalar (Fin C.N)).toMonoidHom (epsPow k g)⁻¹) * V g)
    (hinv : ∀ g ∈ B.𝒦.fixingSubgroup, (ρV g).val.map ((rB p _).comp (aR p _)) * δ.P.map (mσ _ g).B = δ.P)
    (f : ℕ) (A : Matrix (Fin C.N) (Fin C.N) (Qp p)) (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides B.𝒦.fixingSubgroup f)
    (hA : EichlerShimuraIwahori.HasFrobeniusMatrix B.𝒦.fixingSubgroup (fun g => (Units.map (Matrix.scalar (Fin C.N)).toMonoidHom (epsPow k g)⁻¹) * V g) f A)
    (ψ : SpecialFibreComponents E) :
    ∃ At : Matrix (Fin C.N) (Fin C.N) (OE E), A.charpoly = (At.map ((↑) : OE E → Qp p)).charpoly ∧
      ∀ i, 0 < i → i < C.N → ∃ (c : Qp p) (Bt : Matrix {s : Finset (Fin C.N) // s.card = i}
          {s : Finset (Fin C.N) // s.card = i} (OE E)),
        ‖c‖ ^ 2 = (p : ℝ) ^ ((f : ℤ) * ((w : ℤ) + 2 * ∑ l ∈ Finset.univ.filter (fun l : Fin C.N => l.val < i),
          (C.h l - (k : ℤ)))) ∧
        (minorsM i At).map ((↑) : OE E → Qp p) = c • Bt.map ((↑) : OE E → Qp p) ∧
        ∀ Bm : SpecialFibreComponents E → Matrix {s : Finset (Fin C.N) // s.card = i} {s : Finset (Fin C.N) // s.card = i} (Fl p),
          (∀ ψ', minorsM i (((X.sf C.N st).mat (X.red st h) ψ').map X.S.subtype) =
            (∏ τ, (PadicHodge.red ψ' (X.ξ τ)) ^ sLeast i (lamOfK C.N st τ)) • Bm ψ') →
          Bt.map ψ = ((cycProd Bm ψ) ^ (f / Function.minimalPeriod frobeniusInvComponent ψ)).map (pi0 p) := by
  classical
  obtain ⟨G, hGa, hGt, hGσ, hGφ⟩ := ArtinAllFieldsProofs.InvariantBasisComparison.exPsiφ E
  obtain ⟨W, hWσ, hWφ⟩ := hA
  have hPu : IsUnit (δ.P.map G) := ArtinAllFieldsProofs.InvariantBasisComparison.cmpUnit G hGt δ.P δ.Q δ.c δ.PQ
  have hPσ : ∀ g ∈ B.𝒦.fixingSubgroup, act σB (fun g => (Units.map (Matrix.scalar (Fin C.N)).toMonoidHom
      (epsPow k g)⁻¹) * V g) g (δ.P.map G) = δ.P.map G := by
    intro g hg
    have e := ArtinAllFieldsProofs.InvariantBasisComparison.cmpInv G hGa hGσ ρV δ.P g (hinv g hg)
    unfold act at e ⊢
    rw [hρV g hg] at e
    exact e
  have hPφ := ArtinAllFieldsProofs.InvariantBasisComparison.cmpPhi G hGφ δ.P δ.A0.val δ.phi f
  have hfix : ∀ y : EichlerShimuraIwahori.BQ p, (∀ g ∈ B.𝒦.fixingSubgroup, algClosureTensorMap (σB g) y = y) →
      (⇑(coeffTensorMap (Qp p) φB))^[f] y = y := fun y hy =>
    EichlerShimuraIwahori.CrystallineFrobeniusInjective.frobenius_iterate_of_galois_fixed_bcris (K := B.𝒦) hf (x := y) fun g hg => hy g hg
  have hcp : (A.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))).charpoly =
      (ArtinAllFieldsProofs.InvariantBasisComparison.cyc (δ.A0.val.map G) (coeffTensorMap (Qp p) φB).toRingHom f).charpoly :=
    ArtinAllFieldsProofs.InvariantBasisComparison.cmpConj _ _ f A W hWσ hWφ (δ.P.map G) _ hPu hPσ hPφ hfix
  obtain ⟨At, hAt1, hAt2⟩ : ∃ At : Matrix (Fin C.N) (Fin C.N) (OE E),
      (ArtinAllFieldsProofs.InvariantBasisComparison.cyc (δ.A0.val.map G) (coeffTensorMap (Qp p) φB).toRingHom f).charpoly =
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
    have hcyc : ∀ {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (φ : R →+* R) (m : ℕ),
        ThetaMeasures.Left.cyc M φ m = ArtinAllFieldsProofs.InvariantBasisComparison.cyc M φ m := by
      intro R _ n M φ m
      induction m with
      | zero => rfl
      | succ m ih => simp only [ThetaMeasures.Left.cyc, ArtinAllFieldsProofs.InvariantBasisComparison.cyc, ih]
    obtain ⟨At, h1, h2⟩ := ThetaMeasures.Left.left C w B ϖ hE X hX st h hP V hroot hcrys k δ hD ρV hρV hinv f hf ψ G hGa hGφ
    exact ⟨At, by rw [← hcyc]; exact h1, h2⟩
  refine ⟨At, ?_, hAt2⟩
  apply Polynomial.map_injective _ ArtinAllFieldsProofs.InvariantBasisComparison.algebraMap_tensor_bcris_injective
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, hcp, hAt1]
end ArtinAllFieldsProofs.PotentialDiagonalisability
