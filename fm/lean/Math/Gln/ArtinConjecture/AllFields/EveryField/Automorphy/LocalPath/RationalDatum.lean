import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalPath.CongruentMatrices
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalPath.BreuilKisinFargues
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalPath.FixedMatrix
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem datFam (B : ArtinAllFieldsProofs.PotentialDiagonalisability.Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E)
    (hX : X.u = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (Hf : (X.sf n st).Tp (Polynomial X.S)) (hs : (X.sf n st).SolX Hf)
    (t : Fin (N + 1) → Matrix (Fin n) (Fin n) (Polynomial (IntegersTensorAinf E)))
    (ht : ∀ i a b k, (t i a b).coeff k ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u)
    (hr : ∀ i ψ, (t i).map (Polynomial.mapRingHom (PadicHodge.red ψ).toRingHom) =
      (Hf ψ i).val.map (Polynomial.mapRingHom X.S.subtype))
    {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S : PadicHodge.Dom E A) (Hs Hs' : GL (Fin n) (BdRPlusWithCoefficients p A))
    (eS : ((tup t fun i => Dm n (Polynomial.C (X.ξ (st i).1)) (st i).2).map (Mv.evX S.o S.s)).map (coeffAinfToBdRPlus p A) =
      Hs.val * Del (liftLam (lamOfK n st)) S.o * Hs'.val)
    (hS : ∀ g ∈ B.M.fixingSubgroup, Hs'.val.map (gD A g) = Hs'.val) :
    ∃ δ : PadicHodge.Dat (liftLam (lamOfK n st)) S.o,
      IsDatOf ((tup t fun i => Dm n (Polynomial.C (X.ξ (st i).1)) (st i).2).map (Mv.evX S.o S.s)) δ ∧
      Rational B.𝒦 B.M ϖ δ B.M.fixingSubgroup := by
  have leM : B.M.fixingSubgroup ≤ B.𝒦.fixingSubgroup := IntermediateField.fixingSubgroup_le B.hM.le
  have hu : ∀ g ∈ B.M.fixingSubgroup, σF g X.u = X.u := fun g hg => by rw [hX]; exact B.hM.fix g hg
  obtain ⟨Z, Y, ℬ, k, e1, e2, e3, hZ⟩ := BreuilKisinFargues.bkf_complete_coefficients_fixed_mod_uniformizer X S.o S.s S.coef ϖ hE.unif st Hf hs t hr
  obtain ⟨δ, Xd, hXd, huq, hD, hP, hA0, hγ⟩ :=
    ArtinAllFieldsProofs.PointDatumIntegralLift.mkDatZ S.coef _ (FixedMatrix.niceR_eval_familyMatrix_entry X st t ht S.o S.s) Z Y ℬ k e1 e2 e3 Hs Hs' eS
  have fixA0 : ∀ g ∈ B.𝒦.fixingSubgroup, δ.A0.val.map (mσ A g).B = δ.A0.val := fun g hg => by
    rw [hA0]; exact FixedMatrix.galois_fixes_frobenius_pi_familyMatrix X st t ht S.o S.s hg
  have fixX : ∀ g ∈ B.M.fixingSubgroup, Xd.val.map (mσ A g).B = Xd.val := fun g hg =>
    ArtinAllFieldsProofs.PointDatumIntegralLift.dwork_fix _ Xd hXd huq g (FixedMatrix.famMat_fix X st t ht S.o S.s (leM hg) (hu g hg))
  have fixγ : ∀ g ∈ B.M.fixingSubgroup, δ.γ.val.map (gD A g) = δ.γ.val := fun g hg => by
    rw [hγ]; exact ArtinAllFieldsProofs.PointDatumIntegralLift.γ_fix S.coef Xd Hs' g (fixX g hg) (hS g hg)
  refine ⟨δ, hD, le_refl _, leM, fixA0, fixγ, fun g hg => ?_⟩
  obtain ⟨c, c', m, -, hc⟩ := l6Twist B (lamOfK n st) S.coef δ g (leM hg) (fixA0 g (leM hg)) (fixγ g hg)
  obtain ⟨u1, j, u2⟩ := unif_dvd hE.unif
  exact resFam S.coef (by simpa using map_dvd S.o u1) ⟨j, by simpa using map_dvd S.o u2⟩ Z Y Xd k e2 g (fixX g hg)
    (hZ g (leM hg) (hu g hg)) δ.P hP c m hc

end ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath
