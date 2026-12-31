import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalPath.RationalDatum
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalPath.SmithForm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem ptDatFam (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E)
    (hX : X.u = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (h h' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h)
    (hP' : X.ExactPositionPoint st h') (Hf : (X.sf n st).Tp (Polynomial X.S)) (hs : (X.sf n st).SolX Hf)
    (t : Fin (N + 1) → Matrix (Fin n) (Fin n) (Polynomial (IntegersTensorAinf E)))
    (ht : ∀ i a b k, (t i a b).coeff k ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u)
    (hr : ∀ i ψ, (t i).map (Polynomial.mapRingHom (PadicHodge.red ψ).toRingHom) =
      (Hf ψ i).val.map (Polynomial.mapRingHom X.S.subtype))
    (t0 : ∀ i, (t i).map (Polynomial.evalRingHom 0) = (h i).val)
    (t1 : ∀ i, (t i).map (Polynomial.evalRingHom 1) = (h' i).val) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℤ_[p] A) (S : PadicHodge.Dom E A) (δ : Dat (liftLam (lamOfK n st)) S.o)
      (H : Subgroup (Γ p)), IsDatOf ((tup t fun i => Dm n (Polynomial.C (X.ξ (st i).1)) (st i).2).map (Mv.evX S.o S.s)) δ ∧
      Rational B.𝒦 B.M ϖ δ H := by
  obtain ⟨A, iA, aA, S, Hs, Hs', eS, hS⟩ := smithFam B ϖ hE X hX st h h' hP hP' t ht t0 t1
  obtain ⟨δ, h1, h2⟩ := datFam B ϖ hE X hX st Hf hs t ht hr S Hs Hs' eS hS
  exact ⟨A, iA, aA, S, δ, _, h1, h2⟩

end ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath
