import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.SpecialTupleFamilies.EndFibres
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.SpecialTupleFamilies.PolynomialLift
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem l7famDom (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (h h' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h) (hP' : X.ExactPositionPoint st h')
    (hF : (X.sf n st).IsFamilyEndpoints (X.red st h) (X.red st h')) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℤ_[p] A) (S : PadicHodge.Dom E A) (δ : Dat (liftLam (lamOfK n st)) S.o)
      (H : Subgroup (Γ p)) (δ₀ : Dat (liftLam (lamOfK n st)) (inc (S.le S.x0)))
      (δ₁ : Dat (liftLam (lamOfK n st)) (inc (S.le S.x1))), Rational B.𝒦 B.M ϖ δ H ∧
      Over (S.pt S.x0) δ δ₀ ∧ Over (S.pt S.x1) δ δ₁ ∧
      IsDatOf ((X.mat st h).map (toR (inc (S.le S.x0)))) δ₀ ∧ IsDatOf ((X.mat st h').map (toR (inc (S.le S.x1)))) δ₁ ∧
      Rational B.𝒦 B.M ϖ δ₀ H ∧ Rational B.𝒦 B.M ϖ δ₁ H := by
  classical
  obtain ⟨Hf, hs, hends⟩ := hF
  obtain ⟨t, ht, hr, t3, t4⟩ := ArtinAllFieldsProofs.RationalDatumEndFibres.lift_fam X X.liftS st h h' hP hP' Hf
    (fun ψ i => (hends ψ i).1) (fun ψ i => (hends ψ i).2)
  obtain ⟨A, iA, aA, S, δ, H, hd, hR⟩ := ptDatFam B ϖ hE X hX st h h' hP hP' Hf hs t ht hr t3 t4
  have e0 : (tup t fun i => Dm n (Polynomial.C (X.ξ (st i).1)) (st i).2).map (Polynomial.evalRingHom 0) =
      X.mat st h := Mv.sumCharTensor_map (T := IntegersTensorAinf E) _ _ _ _ t3 fun _ => Polynomial.eval_C
  have e1 : (tup t fun i => Dm n (Polynomial.C (X.ξ (st i).1)) (st i).2).map (Polynomial.evalRingHom 1) =
      X.mat st h' := Mv.sumCharTensor_map (T := IntegersTensorAinf E) _ _ _ _ t4 fun _ => Polynomial.eval_C
  obtain ⟨δ₀, a0, d0, r0⟩ := ArtinAllFieldsProofs.RationalDatumEndFibres.fib B ϖ S _ δ H hR hd S.x0 0 (by simp [S.s0])
  obtain ⟨δ₁, a1, d1, r1⟩ := ArtinAllFieldsProofs.RationalDatumEndFibres.fib B ϖ S _ δ H hR hd S.x1 1 (by simp [S.s1])
  rw [Nat.cast_zero, e0] at d0
  rw [Nat.cast_one, e1] at d1
  exact ⟨A, iA, aA, S, δ, H, δ₀, δ₁, hR, a0, a1, d0, d1, r0, r1⟩
end ArtinAllFieldsProofs.PotentialDiagonalisability
