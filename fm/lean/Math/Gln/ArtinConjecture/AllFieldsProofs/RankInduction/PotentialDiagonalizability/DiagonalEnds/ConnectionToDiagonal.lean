import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.PointData.Lifting
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DiscreteValuationUnits.Lemmas
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem exists_diagonal_point_connected (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h) :
    ∃ (w : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n)) (h' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)), X.ExactPositionPoint st h' ∧
      (X.sf n st).IsDiagonalChain w (X.red st h') ∧ (X.sf n st).Conn (X.red st h) (X.red st h') := by
  obtain ⟨-, hsol, -⟩ := hP
  have := X.isDiscreteValuationRing₈
  obtain ⟨g, hg⟩ := hsol
  have hnu : ¬ IsUnit ((⟨X.u, X.uS⟩ : X.S) : Fl p) := ArtinAllFieldsProofs.DiscreteValuationUnitLemmas.not_isUnit_of_tiltNorm_lt_one X.u1
  have hAct : (X.sf n st).Act (⟨X.u, X.uS⟩ : X.S) (fun ψ i => ψ = X.j (st i).1) := by
    unfold PadicHodge.SpecialFibreDatum.Act
    refine ⟨fun h0 => X.u0 (congrArg Subtype.val h0), X.unifS.not_isUnit, fun ψ i => ⟨?_, ?_⟩⟩
    · intro hψ
      subst hψ
      exact ArtinAllFieldsProofs.DiscreteValuationUnitLemmas.assoc_sub X.unifS hnu (X.act (st i).1)
    · intro hψ
      exact ArtinAllFieldsProofs.DiscreteValuationUnitLemmas.isUnit_sub X.unifS hnu (X.inact (st i).1 ψ hψ)
  let G : (X.sf n st).J → Fin (N + 1) → Matrix (Fin n) (Fin n) (FractionRing X.S) := fun ψ =>
    Fin.induction (motive := fun _ => Matrix (Fin n) (Fin n) (FractionRing X.S))
      ((g ψ : Matrix (Fin n) (Fin n) (FractionRing X.S)) *
        ((X.red st h ψ 0 : GL (Fin n) X.S) : Matrix (Fin n) (Fin n) X.S).map (algebraMap X.S (FractionRing X.S)))
      (fun i M => M * (Dm n ((X.sf n st).d ψ i) ((X.sf n st).a i) *
        ((X.red st h ψ i.succ : GL (Fin n) X.S) : Matrix (Fin n) (Fin n) X.S)).map (algebraMap X.S (FractionRing X.S)))
  obtain ⟨w, z, hdg, hsz, hconn⟩ := PadicHodge.sf1 X.S n N (X.sf n st) ⟨X.u, X.uS⟩ _ hAct (X.red st h) g G hg
    (fun ψ => by simp only [G, Fin.induction_zero])
    (fun ψ i => by simp only [G, Fin.induction_succ])
    (fun _ _ _ _ _ => ArtinAllFieldsProofs.DiscreteValuationUnitLemmas.disc_of_isDiscreteValuationRing X.unifS _)
  obtain ⟨h', hP', hred⟩ := liftPt B ϖ hE X hX st z hsz
  refine ⟨w, h', hP', ?_, ?_⟩
  · rw [hred]
    exact hdg
  · rw [hred]
    exact hconn
end ArtinAllFieldsProofs.PotentialDiagonalisability
