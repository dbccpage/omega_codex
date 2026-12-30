import Gln.ArtinConjecture.GaloisFields.Families.SemilinearTransport.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.OnCohomology
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.GaloisOperators
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NebentypusGaloisInvariance
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGaloisProofs.CoefficientComparisonOperators
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {χ : Arith D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ}
  {U' : Subgroup (FiniteAdelicGL₁₁ D)} {M : Type} [AddCommGroup M] [Module ℂ M] {σ : Representation ℂ (GL (Fin D.N) D.K) M}
  {Mp : Type} [AddCommGroup Mp] [Module (Ql B.p) Mp] {σp : Representation (Ql B.p) (GL (Fin D.N) D.K) Mp}

def eMap (Φ : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σp))
    (T : ArtinGaloisProofs.CoefficientTransportOperators.SL (B.iC : Ql B.p →+* ℂ) (Rep.of (DiagonalInvariantFunctionsRep D U' σp)) (Rep.of (DiagonalInvariantFunctionsRep D U' σ))) (i : ℕ) :
    TwistedPadicCohomology W0 f cc i →+ HcV D U' σ i :=
  (ArtinGaloisProofs.CoefficientTransportOperators.fh T i : HcV D U' σp i →+ HcV D U' σ i).comp (comparisonOnCohomology Φ i).toAddMonoidHom

theorem core2 (hCoh : CohomologyEigenspaceAtPoint) (hU : PhiMatchesUOperatorsAtPoint) (hTR : PhiMatchesTOperatorsAtPoint) (hH : PhiMatchesHeckeAlgebraAtPoint)
    (hyp : CmpHypS n χ f)
    {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K} (hπU : ∀ w, IsUnif (D := D) (πU w))
    (o : LevelOperatorChoice W0 f cc πU) {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    (hL : IsAdmissibleComparisonLevel W0 f cc U' Uw) (k : Mp ≃ₗ[Ql B.p] WeylModuleTensorSpan (WFb W0)) (hk : IsPadicCoefficientModule W0 σp k)
    (Φ : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σp)) (hΦ : IsPhi W0 f cc U' σp k Φ)
    (hinj : Function.Injective Φ.hom)
    (s : Mp ≃+ M) (sl : ∀ (a : Ql B.p) x, s (a • x) = B.iC a • s x) (eq : ∀ γ x, s (σp γ x) = σ γ (s x)) (i : ℕ) :
    let e : TwistedPadicCohomology W0 f cc i →+ HcV D U' σ i :=
      eMap Φ (ArtinGaloisProofs.CoefficientTransportOperators.onFixedFunctions D U' (φ := (B.iC : Ql B.p →+* ℂ)) (σ := σp) (σ' := σ) s.toAddMonoidHom sl eq) i
    Function.Injective e ∧ (∀ (a : Ql B.p) x, e (a • x) = B.iC a • e x) ∧
          Set.range e = (RightTranslationEigenspace D U' (LevelSubgroup D n cc) σ (inverseNebentypusValue f) i : Set (HcV D U' σ i)) ∧
          (∀ (w : PlaceOutsideLevel D n) (j : Fin D.N) (ϖ : (w.1.adicCompletion D.K)ˣ) (t : FiniteAdelicGL₁₁ D)
              (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
            IsUnif (D := D) (ϖ : w.1.adicCompletion D.K) → IsLoc D w.1 (j.val + 1) ϖ t → IsDoubleCosetHeckeOperator₃ D U' σ t ψ →
            ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = e (cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) x)) ∧
          (∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}) (hp : (B.p : 𝓞 D.K) ∈ w.1.asIdeal) (t : FiniteAdelicGL₁₁ D)
              (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
            (∀ w', w' ≠ w.1 → comp D t w' = 1) →
            comp D t w.1 = Matrix.diagonal (fun a => if a = lastIndex₂ D then 1 else if Str D w.1 then πU w else (πU w)⁻¹) →
            IsDoubleCosetHeckeOperator₃ D U' σ t ψ →
            ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = B.iC (lowestWeightEigenvalue (basic D) ⟨w.1, hp⟩ (πU w)) • e (cohomologyEndomorphism i (cochainMapOfHom D (o.U w)) x)) ∧
          (∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (k : ℕ) (plus : Bool), (if plus then k ≤ B.b + 1 else k ≤ B.b) →
            ∀ (j : Fin D.r) (m : ℕ), PlaceLiesAbove w.1 (D.q j m) → ∀ (emb : (D.q j m).adicCompletion D.F →+* w.1.adicCompletion D.K),
              (∀ x : D.F, emb (algebraMap D.F _ x) = baseToCompletion (D := D) w.1 x) →
            ∀ (t : FiniteAdelicGL₁₁ D) (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
              (∀ w', w' ≠ w.1 → comp D t w' = 1) →
              comp D t w.1 = Matrix.diagonal (fun a : Fin D.N => if a.val < (if plus then k else B.b + 1 + k) then
                (if Str D w.1 then emb (D.unif j m) else (emb (D.unif j m))⁻¹) else 1) →
              IsDoubleCosetHeckeOperator₃ D U' σ t ψ →
              ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = e (cohomologyEndomorphism i (cochainMapOfHom D (if plus then o.P w k else o.M w k)) x)) ∧
          ∀ (hh : RamifiedHeckeFunction D c W0) (ψ0 : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc))
              (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
            IsTwistedHeckeOperator W0 f cc hh ψ0 → IsHeckeElementOperator D U' σ (fun a : c.O => B.iC (a : Ql B.p)) hh ψ →
            ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = e (cohomologyEndomorphism i (cochainMapOfHom D ψ0) x) := by
  intro e
  let T := ArtinGaloisProofs.CoefficientTransportOperators.onFixedFunctions D U' (φ := (B.iC : Ql B.p →+* ℂ)) (σ := σp) (σ' := σ) s.toAddMonoidHom sl eq
  let Ti := ArtinGaloisProofs.CoefficientTransportOperators.onFixedFunctions D U' (φ := (B.iC.symm : ℂ →+* Ql B.p)) (σ := σ) (σ' := σp) s.symm.toAddMonoidHom
    (fun r x => s.injective (by simp [sl]))
    (fun γ x => s.injective (by simp [eq]))
  let eI : HcV D U' σp i →+ HcV D U' σ i := ArtinGaloisProofs.CoefficientTransportOperators.fh T i
  have hTU : ∀ F, Ti.f (T.f F) = F := fun F => Subtype.ext (funext fun g => s.symm_apply_apply _)
  have hUT : ∀ F, T.f (Ti.f F) = F := fun F => Subtype.ext (funext fun g => s.apply_symm_apply _)
  have heb : Function.Bijective eI := Function.bijective_iff_has_inverse.2
    ⟨ArtinGaloisProofs.CoefficientTransportOperators.fh Ti i, ArtinGaloisProofs.CoefficientTransportOperators.cohomologyTransport_leftInverse T Ti hTU i, ArtinGaloisProofs.CoefficientTransportOperators.cohomologyTransport_leftInverse Ti T hUT i⟩
  have hes : ∀ (a : Ql B.p) x, eI (a • x) = B.iC a • eI x := ArtinGaloisProofs.CoefficientTransportOperators.cohomologyTransport_smul T i
  have heHk : ∀ (t : FiniteAdelicGL₁₁ D) ψp ψ, IsHeckeOperatorOverRing D U' σp t ψp → IsDoubleCosetHeckeOperator₃ D U' σ t ψ →
      ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (eI x) = eI (InducedCohomologyEnd D U' σp ψp i x) := by
    intro t ψp ψ hp h x
    refine ArtinGaloisProofs.CoefficientTransportOperators.cohomologyTransport_map_comm T ψp ψ (fun F => Subtype.ext (funext fun g => ?_)) i x
    refine Eq.trans ?_ (h (T.f F) g).symm
    show s ((ψp.hom F).1 g) = _
    refine (congrArg s (hp F g)).trans ?_
    rw [AddEquiv.map_finsum]
    refine finsum_congr fun h' => ?_
    rw [AddEquiv.map_finsum]
    rfl
  have heRt : ∀ (u : FiniteAdelicGL₁₁ D) ψp ψ, IsRightTranslationOverRing D U' σp u ψp → IsRightTranslation D U' σ u ψ →
      ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (eI x) = eI (InducedCohomologyEnd D U' σp ψp i x) := by
    intro u ψp ψ hp h x
    refine ArtinGaloisProofs.CoefficientTransportOperators.cohomologyTransport_map_comm T ψp ψ (fun F => Subtype.ext (funext fun g => ?_)) i x
    refine Eq.trans ?_ (h (T.f F) g).symm
    exact congrArg s (hp F g)
  have heHop : ∀ (hh : RamifiedHeckeFunction D c W0) ψp ψ, IsHeckeElementOperator D U' σp (fun a : c.O => (a : Ql B.p)) hh ψp →
      IsHeckeElementOperator D U' σ (fun a : c.O => B.iC (a : Ql B.p)) hh ψ →
      ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (eI x) = eI (InducedCohomologyEnd D U' σp ψp i x) := by
    intro hh ψp ψ hp h x
    obtain ⟨Rs, hR⟩ := ArtinGaloisProofs.HeckeConvolutionHomotopy.exists_valid (ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds B) hh
    refine ArtinGaloisProofs.CoefficientTransportOperators.cohomologyTransport_map_comm T ψp ψ (fun F => Subtype.ext (funext fun g => ?_)) i x
    refine Eq.trans ?_ (h Rs hR.1 hR.2 (T.f F) g).symm
    show s ((ψp.hom F).1 g) = _
    refine (congrArg s (hp Rs hR.1 hR.2 F g)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => sl _ _
  obtain ⟨hP, hUw, hle, hnorm, -⟩ := id hL
  obtain ⟨hhinj, hhran⟩ := hCoh B D c W0 n χ f hyp cc U' Uw hL Mp σp k hk Φ hΦ hinj i
  have hpr : Subsingleton M → ∀ y z : HcV D U' σ i, y = z := fun hM y z => by
    have : Subsingleton (LevelInvariantFunctions₂ D (R := ℂ) (M := M) U') := ⟨fun a b => Subtype.ext (funext fun g => Subsingleton.elim _ _)⟩
    exact (subsingleton_groupCohomology (Rep.of (DiagonalInvariantFunctionsRep D U' σ)) i).elim y z
  refine ⟨heb.1.comp hhinj, fun a x => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show eI (comparisonOnCohomology Φ i (a • x)) = _
    rw [map_smul]
    exact hes a (comparisonOnCohomology Φ i x)
  · have hnu : ∀ u ∈ LevelSubgroup D n cc, ∀ x ∈ U', u⁻¹ * x * u ∈ U' := fun u hu x hx => by
      simpa using hnorm u⁻¹ ((LevelSubgroup D n cc).inv_mem hu) x hx
    have hr : Set.range e = eI '' (TranslationEigenspaceOverRing D U' (LevelSubgroup D n cc) σp (fun u => (((invNebentypusAtPoint f u)⁻¹ : (Ql B.p)ˣ) : Ql B.p)) i : Set _) := by
      rw [← hhran]
      exact Set.range_comp eI (comparisonOnCohomology Φ i)
    rw [hr]
    ext y
    simp only [Set.mem_image, SetLike.mem_coe, RightTranslationEigenspace, TranslationEigenspaceOverRing, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
    constructor
    · rintro ⟨z, hz, rfl⟩ u hu ψ hψ
      obtain ⟨ψp, hψp⟩ := exists_isRightTranslationOverRing σp u (hnu u hu)
      rw [heRt u ψp ψ hψp hψ, hz u hu ψp hψp, hes]
      rfl
    · intro hy
      obtain ⟨z, rfl⟩ := heb.2 y
      refine ⟨z, fun u hu ψp hψp => heb.1 ?_, rfl⟩
      obtain ⟨ψ, hψ⟩ := exists_isRightTranslationOverRing σ u (hnu u hu)
      rw [← heRt u ψp ψ hψp hψ, hy u hu ψ hψ, hes]
      rfl
  · intro w j ϖ t ψ hu ht hψ x
    rcases subsingleton_or_nontrivial M with hM | hM
    · exact hpr hM _ _
    obtain ⟨ψp, hψp⟩ := exists_isHeckeOperatorOverRing σp hψ
    have hc := (hTR B D c W0 n χ f hyp cc U' Uw hL Mp σp k hk Φ hΦ).1 w j ϖ t (o.T w j) ψp hu ht (o.hT w j) hψp
    exact (heHk t ψp ψ hψp hψ (comparisonOnCohomology Φ i x)).trans (congrArg eI (hcomm Φ i _ _ hc x).symm)
  · intro w hp t ψ h1 h2 hψ x
    rcases subsingleton_or_nontrivial M with hM | hM
    · exact hpr hM _ _
    obtain ⟨ψp, hψp⟩ := exists_isHeckeOperatorOverRing σp hψ
    have hc := hU B D c W0 n χ f hyp cc U' Uw hL Mp σp k hk Φ hΦ w.1 hp w.2 (πU w) (o.U w) ψp t (o.hU w) h1 h2 hψp
    have hne : lowestWeightEigenvalue (basic D) ⟨w.1, hp⟩ (πU w) ≠ 0 := lowestWeightEigenvalue_ne _ _ (fun h0 => by
      have hu := hπU w
      rw [h0] at hu
      simp [IsUnif] at hu
      exact WithZero.exp_ne_zero hu.symm)
    set l := lowestWeightEigenvalue (basic D) ⟨w.1, hp⟩ (πU w)
    rw [← CategoryTheory.Linear.comp_smul] at hc
    have h3 : comparisonOnCohomology Φ i (cohomologyEndomorphism i (cochainMapOfHom D (o.U w)) x) = l⁻¹ • InducedCohomologyEnd D U' σp ψp i (comparisonOnCohomology Φ i x) :=
      (hcomm Φ i _ _ hc x).trans (groupCohomology_map_smul_apply ψp l⁻¹ i (comparisonOnCohomology Φ i x))
    refine (heHk t ψp ψ hψp hψ (comparisonOnCohomology Φ i x)).trans ?_
    show _ = B.iC l • eI (comparisonOnCohomology Φ i (cohomologyEndomorphism i (cochainMapOfHom D (o.U w)) x))
    rw [h3, ← hes, smul_smul, mul_inv_cancel₀ hne, one_smul]
  · intro w kk plus hk' j m hov emb hemb t ψ h1 h2 hψ x
    rcases subsingleton_or_nontrivial M with hM | hM
    · exact hpr hM _ _
    obtain ⟨ψp, hψp⟩ := exists_isHeckeOperatorOverRing σp hψ
    have hb : if plus then IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w.1 kk (monoidActionAtPoint W0 f) (if plus then o.P w kk else o.M w kk)
        else IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w.1 kk (monoidActionAtPoint W0 f) (if plus then o.P w kk else o.M w kk) := by
      cases plus
      · exact o.hM w kk hk'
      · exact o.hP w kk hk'
    have hc := (hTR B D c W0 n χ f hyp cc U' Uw hL Mp σp k hk Φ hΦ).2 w.1 w.2 kk plus _ hb j m hov emb hemb t ψp h1 h2 hψp
    exact (heHk t ψp ψ hψp hψ (comparisonOnCohomology Φ i x)).trans (congrArg eI (hcomm Φ i _ _ hc x).symm)
  · intro hh ψ0 ψ hψ0 hψ x
    rcases subsingleton_or_nontrivial M with hM | hM
    · exact hpr hM _ _
    obtain ⟨ψp, hψp⟩ := exists_padic_isHeckeElementOperator σp hψ
    have hc := hH B D c W0 n χ f hyp cc U' Uw hL Mp σp k hk Φ hΦ hh ψ0 ψp hψ0 hψp
    exact (heHop hh ψp ψ hψp hψ (comparisonOnCohomology Φ i x)).trans (congrArg eI (hcomm Φ i _ _ hc x).symm)

end ArtinGaloisProofs.NebentypusGaloisInvariance
