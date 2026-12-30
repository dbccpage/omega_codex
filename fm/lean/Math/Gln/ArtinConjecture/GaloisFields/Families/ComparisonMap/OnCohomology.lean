import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.NormalisingTranslations
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientComparisonOperators
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B}

theorem lowestWeightEigenvalue_ne (lam : RegularWeightTuple D) (w : PlP D) {π : w.1.adicCompletion D.K} (hπ : π ≠ 0) : lowestWeightEigenvalue lam w π ≠ 0 := by
  unfold lowestWeightEigenvalue
  refine finprod_induction (p := fun z => z ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) fun i => ?_
  refine finprod_induction (p := fun z => z ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) fun h => ?_
  subst h
  exact zpow_ne_zero _ fun h0 => hπ (i.2.1.injective (h0.trans (map_zero _).symm))

def comparisonOnCohomology {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ} {U' : Subgroup (FiniteAdelicGL₁₁ D)}
    {Mp : Type} [AddCommGroup Mp] [Module (Ql B.p) Mp] {σp : Representation (Ql B.p) (GL (Fin D.N) D.K) Mp}
    (Φ : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σp)) (i : ℕ) : TwistedPadicCohomology W0 f cc i →ₗ[Ql B.p] HcV D U' σp i :=
  (HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor (Ql B.p) (GL (Fin D.N) D.K)).map Φ) i).hom

theorem hcomm {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ} {U' : Subgroup (FiniteAdelicGL₁₁ D)}
    {Mp : Type} [AddCommGroup Mp] [Module (Ql B.p) Mp] {σp : Representation (Ql B.p) (GL (Fin D.N) D.K) Mp}
    (Φ : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σp)) (i : ℕ)
    (ψ0 : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc))
    (ψp : Rep.of (DiagonalInvariantFunctionsRep D U' σp) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σp)) (heq : ψ0 ≫ Φ = Φ ≫ ψp) (x : TwistedPadicCohomology W0 f cc i) :
    comparisonOnCohomology Φ i (cohomologyEndomorphism i (cochainMapOfHom D ψ0) x) = InducedCohomologyEnd D U' σp ψp i (comparisonOnCohomology Φ i x) :=
  (groupCohomology_map_comp_apply ψ0 Φ i x).symm.trans (heq ▸ groupCohomology_map_comp_apply Φ ψp i x)

theorem core (hPhi : PhiModA) (hCoh : CohomologyEigenspaceAtPoint) (hU : PhiMatchesUOperatorsAtPoint) (hTR : PhiMatchesTOperatorsAtPoint) (hH : PhiMatchesHeckeAlgebraAtPoint) (hIota : IotaTrH)
    {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {χ : Arith D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} (hyp : CmpHypS n χ f)
    {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K} (hπU : ∀ w, IsUnif (D := D) (πU w))
    {cc : ℕ} (o : LevelOperatorChoice W0 f cc πU) {M : Type} [AddCommGroup M] [Module ℂ M]
    {σ : Representation ℂ (GL (Fin D.N) D.K) M} (hσ : ArtinGalois.CuspidalCohomologyInputs.SigOfV D (basic D) σ)
    {U' : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    (hL : IsAdmissibleComparisonLevel W0 f cc U' Uw) {Mp : Type} [AddCommGroup Mp] [Module (Ql B.p) Mp]
    (σp : Representation (Ql B.p) (GL (Fin D.N) D.K) Mp) (k : Mp ≃ₗ[Ql B.p] WeylModuleTensorSpan (WFb W0)) (hk : IsPadicCoefficientModule W0 σp k) (i : ℕ) :
    ∃ e : TwistedPadicCohomology W0 f cc i →+ HcV D U' σ i,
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
  obtain ⟨hP, hUw, hle, hnorm, -⟩ := id hL
  obtain ⟨Φ, hΦ, hinj, -⟩ := hPhi B D c W0 n χ f hyp cc U' Uw hL Mp σp k hk
  obtain ⟨hhinj, hhran⟩ := hCoh B D c W0 n χ f hyp cc U' Uw hL Mp σp k hk Φ hΦ hinj i
  obtain ⟨eI, heb, hes, heHk, heRt, heHop⟩ := hIota B D c W0 U' Mp σp k hk M σ hσ i
  let e : TwistedPadicCohomology W0 f cc i →+ HcV D U' σ i := eI.comp (comparisonOnCohomology Φ i).toAddMonoidHom
  have hpr : Subsingleton M → ∀ y z : HcV D U' σ i, y = z := fun hM y z => by
    have : Subsingleton (LevelInvariantFunctions₂ D (R := ℂ) (M := M) U') := ⟨fun a b => Subtype.ext (funext fun g => Subsingleton.elim _ _)⟩
    exact (subsingleton_groupCohomology (Rep.of (DiagonalInvariantFunctionsRep D U' σ)) i).elim y z
  refine ⟨e, heb.1.comp hhinj, fun a x => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show eI (comparisonOnCohomology Φ i (a • x)) = _
    rw [map_smul]
    exact hes a (comparisonOnCohomology Φ i x)
  ·
    have hnu : ∀ u ∈ LevelSubgroup D n cc, ∀ x ∈ U', u⁻¹ * x * u ∈ U' := fun u hu x hx => by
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
  ·
    intro w j ϖ t ψ hu ht hψ x
    rcases subsingleton_or_nontrivial M with hM | hM
    · exact hpr hM _ _
    obtain ⟨ψp, hψp⟩ := exists_isHeckeOperatorOverRing σp hψ
    have hc := (hTR B D c W0 n χ f hyp cc U' Uw hL Mp σp k hk Φ hΦ).1 w j ϖ t (o.T w j) ψp hu ht (o.hT w j) hψp
    exact (heHk t ψp ψ hψp hψ (comparisonOnCohomology Φ i x)).trans (congrArg eI (hcomm Φ i _ _ hc x).symm)
  ·
    intro w hp t ψ h1 h2 hψ x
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
  ·
    intro w kk plus hk' j m hov emb hemb t ψ h1 h2 hψ x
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
  ·
    intro hh ψ0 ψ hψ0 hψ x
    rcases subsingleton_or_nontrivial M with hM | hM
    · exact hpr hM _ _
    obtain ⟨ψp, hψp⟩ := exists_padic_isHeckeElementOperator σp hψ
    have hc := hH B D c W0 n χ f hyp cc U' Uw hL Mp σp k hk Φ hΦ hh ψ0 ψp hψ0 hψp
    exact (heHop hh ψp ψ hψp hψ (comparisonOnCohomology Φ i x)).trans (congrArg eI (hcomm Φ i _ _ hc x).symm)

end ArtinGaloisProofs.CoefficientComparisonOperators
