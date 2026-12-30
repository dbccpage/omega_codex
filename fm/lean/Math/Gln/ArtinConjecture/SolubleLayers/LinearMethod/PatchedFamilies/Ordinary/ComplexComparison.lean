import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Ordinary.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.OnCohomology
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.ProductLevel
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.CoefficientStability
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.EigenspaceEmbedding
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.LatticeCohomologyEigenspace
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.DiagonalOperatorsArithmetic
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.UpOperators
import Gln.ArtinConjecture.GaloisFields.Families.SemilinearTransport.HeckeOperators
namespace ArtinSoluble.L.PatchedFamilies.Ord
open Filter CategoryTheory ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {W0 : BasicWeightData D} {n cc i : ℕ} {χ : Arith D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql J.p}
  {φ : RamanujanSelberg.G D.K D.N → ℂ} {w : RamanujanSelberg.Pl D.K} {ϖ : w.adicCompletion D.K}
open ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGaloisProofs.CoefficientComparisonOperators Classical
variable {M : Type} [AddCommGroup M] [Module ℂ M] {σ : Representation ℂ (GL (Fin D.N) D.K) M} {U : Subgroup (FiniteAdelicGL₁₁ D)}
  (e : TwistedPadicCohomology W0 f cc D.β →+ HcV D U σ D.β)

def Carries (ψ₀ : FuR D _ (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D _ (twistedLevelRepAtPoint₂ W0 f cc)) (t : FiniteAdelicGL₁₁ D) (l : Ql J.p) : Prop :=
  ∀ ψ, IsDoubleCosetHeckeOperator₃ D U σ t ψ → ∀ x, CohomologyEndomorphism₂ D U σ ψ D.β (e x) = e ((l • cohomologyEndomorphism D.β (cochainMapOfHom D ψ₀)) x)

variable (ϖ) in
structure IsCmp (hp : (J.p : NumberField.RingOfIntegers D.K) ∈ w.asIdeal) : Prop where
  inj : Function.Injective e
  smul : ∀ (a : Ql J.p) x, e (a • x) = J.iC a • e x
  rt : ∀ u ∈ LevelSubgroup D n cc, ∀ ψ, IsRightTranslation D U σ u ψ → ∀ x, CohomologyEndomorphism₂ D U σ ψ D.β (e x) = inverseNebentypusValue f u • e x
  top : ∀ (v : PlaceOutsideLevel D n) (j : Fin D.N) π t ψ, IsUnif (D := D) (Units.val π) → IsLoc D v.1 (j.1 + 1) π t →
    ArtinGalois.Fam.IsTop D _ (twistedLevelRepAtPoint₂ W0 f cc) v.1 (j.1 + 1) ψ → Carries e ψ t 1
  uw : ∀ ψ t, IsUpOperator D _ (twistedLevelRepAtPoint₂ W0 f cc) w ϖ (zF W0 w ϖ) ψ → IsLocAt D w (.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w ϖ)) t → Carries e ψ t (lowestWeightEigenvalue (basic D) ⟨w, hp⟩ ϖ)
  isPartialUpOperator₂ : ∀ i ψ t, 0 < i → i < D.N → IsPartialUpOperator D _ (twistedLevelRepAtPoint₂ W0 f cc) w i ϖ
                       (scAct D (DescendedBasicLattice c W0) (Ql J.p) (lowestWeightEigenvalueAt (basic D) ⟨w, hp⟩ i ϖ)⁻¹ (epsilon (IsPartialUniformiserDiagonal ⟨w, hp⟩ i ϖ))) ψ →
    IsLocAt D w (.diagonal fun j => if j.1 < i then (if Str D w then ϖ else ϖ⁻¹) else 1) t → Carries e ψ t (lowestWeightEigenvalueAt (basic D) ⟨w, hp⟩ i ϖ)

theorem IsCmp.lam_ne (lam : RegularWeightTuple D) (w : PlP D) (i) {π} (h : π ≠ 0) : lowestWeightEigenvalueAt lam w i π ≠ 0 := by
  refine finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) fun j => finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) ?_
  rintro rfl
  exact zpow_ne_zero _ ((map_ne_zero j.2.1).2 h)

variable (W0) in
theorem IsCmp.exists_isPadicCoefficientModule : ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (Ql J.p) M) (σ : Representation (Ql J.p) (GL (Fin D.N) D.K) M) (k : _),
    IsPadicCoefficientModule W0 σ k :=
  ⟨WeylModuleTensorSpan (WFb W0), inferInstance, inferInstance, Representation.subrepresentation (weylModuleRationalRepresentation D (WFb W0)) (WeylModuleTensorSpan (WFb W0))
    fun γ x => vSStab_holds J D (basic D) (WFb W0) γ x, .refl _ _, fun _ _ => rfl⟩

variable (W0) in
theorem IsCmp.eventually (hyp : CmpHypS n χ f) (hf : EvF n χ φ f) (hw : D.LiesAbovePlaceSet₂ D.P w) (hp) (ϖ0 : ϖ ≠ 0) (hσ : SigOfV D (basic D) σ) :
    ∀ᶠ cc in atTop, ∃ U Uw, IsAdmissibleComparisonLevel W0 f cc U Uw ∧ ∃ e : TwistedPadicCohomology W0 f cc D.β →+ HcV D U σ D.β, IsCmp ϖ e hp := by
  filter_upwards [eventually_atTop.2 (productLevelAtPoint_holds J D c W0 n χ f hyp), op_phi (W0 := W0) (ϖ := ϖ) hyp hf hw hp] with cc ⟨U, Uw, hL⟩ op
  obtain ⟨Mp, _, _, σp, k, hk⟩ := exists_isPadicCoefficientModule W0
  obtain ⟨Φ, hΦ, inj, -⟩ := phiModA_holds J D c W0 n χ f hyp cc U Uw hL Mp σp k hk
  obtain ⟨inj, ran⟩ := cohomologyEigenspaceAtPoint_holds J D c W0 n χ f hyp cc U Uw hL Mp σp k hk Φ hΦ inj D.β
  obtain ⟨e, bij, sl, hHk, hRt, -⟩ := iotaTrH_holds J D c W0 U Mp σp k hk M σ hσ D.β
  have key {ψ₀ t} {l : Ql J.p} (ne : l ≠ 0) (h : ∀ ψ, IsHeckeOperatorOverRing D U σp t ψ → ψ₀ ≫ Φ = l⁻¹ • (Φ ≫ ψ)) :
      Carries (e.comp (comparisonOnCohomology Φ D.β).toAddMonoidHom) ψ₀ t l := fun ψ hψ x => by
    rcases subsingleton_or_nontrivial M with _ | _
    · have : Subsingleton (LevelInvariantFunctions₂ D (R := ℂ) (M := M) U) := ⟨fun a b => Subtype.ext (funext fun g => Subsingleton.elim _ _)⟩
      exact (subsingleton_groupCohomology (Rep.of (DiagonalInvariantFunctionsRep D U σ)) _).elim _ _
    obtain ⟨ψp, hψp⟩ := exists_isHeckeOperatorOverRing σp hψ
    specialize h ψp hψp
    rw [← Linear.comp_smul] at h
    exact (hHk t ψp ψ hψp hψ (comparisonOnCohomology Φ _ x)).trans (congrArg e (((comparisonOnCohomology Φ D.β).map_smul l _).trans
      ((eq_inv_smul_iff₀ ne).1 ((hcomm Φ _ _ _ h x).trans (groupCohomology_map_smul_apply ψp l⁻¹ _ (comparisonOnCohomology Φ _ x))))).symm)
  refine ⟨U, Uw, hL, e.comp (comparisonOnCohomology Φ D.β).toAddMonoidHom, bij.1.comp inj, fun a x => (congrArg e ((comparisonOnCohomology Φ D.β).map_smul a x)).trans (sl _ _),
    fun u hu ψ hψ x => ?_, fun v j π t ψ₀ hu ht h => key one_ne_zero fun ψ hψ => ?_,
    fun _ _ h ht => key (lowestWeightEigenvalue_ne _ _ ϖ0) fun _ => ArtinGaloisProofs.UOperatorLatticeComparison.ops hL hΦ hp hw h ht,
    fun i ψ₀ t i0 lt h ht => key (lam_ne _ _ _ ϖ0) fun ψ => op U Uw hL Mp σp k Φ hΦ i ψ₀ ψ t i0 lt h ht⟩
  · have m : comparisonOnCohomology Φ D.β x ∈ TranslationEigenspaceOverRing D U _ σp _ _ := ran.le ⟨x, rfl⟩
    simp only [TranslationEigenspaceOverRing, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at m
    obtain ⟨ψp, hψp⟩ := exists_isRightTranslationOverRing (U := U) σp u fun x hx => by simpa using hL.2.2.2.1 u⁻¹ (inv_mem hu) x hx
    exact (hRt u ψp ψ hψp hψ _).trans ((congrArg e (m u hu ψp hψp)).trans (sl _ _))
  · rw [inv_one, one_smul]
    exact (phiMatchesTOperatorsAtPoint_holds J D c W0 n χ f hyp cc U Uw hL Mp σp k hk Φ hΦ).1 v j π t ψ₀ ψ hu ht h hψ

end ArtinSoluble.L.PatchedFamilies.Ord
