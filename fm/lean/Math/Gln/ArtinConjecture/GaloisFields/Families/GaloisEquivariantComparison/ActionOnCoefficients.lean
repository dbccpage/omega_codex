import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.AdelicGaloisExtension
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.LevelStability02
import Gln.ArtinConjecture.GaloisFields.Families.FactorPermutation.LatticeStability
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.AdelicExtension
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NebentypusGaloisInvariance
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B}

theorem triv_inv (γ : AbsGaloisRat) : FixesBaseFieldPointwise (B := B) γ⁻¹ ↔ FixesBaseFieldPointwise (B := B) γ := by
  have key : ∀ g : AbsGaloisRat, FixesBaseFieldPointwise (B := B) g → FixesBaseFieldPointwise (B := B) g⁻¹ := fun g h x hx => by
    have e := congrArg (g⁻¹ : AbsGaloisRat) (h x hx)
    simpa using e.symm
  exact ⟨fun h => by simpa using key _ h, key γ⟩

theorem triv_gal (γ : AbsGaloisRat) : γ ∈ DworkFamily.St.Gal B.E ↔ FixesBaseFieldPointwise (B := B) γ := ArtinGaloisProofs.LevelGaloisStability.mem_gal

theorem map_thetaGL_comm {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {m : Type} [Fintype m] [DecidableEq m] (x : GL m R) :
    Matrix.GeneralLinearGroup.map φ (inverseTransposeHom₄ x) = inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map φ x) := by
  refine Units.ext ?_
  ext i j
  show φ ((x⁻¹).val j i) = ((Matrix.GeneralLinearGroup.map φ x)⁻¹).val j i
  rw [← map_inv]
  rfl

theorem thetaGL_involutive {R : Type} [CommRing R] {m : Type} [Fintype m] [DecidableEq m] (x : GL m R) : inverseTransposeHom₄ (inverseTransposeHom₄ x) = x :=
  Units.ext (Matrix.transpose_transpose _)

theorem res_res (γ : AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹) (x : D.K) : gRes D γ hγ (gRes D γ⁻¹ hγ' x) = x :=
  Subtype.ext (by show γ (γ⁻¹ (x : Qb)) = x; simp)

theorem ad_inv (γ : AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹)
    (a a' : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K)
    (ha : AdExt D γ hγ a) (ha' : AdExt D γ⁻¹ hγ' a') (y : FiniteAdeleRing (𝓞 D.K) D.K) : a (a' y) = y := by
  have h := AutomorphicRepresentationsGL.ring_ext (K := D.K) (f := ((a : _ →+* _).comp (a' : FiniteAdeleRing (𝓞 D.K) D.K →+* FiniteAdeleRing (𝓞 D.K) D.K)))
    (f' := RingHom.id (FiniteAdeleRing (𝓞 D.K) D.K)) (ha.2.comp ha'.2) continuous_id fun x => by
      show a (a' (algebraMap D.K _ x)) = algebraMap D.K _ x
      rw [ha'.1, ha.1, res_res]
  exact congrFun h y

theorem adelic_galois_action_inv_cancel (γ : AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹)
    (a a' : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K)
    (ha : AdExt D γ hγ a) (ha' : AdExt D γ⁻¹ hγ' a') (x : FiniteAdelicGL₁₁ D) : gA D a γ (gA D a' γ⁻¹ x) = x := by
  have e : ∀ y : FiniteAdelicGL₁₁ D, Matrix.GeneralLinearGroup.map (a : FiniteAdeleRing (𝓞 D.K) D.K →+* FiniteAdeleRing (𝓞 D.K) D.K)
      (Matrix.GeneralLinearGroup.map (a' : FiniteAdeleRing (𝓞 D.K) D.K →+* FiniteAdeleRing (𝓞 D.K) D.K) y) = y :=
    fun y => Units.ext (Matrix.ext fun i j => by
      show a (a' (y.val i j)) = y.val i j
      exact ad_inv γ hγ hγ' a a' ha ha' _)
  by_cases h : FixesBaseFieldPointwise (B := B) γ
  · rw [gA, if_pos h, gA, if_pos ((triv_inv γ).2 h)]
    exact e x
  · rw [gA, if_neg h, gA, if_neg (mt (triv_inv γ).1 h), MonoidHom.comp_apply, MonoidHom.comp_apply, map_thetaGL_comm,
      thetaGL_involutive, e]

theorem adelic_galois_action_diagonalEmbedding (γ : AbsGaloisRat) (hγ : GalK D γ) (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K)
    (ha : ∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) (x : GL (Fin D.N) D.K) :
    gA D a γ (iK D x) = iK D (gK D γ hγ x) := by
  have e : Matrix.GeneralLinearGroup.map (a : _ →+* _) (iK D x) =
      iK D (Matrix.GeneralLinearGroup.map (gRes D γ hγ) x) := Units.ext (Matrix.ext fun i j => ha _)
  by_cases h : FixesBaseFieldPointwise (B := B) γ
  · rw [gA, if_pos h, gK, if_pos h]
    exact e
  · rw [gA, if_neg h, gK, if_neg h, MonoidHom.comp_apply, MonoidHom.comp_apply, e]
    exact (map_thetaGL_comm _ _).symm

theorem alpha (γ : AbsGaloisRat) (hγ : GalK D γ) : ArtinGalois.CuspidalCohomologyInputs.IsAlpha D γ (gK D γ hγ) := by
  refine ⟨hγ, fun x a b => ?_⟩
  by_cases h : FixesBaseFieldPointwise (B := B) γ
  · rw [if_pos ((triv_gal γ).2 h), gK, if_pos h]
    rfl
  · rw [if_neg (mt (triv_gal γ).1 h), gK, if_neg h]
    rfl

variable (W0 : BasicWeightData D) (γ : AbsGaloisRat) (hγ : GalK D γ)

theorem latticePermutation_mem_VS {x : AmbientWeightTensorSpace (WFb W0)} (hx : x ∈ WeylModuleTensorSpan (WFb W0)) : ArtinGaloisProofs.LatticePermutationAction.PP W0 γ hγ x ∈ WeylModuleTensorSpan (WFb W0) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact Submodule.subset_span ⟨fun i => g (ArtinGaloisProofs.LatticePermutationAction.pe γ hγ i), fun i => hg (ArtinGaloisProofs.LatticePermutationAction.pe γ hγ i),
      ArtinGaloisProofs.LatticePermutationAction.PP_tprod_eq_tprod_perm W0 γ hγ g⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

theorem latticePermutation_symm_mem_VS {x : AmbientWeightTensorSpace (WFb W0)} (hx : x ∈ WeylModuleTensorSpan (WFb W0)) :
    (ArtinGaloisProofs.LatticePermutationAction.PP W0 γ hγ).symm x ∈ WeylModuleTensorSpan (WFb W0) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    refine Submodule.subset_span ⟨fun i => g ((ArtinGaloisProofs.LatticePermutationAction.factorPermutation γ hγ).symm i), fun i => hg ((ArtinGaloisProofs.LatticePermutationAction.factorPermutation γ hγ).symm i), ?_⟩
    refine (LinearEquiv.symm_apply_eq _).2 ((congrArg _ (funext fun i => ?_)).trans
      (ArtinGaloisProofs.LatticePermutationAction.PP_tprod_eq_tprod_perm W0 γ hγ (fun i => g ((ArtinGaloisProofs.LatticePermutationAction.factorPermutation γ hγ).symm i))).symm)
    rw [show (ArtinGaloisProofs.LatticePermutationAction.factorPermutation γ hγ).symm (ArtinGaloisProofs.LatticePermutationAction.pe γ hγ i) = i from (ArtinGaloisProofs.LatticePermutationAction.factorPermutation γ hγ).symm_apply_apply i]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

def PS : WeylModuleTensorSpan (WFb W0) ≃ₗ[Ql B.p] WeylModuleTensorSpan (WFb W0) where
  toFun x := ⟨ArtinGaloisProofs.LatticePermutationAction.PP W0 γ hγ x, latticePermutation_mem_VS W0 γ hγ x.2⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' r x := Subtype.ext (map_smul _ _ _)
  invFun x := ⟨(ArtinGaloisProofs.LatticePermutationAction.PP W0 γ hγ).symm x, latticePermutation_symm_mem_VS W0 γ hγ x.2⟩
  left_inv x := Subtype.ext (LinearEquiv.symm_apply_apply _ _)
  right_inv x := Subtype.ext (LinearEquiv.apply_symm_apply _ _)

end ArtinGaloisProofs.NebentypusGaloisInvariance
