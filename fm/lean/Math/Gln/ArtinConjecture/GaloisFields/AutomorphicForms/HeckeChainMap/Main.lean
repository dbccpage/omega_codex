import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HeckeChainMap.OrbitShift
import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ClassMap
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.GlobalOperatorExistence
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
set_option maxHeartbeats 800000
noncomputable section
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

theorem ArtinGalois.HarmonicFormComparison.chainH_holds : ArtinGalois.HarmonicFormComparison.ChainH := by
  unfold ArtinGalois.HarmonicFormComparison.ChainH
  intro B D j wt V _ _ σ ρi _ hext U Uw S hL t φ' hk
  have hfin := ArtinGaloisProofs.GlobalHeckeOperator.orbit_finite D hL t
  let F : ∀ k, Om D j ρi U k →ₗ[ℂ] Om D j ρi U k := fun k =>
    (ArtinGaloisProofs.HeckeOperatorsOnCochains.heckeOperatorCochains (V := V) D U t hfin k).restrict (p := Om D j ρi U k) (q := Om D j ρi U k)
      (fun ω hω => ArtinGaloisProofs.CochainHeckeDifferential.hk_mem D j ρi U t hfin k ω hω)
  have hF : ∀ k (ω : Om D j ρi U k), ((F k ω : Om D j ρi U k) : Alt D V k) =
      ArtinGaloisProofs.HeckeOperatorsOnCochains.heckeOperatorCochains (V := V) D U t hfin k (ω : Alt D V k) := fun _ _ => rfl
  refine ⟨F, fun k ω => ?_, fun k γ ω => ?_, fun d hd k ω => ?_, fun aug haug f h h' => ?_⟩
  · rw [hF]; exact ArtinGaloisProofs.HeckeOperatorsOnCochains.hkRel_hkOp D U t hfin k _
  · apply Subtype.ext
    change ((F k (DifferentialFormsRep D j ρi U k γ ω) : Om D j ρi U k) : Alt D V k) =
      RationalLeftTranslation D (V := V) k γ ((F k ω : Om D j ρi U k) : Alt D V k)
    rw [hF, hF]
    change ArtinGaloisProofs.HeckeOperatorsOnCochains.heckeOperatorCochains (V := V) D U t hfin k (RationalLeftTranslation D (V := V) k γ (ω : Alt D V k)) = _
    ext X y
    rw [ArtinGaloisProofs.CochainHeckeDifferential.heckeOperator_cochain_apply]
    change _ = ArtinGaloisProofs.HeckeOperatorsOnCochains.heckeOperatorCochains (V := V) D U t hfin k (ω : Alt D V k) X ((rationalPointsToAdelic D γ)⁻¹ * y)
    rw [ArtinGaloisProofs.CochainHeckeDifferential.heckeOperator_cochain_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    change (ω : Alt D V k) X ((rationalPointsToAdelic D γ)⁻¹ * (y * _)) = _
    rw [mul_assoc]
  · apply Subtype.ext
    ext X y
    apply ArtinGaloisProofs.CochainHeckeDifferential.dual_ext
    intro ℓ
    rw [hd (k) (F k ω) X y ℓ, hF, ArtinGaloisProofs.CochainHeckeDifferential.heckeOperator_cochain_apply, map_sum, hF k ω]
    rw [ArtinGaloisProofs.CochainHeckeDifferential.chevalleyEilenbergValue_sum_translates D j σ ρi hext U hfin.toFinset (fun c => adelicOfFinitePart D (Quotient.out c))
      (fun c => ArtinGaloisProofs.CochainHeckeDifferential.adelicInfinitePart_finiteAdelicLift D _) k (ω : Alt D V k) ω.2 _
      (fun Z y' => ArtinGaloisProofs.CochainHeckeDifferential.heckeOperator_cochain_apply D U t hfin k _ Z y')]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact hd k ω X _ ℓ
  · apply Subtype.ext
    rw [hF]
    ext X y
    change ArtinGaloisProofs.HeckeOperatorsOnCochains.heckeOperatorCochains (V := V) D U t hfin 0 (aug f) X y = aug (φ'.hom f) X y
    rw [ArtinGaloisProofs.CochainHeckeDifferential.heckeOperator_cochain_apply, haug, hk, finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [haug]
    have e : (fun ι => twistedInfiniteCoordinate D j ι (y * adelicOfFinitePart D (Quotient.out c))) = fun ι => twistedInfiniteCoordinate D j ι y :=
      funext fun ι => ArtinGaloisProofs.CochainHeckeDifferential.twistedCoord_mul_of_infinitePart_eq_one D j ι y _ (ArtinGaloisProofs.CochainHeckeDifferential.adelicInfinitePart_finiteAdelicLift D _)
    rw [e, map_mul, ArtinGaloisProofs.CochainHeckeDifferential.finitePart_finiteAdelicLift]
