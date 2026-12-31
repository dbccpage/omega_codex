import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.Statement
import Gln.ArtinConjecture.GaloisFields.Families.CyclicAction.ActionOnPlaces02
import Gln.ArtinConjecture.GaloisFields.Families.DatumTransport.LocalNormContinuity
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BaseChangeMap.PlacesBelow
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceTorsor
open ArtinGalois.Fam ArtinGaloisProofs.rk_cyc
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal)
open LocalCorrespondence (lf)

section general
variable {K : Type} [Field K] [NumberField K]

theorem cmap_cmap_eq_of_leftInverse (g h : K ≃+* K) (v v' : HeightOneSpectrum (𝓞 K))
    (hv : ∀ x, v'.valuation K (g x) = v.valuation K x) (hv' : ∀ x, v.valuation K (h x) = v'.valuation K x)
    (hhg : ∀ x, h (g x) = x) (y : v.adicCompletion K) : adicCompletionMap h v' v hv' (adicCompletionMap g v v' hv y) = y := by
  have := (HeightOneSpectrum.denseRange_algebraMap (K := K) v).equalizer
    ((continuous_adicCompletionMap h v' v hv').comp (continuous_adicCompletionMap g v v' hv)) continuous_id
    (funext fun x => by simp only [Function.comp_apply, id, cmap_algebraMap, hhg])
  exact congrFun this y

def ceq (g : K ≃+* K) (v v' : HeightOneSpectrum (𝓞 K)) (hv : ∀ x, v'.valuation K (g x) = v.valuation K x) :
    v.adicCompletion K ≃+* v'.adicCompletion K :=
  have hv' : ∀ x, v.valuation K (g.symm x) = v'.valuation K x := fun x => by
    rw [← hv (g.symm x), RingEquiv.apply_symm_apply]
  RingEquiv.ofRingHom (adicCompletionMap g v v' hv) (adicCompletionMap g.symm v' v hv')
    (RingHom.ext fun y => cmap_cmap_eq_of_leftInverse g.symm g v' v hv' hv (fun x => g.apply_symm_apply x) y)
    (RingHom.ext fun y => cmap_cmap_eq_of_leftInverse g g.symm v v' hv hv' (fun x => g.symm_apply_apply x) y)

theorem norm_transport {k a b : Type} [Field k] [Field a] [Field b] (i : k →+* a) (j : k →+* b) (φ : a ≃+* b)
    (h : ∀ t, φ (i t) = j t) (y : a) :
    @Algebra.norm k b _ _ j.toAlgebra (φ y) = @Algebra.norm k a _ _ i.toAlgebra y := by
  letI := i.toAlgebra
  letI := j.toAlgebra
  exact Algebra.norm_eq_of_algEquiv (AlgEquiv.ofRingEquiv (f := φ) h) y

end general

theorem norm_cmap_eq_norm {A A' : Fld} [NumberField A] [NumberField A'] (hA : A ≤ A') (g : A' ≃+* A')
    (hg : ∀ a : A, g (IntermediateField.inclusion hA a) = IntermediateField.inclusion hA a)
    {v0 : RamanujanSelberg.Pl A} (v v' : RamanujanSelberg.Pl A') (hv : ∀ x, v'.valuation A' (g x) = v.valuation A' x)
    (e : LocalCorrespondence.Ext (lf v0) (lf v)) (e' : LocalCorrespondence.Ext (lf v0) (lf v')) (he : EOv hA e) (he' : EOv hA e')
    (y : v.adicCompletion A') : e'.nm (adicCompletionMap g v v' hv y) = e.nm y := by
  letI : Algebra A A' := (IntermediateField.inclusion hA).toRingHom.toAlgebra
  have h1 : e.Over := he
  have h2 : e'.Over := he'
  have key := (HeightOneSpectrum.denseRange_algebraMap (K := A) v0).equalizer
    ((continuous_adicCompletionMap g v v' hv).comp e.cont) e'.cont
    (funext fun a => by
      show adicCompletionMap g v v' hv (e.f _) = e'.f _
      rw [show e.f (algebraMap A (v0.adicCompletion A) a) = _ from h1 a,
        show e'.f (algebraMap A (v0.adicCompletion A) a) = _ from h2 a]
      exact (cmap_algebraMap g v v' hv _).trans (congrArg _ (hg a)))
  rw [ArtinGaloisProofs.rks_nu.localNorm_eq_algebraNorm, ArtinGaloisProofs.rks_nu.localNorm_eq_algebraNorm]
  exact norm_transport e.f e'.f (ceq g v v' hv) (fun t => by exact congrFun key t) y

end ArtinGaloisProofs.SplitPlaceTorsor

theorem ArtinGalois.Fam.WeightGaloisAction.pNorm_holds : ArtinGalois.Fam.WeightGaloisAction.NormInvariantUnderConjugation := by
  unfold ArtinGalois.Fam.WeightGaloisAction.NormInvariantUnderConjugation
  intro _ B D D' L γ hγ h1 h2 v v' x x' u u' hmv hx hu hu'
  obtain ⟨v0, hv0, hov⟩ := (L.hP v.1).1 v.2
  let g := ArtinGaloisProofs.rk_cyc.restrictToStableField D'.F γ h1 h2
  let gO := NumberField.RingOfIntegers.mapRingEquiv g
  have hgO : ∀ z : NumberField.RingOfIntegers D'.F, ((gO z : D'.F) : DworkFamily.St.Qb) = γ ((z : D'.F) : DworkFamily.St.Qb) :=
    fun z => rfl
  have hpl := ArtinGaloisProofs.rk_cyc.eq_plMap_of_moves_place γ D'.F gO hgO v.1 v'.1 hmv
  have hov' : ArtinGalois.Fam.PlaceLiesAbove v'.1 v0 := by
    rw [hpl]
    exact ArtinGaloisProofs.rk_cyc.liesOver_plMap γ D.F D'.F gO hgO (fun y hy => CharactersWithLocalConditions.mem_Gal.1 hγ y hy) v.1 v0 hov
  have hv : ∀ z, v'.1.valuation D'.F (g z) = v.1.valuation D'.F z :=
    ArtinGaloisProofs.rk_cyc.val_map g v.1 v'.1 (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hpl)
  obtain ⟨e, he⟩ := ArtinGaloisProofs.F8R_T.ext_exists L.hF v0 v.1 hov
  obtain ⟨e', he'⟩ := ArtinGaloisProofs.F8R_T.ext_exists L.hF v0 v'.1 hov'
  have hfix : ∀ a : D.F, g (IntermediateField.inclusion L.hF a) = IntermediateField.inclusion L.hF a :=
    fun a => Subtype.ext (CharactersWithLocalConditions.mem_Gal.1 hγ (a : DworkFamily.St.Qb) a.2)
  have hgx : g x = x' := Subtype.ext hx.symm
  have hnm := ArtinGaloisProofs.SplitPlaceTorsor.norm_cmap_eq_norm L.hF g hfix v.1 v'.1 hv e e' he he'
    ((u : v.1.adicCompletionIntegers D'.F) : v.1.adicCompletion D'.F)
  rw [hu, ArtinGaloisProofs.rk_cyc.cmap_algebraMap, hgx, ← hu', ← hu] at hnm
  rw [L.νW v ⟨v0, hv0⟩ e he u (Units.map (ArtinGaloisProofs.rks_nu.nmI e) u) rfl,
    L.νW v' ⟨v0, hv0⟩ e' he' u' (Units.map (ArtinGaloisProofs.rks_nu.nmI e) u) hnm]
