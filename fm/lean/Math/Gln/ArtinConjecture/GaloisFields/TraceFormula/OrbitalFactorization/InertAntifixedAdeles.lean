import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.FactorizationMeasure
import Gln.ArtinConjecture.GaloisFields.Adeles.Characters.PlacesAbove
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.AdelicRingHomUniqueness
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertOrbitCoordinates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace

variable {k : Fld} [NumberField k] [IsCMField k]

theorem mem_Am (g : GlobalChoices k) (x : RamanujanSelberg.Ad k) : x ∈ AntiInvariantAdeles g.c ↔ g.c x = -x := by
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem x hx => exact hx
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, neg_add]
    | neg x _ hx => rw [map_neg, hx]
  · intro h; exact AddSubgroup.subset_closure h

theorem closed_Am (g : GlobalChoices k) : IsClosed ((AntiInvariantAdeles g.c : AddSubgroup (RamanujanSelberg.Ad k)) : Set (RamanujanSelberg.Ad k)) := by
  have : ((AntiInvariantAdeles g.c : AddSubgroup (RamanujanSelberg.Ad k)) : Set (RamanujanSelberg.Ad k)) = {x | g.c x = -x} := Set.ext fun x => mem_Am g x
  rw [this]; exact isClosed_eq g.hc.1 continuous_neg

instance lcAm (g : GlobalChoices k) : LocallyCompactSpace (AntiInvariantAdeles g.c) :=
  (closed_Am g).isClosedEmbedding_subtypeVal.locallyCompactSpace
instance scAm (g : GlobalChoices k) : SecondCountableTopology (AntiInvariantAdeles g.c) :=
  inferInstanceAs (SecondCountableTopology ((AntiInvariantAdeles g.c : AddSubgroup (RamanujanSelberg.Ad k)) : Set (RamanujanSelberg.Ad k)))

def sgH (w : RamanujanSelberg.Pl k) : w.adicCompletion k →+ RamanujanSelberg.Ad k where
  toFun := ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w
  map_zero' := Prod.ext rfl (RestrictedProduct.single_zero _ _)
  map_add' a b := Prod.ext (add_zero 0).symm (RestrictedProduct.single_add _ _ _ _)

theorem singleAdeleHom_apply (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : sgH w y = ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w y := rfl
theorem singleAdeleHom_fst (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : (sgH w y).1 = 0 := rfl
theorem singleAdeleHom_snd_same (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : (sgH w y).2 w = y := ArtinGaloisProofs.LocalCharactersAbovePlace.placeSingle_same w y
theorem singleAdeleHom_snd_of_ne {w u : RamanujanSelberg.Pl k} (hu : u ≠ w) (y : w.adicCompletion k) : (sgH w y).2 u = 0 :=
  ArtinGaloisProofs.LocalCharactersAbovePlace.placeSingle_of_ne hu y

theorem continuous_singleAdeleHom (w : RamanujanSelberg.Pl k) : Continuous (sgH w) := by
  have e : (sgH w : w.adicCompletion k → RamanujanSelberg.Ad k) =
      fun y => ((0 : InfiniteAdeleRing k), ArtinGaloisProofs.FactorPermutationIntertwines.singleTerm₂ (R := 𝓞 k) (K := k) w y) := by
    funext y; rfl
  rw [e]; exact continuous_const.prodMk (ArtinGaloisProofs.FactorPermutationIntertwines.continuous_adeleSingle w)

def adeleComponentAddHom (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Ad k →+ w.adicCompletion k where
  toFun x := x.2 w
  map_zero' := rfl
  map_add' _ _ := rfl

theorem continuous_evalFinitePlace (w : RamanujanSelberg.Pl k) : Continuous (adeleComponentAddHom w) := (AutomorphicRepresentationsGL.ev_cont w).comp continuous_snd

section loc
variable (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v)

theorem conj_w : conjOf (g.Qi v h).w = (g.Qi v h).w := by
  rw [(g.hi v h).1]; by_contra hc; exact h hc

theorem sig_ext (a : k) : (g.Qi v h).σ (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a) := by
  rw [(g.Qi v h).ext, g.hG]

theorem conj_singleAdeleHom (t : (g.Qi v h).x.K) : g.c (sgH (g.Qi v h).w t) = sgH (g.Qi v h).w ((g.Qi v h).σ t) :=
  ArtinGaloisProofs.LocalCharactersAbovePlace.c_one g.c g.hc _ _ (conj_w g v h) (conj_w g v h) (g.Qi v h).σ (g.Qi v h).cont (sig_ext g v h) t

theorem c_w (x : RamanujanSelberg.Ad k) : (g.c x).2 (g.Qi v h).w = (g.Qi v h).σ (x.2 (g.Qi v h).w) := by
  have hc := g.hc
  have key : ∀ y : FiniteAdeleRing (𝓞 k) k, ArtinGaloisProofs.a12_conj.sig g.c y (g.Qi v h).w = (g.Qi v h).σ (y (g.Qi v h).w) :=
    fun y => congrFun
    (AutomorphicRepresentationsGL.strongApproximation_finiteAdeles.equalizer (f := algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k))
      (g := fun y : FiniteAdeleRing (𝓞 k) k => ArtinGaloisProofs.a12_conj.sig g.c y (g.Qi v h).w)
      (h := fun y : FiniteAdeleRing (𝓞 k) k => (g.Qi v h).σ (y (g.Qi v h).w))
      ((AutomorphicRepresentationsGL.ev_cont (g.Qi v h).w).comp (ArtinGaloisProofs.a12_conj.sig_cont g.c hc)) ((g.Qi v h).cont.comp (AutomorphicRepresentationsGL.ev_cont (g.Qi v h).w))
      (funext fun a => by
        simp only [Function.comp]
        rw [ArtinGaloisProofs.a12_conj.sig_alg g.c hc]
        exact (sig_ext g v h a).symm)) y
  rw [ArtinGaloisProofs.a12_conj.c_eq g.c hc x]
  have e2 : (ArtinGaloisProofs.a12_conj.inI (ArtinGaloisProofs.a12_conj.tau g.c x.1) + ArtinGaloisProofs.a12_conj.inF (ArtinGaloisProofs.a12_conj.sig g.c x.2)).2 =
      ArtinGaloisProofs.a12_conj.sig g.c x.2 := by
    show (0 : FiniteAdeleRing (𝓞 k) k) + _ = _
    exact zero_add _
  rw [e2]; exact key x.2

theorem δv_ne : (g.Qi v h).δv ≠ 0 := by
  unfold ArtinGalois.EllipticWhittakerLocal.QL.δv; exact (map_ne_zero _).2 g.G.δne

theorem sig_δ : (g.Qi v h).σ (g.Qi v h).δv = -(g.Qi v h).δv := by
  unfold ArtinGalois.EllipticWhittakerLocal.QL.δv; rw [(g.Qi v h).ext, g.G.δσ, map_neg]

theorem sig_t (y : (g.Qi v h).y.K) :
    (g.Qi v h).σ ((g.Qi v h).δv * (g.Qi v h).e.f y) = -((g.Qi v h).δv * (g.Qi v h).e.f y) := by
  rw [map_mul, ((g.Qi v h).fix _).2 ⟨y, rfl⟩, sig_δ, neg_mul]

def tH : (g.Qi v h).y.K →+ AntiInvariantAdeles g.c :=
  AddMonoidHom.codRestrict ((sgH (g.Qi v h).w).comp
    ((AddMonoidHom.mulLeft (g.Qi v h).δv).comp (g.Qi v h).e.f.toAddMonoidHom)) (AntiInvariantAdeles g.c) (fun y => by
      rw [mem_Am]
      show g.c (sgH (g.Qi v h).w ((g.Qi v h).δv * (g.Qi v h).e.f y)) = -sgH (g.Qi v h).w ((g.Qi v h).δv * (g.Qi v h).e.f y)
      rw [conj_singleAdeleHom, sig_t, map_neg])

theorem tH_val (y : (g.Qi v h).y.K) : ((tH g v h y : AntiInvariantAdeles g.c) : RamanujanSelberg.Ad k) = sgH (g.Qi v h).w ((g.Qi v h).δv * (g.Qi v h).e.f y) := rfl

theorem cont_tH : Continuous (tH g v h) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_singleAdeleHom _).comp (continuous_const.mul (g.Qi v h).e.cont)

theorem am_w (x : AntiInvariantAdeles g.c) : ∃ y : (g.Qi v h).y.K, (g.Qi v h).δv * (g.Qi v h).e.f y = (x : RamanujanSelberg.Ad k).2 (g.Qi v h).w := by
  set t := (x : RamanujanSelberg.Ad k).2 (g.Qi v h).w with ht
  have h1 : (g.Qi v h).σ t = -t := by
    rw [ht, ← c_w g v h, (mem_Am g _).1 x.2]; rfl
  have h2 : (g.Qi v h).σ ((g.Qi v h).δv⁻¹ * t) = (g.Qi v h).δv⁻¹ * t := by
    rw [map_mul, map_inv₀, sig_δ, h1, inv_neg, neg_mul_neg]
  obtain ⟨y, hy⟩ := ((g.Qi v h).fix _).1 h2
  refine ⟨y, ?_⟩
  rw [hy, ← mul_assoc, mul_inv_cancel₀ (δv_ne g v h), one_mul]

end loc
end ArtinGaloisProofs.InertOrbitCoordinates
