import Gln.ArtinConjecture.GaloisFields.Adeles.IntegralFactorisation.LocalConjugation
import Gln.ArtinConjecture.GaloisFields.Adeles.Fubini.FiniteComponents
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GlobalIntegralFactorisation
open ArtinGalois.AutomorphicHeckeAnalysis.AntiInvariantHaarMeasure
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {k : Fld} [NumberField k] [IsCMField k]

theorem rho_add {F' k' : Type} [Field F'] [NumberField F'] [Field k'] [NumberField k'] [Algebra F' k'] {G : Glob F' k'}
    (Q : QL G) (x y : Q.x.K) : rho Q (x + y) = rho Q x + rho Q y := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.AntiInvariantHaarMeasure.rho LocalCorrespondence.Ext.tr
  letI := Q.e.f.toAlgebra
  rw [add_mul, map_add, add_div]

def evH (p : RamanujanSelberg.Pl k) : FiniteAdeleRing (𝓞 k) k →+ p.adicCompletion k where
  toFun x := x p
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sum_ev {α : Type} (s : Finset α) (f : α → FiniteAdeleRing (𝓞 k) k) (p : RamanujanSelberg.Pl k) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := map_sum (evH p) f s

variable {g : GlobalChoices k} (ι : Type) [Fintype ι] (T : Finset (places k).V)

def localCoordinateLift (y : LocalCoordinateSpace₂ g ι T) (a : ι) : FiniteAdeleRing (𝓞 k) k :=
  ∑ v : SplitPlacesIn T, (splitPlaceEmbedding g ι v.1.1 v.2 (y.1 v) a).2 + ∑ v : InertPlacesIn T, (inertPlaceEmbedding g ι v.1.1 v.2 (y.2 v) a).2

theorem localCoordinateLift_mem_antiInvariant (hcl : HasLocalConjugation g) (y : LocalCoordinateSpace₂ g ι T) (a : ι) : localCoordinateLift ι T y a ∈ AntiInvariantFiniteAdeles g :=
  AddSubgroup.add_mem _ (AddSubgroup.sum_mem _ fun v _ => splitPlaceEmbedding_snd_mem_antiInvariant hcl ι _ _ _ a)
    (AddSubgroup.sum_mem _ fun v _ => inertPlaceEmbedding_snd_mem_antiInvariant hcl ι _ _ _ a)

theorem localCoordinateLift_apply_split (hcl : HasLocalConjugation g) (y : LocalCoordinateSpace₂ g ι T) (a : ι) (v0 : SplitPlacesIn T) :
    localCoordinateLift ι T y a (g.Qs v0.1.1 v0.2).w = y.1 v0 a := by
  have hw0 : (g.Qs v0.1.1 v0.2).w = v0.1.1.1 := (g.hs _ _).1
  have hS : ∀ v : SplitPlacesIn T, v ≠ v0 → (splitPlaceEmbedding g ι v.1.1 v.2 (y.1 v) a).2 (g.Qs v0.1.1 v0.2).w = 0 := by
    intro v hv
    have hne : v.1.1 ≠ v0.1.1 := fun e => hv (Subtype.ext (Subtype.ext e))
    obtain ⟨h1, h2, -, -⟩ := placesAbove_ne_of_ne hne
    exact splitPlaceEmbedding_snd_apply_of_ne hcl ι v.1.1 v.2 (y.1 v) a (p := (g.Qs v0.1.1 v0.2).w) (by rw [hw0]; exact h1)
      (by rw [hw0]; exact h2)
  have hI : ∀ v : InertPlacesIn T, (inertPlaceEmbedding g ι v.1.1 v.2 (y.2 v) a).2 (g.Qs v0.1.1 v0.2).w = 0 := by
    intro v
    have hne : v.1.1 ≠ v0.1.1 := fun e => v.2 (by rw [e]; exact v0.2)
    exact inertPlaceEmbedding_snd_apply_of_ne g ι v.1.1 v.2 (y.2 v) a (p := (g.Qs v0.1.1 v0.2).w) (by rw [hw0]; exact (placesAbove_ne_of_ne hne).1)
  show (∑ v : SplitPlacesIn T, (splitPlaceEmbedding g ι v.1.1 v.2 (y.1 v) a).2) (g.Qs v0.1.1 v0.2).w +
    (∑ v : InertPlacesIn T, (inertPlaceEmbedding g ι v.1.1 v.2 (y.2 v) a).2) (g.Qs v0.1.1 v0.2).w = _
  rw [sum_ev, sum_ev, Finset.sum_eq_single v0 (fun v _ hv => hS v hv) (by simp),
    Finset.sum_eq_zero (fun v _ => hI v), add_zero]
  exact splitPlaceEmbedding_snd_apply_self hcl ι _ _ _ a

theorem localCoordinateLift_apply_inert (hcl : HasLocalConjugation g) (y : LocalCoordinateSpace₂ g ι T) (a : ι) (v0 : InertPlacesIn T) :
    localCoordinateLift ι T y a (g.Qi v0.1.1 v0.2).w = (g.Qi v0.1.1 v0.2).δv * (g.Qi v0.1.1 v0.2).e.f (y.2 v0 a) := by
  have hw0 : (g.Qi v0.1.1 v0.2).w = v0.1.1.1 := (g.hi _ _).1
  have hS : ∀ v : SplitPlacesIn T, (splitPlaceEmbedding g ι v.1.1 v.2 (y.1 v) a).2 (g.Qi v0.1.1 v0.2).w = 0 := by
    intro v
    have hne : v.1.1 ≠ v0.1.1 := fun e => v0.2 (by rw [← e]; exact v.2)
    obtain ⟨h1, h2, -, -⟩ := placesAbove_ne_of_ne hne
    exact splitPlaceEmbedding_snd_apply_of_ne hcl ι v.1.1 v.2 (y.1 v) a (p := (g.Qi v0.1.1 v0.2).w) (by rw [hw0]; exact h1)
      (by rw [hw0]; exact h2)
  have hI : ∀ v : InertPlacesIn T, v ≠ v0 → (inertPlaceEmbedding g ι v.1.1 v.2 (y.2 v) a).2 (g.Qi v0.1.1 v0.2).w = 0 := by
    intro v hv
    have hne : v.1.1 ≠ v0.1.1 := fun e => hv (Subtype.ext (Subtype.ext e))
    exact inertPlaceEmbedding_snd_apply_of_ne g ι v.1.1 v.2 (y.2 v) a (p := (g.Qi v0.1.1 v0.2).w) (by rw [hw0]; exact (placesAbove_ne_of_ne hne).1)
  show (∑ v : SplitPlacesIn T, (splitPlaceEmbedding g ι v.1.1 v.2 (y.1 v) a).2) (g.Qi v0.1.1 v0.2).w +
    (∑ v : InertPlacesIn T, (inertPlaceEmbedding g ι v.1.1 v.2 (y.2 v) a).2) (g.Qi v0.1.1 v0.2).w = _
  rw [sum_ev, sum_ev, Finset.sum_eq_zero (fun v _ => hS v),
    Finset.sum_eq_single v0 (fun v _ hv => hI v hv) (by simp), zero_add]
  exact inertPlaceEmbedding_snd_apply_self g ι _ _ _ a

theorem localCoordinateLift_apply_of_notMem (hcl : HasLocalConjugation g) (y : LocalCoordinateSpace₂ g ι T) (a : ι) (v : (places k).V) (hv : v ∉ T) (p : RamanujanSelberg.Pl k)
    (hp : p = v.1 ∨ p = conjOf v.1) : localCoordinateLift ι T y a p = 0 := by
  have hS : ∀ v' : SplitPlacesIn T, (splitPlaceEmbedding g ι v'.1.1 v'.2 (y.1 v') a).2 p = 0 := by
    intro v'
    have hne : v'.1.1 ≠ v := fun e => hv (e ▸ v'.1.2)
    obtain ⟨h1, h2, h3, h4⟩ := placesAbove_ne_of_ne hne
    rcases hp with rfl | rfl
    · exact splitPlaceEmbedding_snd_apply_of_ne hcl ι v'.1.1 v'.2 (y.1 v') a h1 h2
    · exact splitPlaceEmbedding_snd_apply_of_ne hcl ι v'.1.1 v'.2 (y.1 v') a h3 h4
  have hI : ∀ v' : InertPlacesIn T, (inertPlaceEmbedding g ι v'.1.1 v'.2 (y.2 v') a).2 p = 0 := by
    intro v'
    have hne : v'.1.1 ≠ v := fun e => hv (e ▸ v'.1.2)
    obtain ⟨h1, -, h3, -⟩ := placesAbove_ne_of_ne hne
    rcases hp with rfl | rfl
    · exact inertPlaceEmbedding_snd_apply_of_ne g ι v'.1.1 v'.2 (y.2 v') a h1
    · exact inertPlaceEmbedding_snd_apply_of_ne g ι v'.1.1 v'.2 (y.2 v') a h3
  show (∑ v : SplitPlacesIn T, (splitPlaceEmbedding g ι v.1.1 v.2 (y.1 v) a).2) p + (∑ v : InertPlacesIn T, (inertPlaceEmbedding g ι v.1.1 v.2 (y.2 v) a).2) p = 0
  rw [sum_ev, sum_ev, Finset.sum_eq_zero (fun v' _ => hS v'), Finset.sum_eq_zero (fun v' _ => hI v'), add_zero]

def liftE (hcl : HasLocalConjugation g) (y : LocalCoordinateSpace₂ g ι T) : ι → AntiInvariantFiniteAdeles g := fun a => ⟨localCoordinateLift ι T y a, localCoordinateLift_mem_antiInvariant ι T hcl y a⟩

theorem localCoordinates_lift (hcl : HasLocalConjugation g) (y : LocalCoordinateSpace₂ g ι T) : antiInvariantLocalProjection g ι T (liftE ι T hcl y) = y := by
  refine Prod.ext (funext fun v => funext fun a => localCoordinateLift_apply_split ι T hcl y a v) (funext fun v => funext fun a => ?_)
  show rho _ (localCoordinateLift ι T y a (g.Qi v.1.1 v.2).w) = y.2 v a
  rw [localCoordinateLift_apply_inert ι T hcl y a v, rho_emb]

theorem lift_mem_integralOutside (hcl : HasLocalConjugation g) (y : LocalCoordinateSpace₂ g ι T) : liftE ι T hcl y ∈ IntegralOffPoints g ι T := by
  intro v hv a
  show ‖localCoordinateLift ι T y a v.1‖ ≤ 1 ∧ ‖localCoordinateLift ι T y a (conjOf v.1)‖ ≤ 1
  rw [localCoordinateLift_apply_of_notMem ι T hcl y a v hv _ (Or.inl rfl), localCoordinateLift_apply_of_notMem ι T hcl y a v hv _ (Or.inr rfl)]
  exact ⟨by simp, by simp⟩

end ArtinGaloisProofs.GlobalIntegralFactorisation
