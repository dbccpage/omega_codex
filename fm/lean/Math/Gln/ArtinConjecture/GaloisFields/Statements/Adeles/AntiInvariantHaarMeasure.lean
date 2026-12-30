import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.IdentityOrbitFactorization
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.SystemExistencePieces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGalois.AutomorphicHeckeAnalysis.AntiInvariantHaarMeasure
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {k : Fld} [NumberField k] [IsCMField k]

instance finiteAdele_measurableSpace : MeasurableSpace (FiniteAdeleRing (𝓞 k) k) := borel _
instance finiteAdele_borelSpace : BorelSpace (FiniteAdeleRing (𝓞 k) k) := ⟨rfl⟩

def mkA (a : InfiniteAdeleRing k) (b : FiniteAdeleRing (𝓞 k) k) : RamanujanSelberg.Ad k := (a, b)

def AntiInvariantFiniteAdeles (g : GlobalChoices k) : AddSubgroup (FiniteAdeleRing (𝓞 k) k) where
  carrier := {z | g.c (mkA 0 z) = - mkA 0 z}
  add_mem' := by
    intro a b ha hb
    show g.c (mkA 0 (a + b)) = - mkA 0 (a + b)
    have e : mkA (0 : InfiniteAdeleRing k) (a + b) = mkA 0 a + mkA 0 b := Prod.ext (add_zero 0).symm rfl
    rw [e, map_add, ha, hb, neg_add]
  zero_mem' := by
    show g.c (mkA 0 0) = - mkA 0 0
    rw [show mkA (0 : InfiniteAdeleRing k) (0 : FiniteAdeleRing (𝓞 k) k) = 0 from rfl, map_zero, neg_zero]
  neg_mem' := by
    intro a ha
    show g.c (mkA 0 (-a)) = - mkA 0 (-a)
    have e : mkA (0 : InfiniteAdeleRing k) (-a) = - mkA 0 a := Prod.ext neg_zero.symm rfl
    rw [e, map_neg, ha]

def rho {F k' : Type} [Field F] [NumberField F] [Field k'] [NumberField k'] [Algebra F k'] {G : Glob F k'} (Q : QL G)
    (z : Q.x.K) : Q.y.K := Q.e.tr (z * Q.δv⁻¹) / 2

abbrev SplitPlacesIn (T : Finset (places k).V) : Type := {v : T // (places k).split v.1}
abbrev InertPlacesIn (T : Finset (places k).V) : Type := {v : T // ¬ (places k).split v.1}

abbrev LocalCoordinateSpace₂ (g : GlobalChoices k) (ι : Type) (T : Finset (places k).V) : Type :=
  (∀ v : SplitPlacesIn T, ι → (g.Qs v.1.1 v.2).x.K) × (∀ v : InertPlacesIn T, ι → (g.Qi v.1.1 v.2).y.K)

def antiInvariantLocalProjection (g : GlobalChoices k) (ι : Type) (T : Finset (places k).V) (z : ι → AntiInvariantFiniteAdeles g) : LocalCoordinateSpace₂ g ι T :=
  (fun v a => (z a).1 (g.Qs v.1.1 v.2).w, fun v a => rho (g.Qi v.1.1 v.2) ((z a).1 (g.Qi v.1.1 v.2).w))

def IntegralOffPoints (g : GlobalChoices k) (ι : Type) (T : Finset (places k).V) : Set (ι → AntiInvariantFiniteAdeles g) :=
  {z | ∀ v, v ∉ T → ∀ a, ArtinGalois.AutomorphicHeckeAnalysis.Fg.IsIntegralAbovePlace v (mkA 0 (z a).1)}

def everywhereIntegralPoints (g : GlobalChoices k) (ι : Type) : Set (ι → AntiInvariantFiniteAdeles g) := {z | ∀ a (w : RamanujanSelberg.Pl k), ‖(z a).1 w‖ ≤ 1}

def nuS (g : GlobalChoices k) (ι : Type) [Fintype ι] (v : (places k).V) (h : (places k).split v) : Measure (ι → (g.Qs v h).x.K) :=
  ((Measure.pi fun _ : ι => (g.Qs v h).D.dx) {y | ∀ a, ‖y a‖ ≤ 1}).toNNReal⁻¹ • Measure.pi fun _ => (g.Qs v h).D.dx
def nuI (g : GlobalChoices k) (ι : Type) [Fintype ι] (v : (places k).V) (h : ¬ (places k).split v) : Measure (ι → (g.Qi v h).y.K) :=
  ((Measure.pi fun _ : ι => (g.Qi v h).Dy.dx) {b | ∀ a, ‖(g.Qi v h).δv * (g.Qi v h).e.f (b a)‖ ≤ 1}).toNNReal⁻¹ •
    Measure.pi fun _ => (g.Qi v h).Dy.dx

def amCo (g : GlobalChoices k) (ι : Type) (b : ι → AntiInvariantAdeles g.c) : (ι → InfinitePlace k → ℝ) × (ι → FiniteAdeleRing (𝓞 k) k) :=
  (fun a w => (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
    ((b a).1.1 w)).im, fun a => (b a).1.2)

def AmHaarT : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Fg.ConjLoc → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (ι : Type) [Fintype ι]
  (ν : Measure (ι → AntiInvariantFiniteAdeles g)), ν.IsAddHaarMeasure → ν (everywhereIntegralPoints g ι) = 1 → ∀ T : Finset (places k).V,
    Measurable (antiInvariantLocalProjection g ι T) ∧ (ν.restrict (IntegralOffPoints g ι T)).map (antiInvariantLocalProjection g ι T) =
      (Measure.pi fun v : SplitPlacesIn T => nuS g ι v.1.1 v.2).prod (Measure.pi fun v : InertPlacesIn T => nuI g ι v.1.1 v.2)

def AmInfFin : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Fg.ConjLoc → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (ι : Type)
  [Fintype ι] (ν : Measure (ι → AntiInvariantFiniteAdeles g)), ν.IsAddHaarMeasure → ∃ κ : ENNReal, κ ≠ 0 ∧ κ ≠ ⊤ ∧
    MeasurableEmbedding (amCo g ι) ∧
    (Measure.pi fun _ => g.μm).map (amCo g ι) = κ • (volume.prod (ν.map fun z a => (z a).1))

def IntegralPointsCompactNhds : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Fg.ConjLoc → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (ι : Type)
  [Fintype ι], IsCompact (everywhereIntegralPoints g ι) ∧ (interior (everywhereIntegralPoints g ι)).Nonempty

end ArtinGalois.AutomorphicHeckeAnalysis.AntiInvariantHaarMeasure
