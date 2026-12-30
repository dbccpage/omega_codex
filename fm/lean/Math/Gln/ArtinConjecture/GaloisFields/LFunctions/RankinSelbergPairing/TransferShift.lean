import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.Comparison
set_option autoImplicit false
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.PW
open DworkFamily.St ArtinGalois.FieldTowers

def BrT : Prop := ∀ (F : Type) [Field F] [NumberField F] (a a' b b' : ArtinGalois.Pair.Dat F) (ϑ : ℝ), 0 < ϑ →
  ArtinGalois.Pair.Bd ϑ a → ArtinGalois.Pair.Bd ϑ a' → ArtinGalois.Pair.Bd ϑ b → ArtinGalois.Pair.Bd ϑ b' → ArtinGalois.Pair.Conv a → ArtinGalois.Pair.Conv a' → ArtinGalois.Pair.EqAtAlmostAllPlaces a b → ArtinGalois.Pair.EqAtAlmostAllPlaces a' b' →
  ((∃ G, ArtinGalois.Pair.Cont a a' G) → ∃ G, ArtinGalois.Pair.Cont b b' G) ∧
  ∀ G G', ArtinGalois.Pair.Cont a a' G → ArtinGalois.Pair.Cont b b' G' → ∀ t : ℝ,
    meromorphicOrderAt G (t * I) = meromorphicOrderAt G' (t * I)

def BrS : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : ArtinGalois.Pair.Dat F) (t : ℝ) (G : ℂ → ℂ),
  ArtinGalois.Pair.Cont a b G ↔ ArtinGalois.Pair.Cont a (fun v m => b v m * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t * I) * m)) (fun z => G (z - t * I))

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

def inducedTwistDatum (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) : ArtinGalois.Pair.Dat k := fun w m => if w ∈ T.Sig then 0 else T.φd w m
def rootD (f : RamanujanSelberg.Form k) : ArtinGalois.Pair.Dat k := fun w m => ((roots f w).map (· ^ m)).sum

def PairingContinuationsAgree : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k →
  (∀ G, ArtinGalois.HankelTransformContinuation.Cont (base T).φ (base T).φ G ↔ ArtinGalois.Pair.Cont (inducedTwistDatum T) (inducedTwistDatum T) G) ∧
  ∀ (π : (base T).Form) G, ArtinGalois.HankelTransformContinuation.Cont (base T).φ ((base T).dat π) G ↔ ArtinGalois.Pair.Cont (inducedTwistDatum T) (rootD π.out.1) G

def BrN : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k →
  (∃ ϑ : ℝ, 0 < ϑ ∧ ArtinGalois.Pair.Bd ϑ (inducedTwistDatum T) ∧ ArtinGalois.Pair.Bd ϑ T.φd) ∧ ArtinGalois.Pair.Conv (inducedTwistDatum T) ∧
  (∀ π : (base T).Form, ∃ ϑ : ℝ, 0 < ϑ ∧ ArtinGalois.Pair.Bd ϑ (rootD π.out.1) ∧ ArtinGalois.Pair.Bd ϑ (ArtinGalois.Pair.cuspFormDatum π.out.1) ∧
    ArtinGalois.Pair.Conv (rootD π.out.1)) ∧
  (∀ f : RamanujanSelberg.Form k, ArtinGalois.Aut.Sph f.φ → ∃ ϑ : ℝ, 0 < ϑ ∧ ArtinGalois.Pair.Bd ϑ (ArtinGalois.Pair.cuspFormDatum f) ∧ ArtinGalois.Pair.Conv (ArtinGalois.Pair.cuspFormDatum f)) ∧
  ∀ f : RamanujanSelberg.Form k, ArtinGalois.Aut.Sph f.φ → ∃ (π : (base T).Form) (t : ℝ),
    ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum f) (fun w m => rootD π.out.1 w m * ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (-(t * I) * m))

def Bridge102J : Prop := BrT → BrS → PairingContinuationsAgree → BrN → Bridge102
end ArtinGalois.PW
