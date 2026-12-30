import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.Steps
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.InducedConverseTheorem
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.InducedDatumApproximation ArtinGalois.FieldTowers
open DworkFamily.St (Fld)
def ip {F : Type} [Field F] [NumberField F] (a a' : Dat F) : ℂ :=
  limUnder (hyperfilter ℕ : Filter ℕ) fun n => Z a a' (1 / ((n : ℂ) + 2)) / (Real.log ((n : ℝ) + 2) : ℂ)
def inductionAlongInclusion {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) (b : Dat K) : Dat F := letI := ArtinGalois.alg h; ind F b
def UnrOver {F : Type} [Field F] [NumberField F] (l : ℕ) (f : RamanujanSelberg.Form F) : Prop :=
  ∀ w : RamanujanSelberg.Pl F, (l : 𝓞 F) ∈ w.asIdeal → Unr w f.φ
def Marker {F : Type} [Field F] [NumberField F] (l : ℕ) (η : RamanujanSelberg.Form F) : Prop :=
  FinChar η ∧ EqAtAlmostAllPlaces (cuspFormDatum η ^ 2) 1 ∧ ∃! w : RamanujanSelberg.Pl F, (l : 𝓞 F) ∈ w.asIdeal ∧ ¬ Unr w η.φ
def Gen (k' L K' : Fld) [NumberField K'] (l : ℕ) (y : Dat K') : Prop := ∃ (M : Fld) (_ : NumberField M) (h : K' ≤ M)
  (B : RamanujanSelberg.Form M), ALayer k' L M ∧ Sph B.φ ∧ UnrOver l B ∧ y = inductionAlongInclusion h (cuspFormDatum B)
def InGeneratorSpanClosure (k' L K' : Fld) [NumberField K'] (l : ℕ) (x : Dat K') : Prop := ∀ ε : ℝ, 0 < ε →
  ∃ (r : ℕ) (c : Fin r → ℂ) (y : Fin r → Dat K'), (∀ i, Gen k' L K' l (y i)) ∧
    ‖ip (x - ∑ i, c i • y i) (x - ∑ i, c i • y i)‖ < ε
def Full (k' L K' : Fld) [NumberField L] [NumberField K'] : Prop := ∀ l : ℕ, l.Prime → SplitsCompletely l L →
  ∀ B : RamanujanSelberg.Form K', Sph B.φ → UnrOver l B → InGeneratorSpanClosure k' L K' l (cuspFormDatum B)
structure Ctx (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField L] [NumberField K] : Prop where
  set : Setting k k' L K
  gal : letI := ArtinGalois.alg ((set.le1.trans set.le2).trans set.le3); IsGalois k L
  pp : ∀ (K' : Fld) [NumberField K'] (h : k ≤ K'), K' = K ∨ ALayer k' L K' → letI := ArtinGalois.alg h; PP k K'
def AllK (P : ∀ (k k' L K' : Fld) [NumberField k] [NumberField L] [NumberField K'], k ≤ K' → Prop) : Prop :=
  ∀ (k k' L K K' : Fld) [NumberField k] [IsCMField k] [NumberField L] [NumberField K] [NumberField K'] (h : k ≤ K'),
    Ctx k k' L K → K' = K ∨ ALayer k' L K' → P k k' L K' h
def S1 : Prop := AllK fun _ k' L K' _ _ _ h => ∀ (l : ℕ) (η : RamanujanSelberg.Form K') (y y' : Dat K'), l.Prime → SplitsCompletely l L →
  Marker l η → Gen k' L K' l y → Gen k' L K' l y' → ip (inductionAlongInclusion h (cuspFormDatum η * y)) (inductionAlongInclusion h (cuspFormDatum η * y')) = ip y y'
def S1' : Prop := AllK fun k k' L K' _ _ _ h => Full k' L K' → ∀ (l : ℕ) (η B : RamanujanSelberg.Form K'), l.Prime → SplitsCompletely l L →
  Marker l η → Sph B.φ → UnrOver l B → ∃ π : RamanujanSelberg.Form k, Sph π.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum π) (inductionAlongInclusion h (cuspFormDatum η * cuspFormDatum B))
def S2 : Prop := AllK fun k k' L K' _ _ _ h => Full k' L K' → ∀ π : RamanujanSelberg.Form k, Sph π.φ → letI := ArtinGalois.alg h
  ∃ S : RamanujanSelberg.RealIsobaricSum K', WeakBC π S ∧ (AllL fun _ _ r => ∀ (φ : Fam k) (θ X : Fam K'), OfForm r π φ → Par.Res φ θ → OfSum r S X → InfEq X θ) ∧
    ∀ (w : RamanujanSelberg.Pl K') a, RamanujanSelberg.Sat (w.under (𝓞 k)) π.φ a →
    ∃ S' : RamanujanSelberg.RealIsobaricSum K', IsSum S' ∧ EqAtAlmostAllPlaces (isobaricSumDatum S') (isobaricSumDatum S) ∧ S'.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 k)))
def S3 : Prop := AllK fun _ k' L K' _ _ _ _ => Full k' L K'
def S4 : Prop := AllK fun k _ _ K' _ _ _ h => ∀ B : RamanujanSelberg.Form K', Sph B.φ → letI := ArtinGalois.alg h; ∃ S : RamanujanSelberg.RealIsobaricSum k, WeakInd B S
end ArtinGalois.InducedConverseTheorem
