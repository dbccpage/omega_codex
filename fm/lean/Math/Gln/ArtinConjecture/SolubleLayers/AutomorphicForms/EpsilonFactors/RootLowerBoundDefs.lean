import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.ContinuationRootBounds
namespace ArtinSoluble.X.L7
open NumberField ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW
def RootLoR : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (R : ℕ) (π : (base T).Form), (base T).rank π ≤ R →
  ∀ (w : RamanujanSelberg.Pl k), ∀ α ∈ roots π.out.1 w, α ≠ 0 → (RamanujanSelberg.q w : ℝ) ^ (-(R : ℝ)) ≤ ‖α‖
end ArtinSoluble.X.L7
