import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Tails
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part01

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit
open IntermediateField ProPGrothendieck.MotivicMarkedExtensions.T1

section
variable {p : ℕ} [Fact p.Prime] (X : Fr p) (N : Subfield X.T.KK) {O : Subgroup X.P}
  (θ : O →* ℂ_[p])

structure KummerForm (k : ℕ) where
  L : Subfield X.T.KK
  y : X.T.KK
  ζ : X.T.KK
  d : O
  le : N ≤ L
  finite : ∃ B, L = padicSubfield p B
  mem_iff : ∀ u, u ∈ O ↔ ∀ a ∈ L, X.T.af u a = a
  ne_zero : y ≠ 0
  pow_mem : y ^ k ∈ L
  root_mem : ζ ∈ L
  root : IsPrimitiveRoot ζ k
  deck : X.T.af d y = ζ * y
  generator : IsPrimitiveRoot (θ d) k
  eq_one_iff : ∀ u : O, θ u = 1 ↔ X.T.af u y = y

variable {X N θ} in
def KummerForm.curve {k : ℕ} (F : KummerForm X N θ k) : IntermediateField (PadicAlgCl p) X.T.KK :=
  adjoin _ (insert F.y F.L)

def HasWildTails : Prop :=
  ∃ (m : ℕ) (F : KummerForm X N θ (p ^ (m + 1))),
    ProPGrothendieck.CurveTowers.M.HasConjugateTails (inertialOver p F.L) F.curve (X.T.af F.d) m (O.index * (2 * X.g - 2))

def HasTails : Prop :=
  ∃ (k : ℕ) (F : KummerForm X N θ k),
    Tails (inertialOver p F.L) F.curve (X.T.af F.d) k (O.index * (2 * X.g - 2))

variable {X} in
structure IsTame {C : Type} [Monoid C] (χ : X.P →* C) : Prop where
  isOpen_ker : IsOpen (χ.ker : Set X.P)
  exists_pow_eq_one : ∃ f, ¬ p ∣ f ∧ ∀ u, χ u ^ f = 1

structure IsGoodForm : Prop where
  descends : ∀ (χ : X.P →* PadicAlgCl p) (L : Subfield X.T.KK) (f : ℕ), IsTame χ → N ≤ L → ¬ p ∣ f →
    (∀ u, (∀ a ∈ L, X.T.af u a = a) → χ u ^ f = 1) →
    ∃ t ≠ 0, (∀ u, X.T.af u t = χ u • t) ∧ ∀ γ ∈ inertialOver p L, γ (t ^ f) = t ^ f
  splits : ∀ U : ValuationSubring X.T.KK, (∀ c : PadicAlgCl p, algebraMap _ _ c ∈ U ↔ ‖c‖ ≤ 1) →
    (∀ γ ∈ inertialOver p N, ∃ u, ∀ z, γ z ∈ U ↔ X.T.af u z ∈ U) ∨
    ∀ χ : X.P →* PadicAlgCl p, IsTame χ →
      ∃ z, (∀ u, X.T.af u z = χ u • z) ∧ U.valuation (z - 1) < 1

end

def GoodForms : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Fr p), ∃ T : Finset X.T.KK, (∀ a ∈ T, ∀ u, X.T.af u a = a) ∧
    ∀ N, X.IsModelOverPadicField N → (∀ a ∈ T, a ∈ N) → IsGoodForm X N

def Twisting : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Fr p) (N : Subfield X.T.KK) (O : OpenSubgroup X.P)
    (ψ : O.toSubgroup →* ℂ_[p]) (η : X.P →* ℂ_[p]), X.IsModelOverPadicField N → IsGoodForm X N → IsTame η →
    HasWildTails X N ψ → HasTails X N (η.comp O.toSubgroup.subtype * ψ)

def BallOfCircle : Prop :=
  B.ForallTowerAutomorphismLayerData fun p _ X ζ N Φ c H => ∀ M u, 2 * X.g - 2 = M * p ^ u → B.Mb' X ζ N Φ c H M →
    ∃ H₀ : OpenSubgroup X.P, (∀ d ∈ H₀, c d ∈ H₀) ∧
      ∀ A : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] A → Normal ℚ_[p] A →
        ∃ O : OpenSubgroup X.P, B.ProPQuotientKernel p H₀.toSubgroup.normalCore ≤ O ∧
          B.IsBallOfFixedClasses X c O.toSubgroup fun ψ => B.HasTailsUnderMaps X Φ ψ (O.toSubgroup.index * (2 * X.g - 2))
            (B.InertialCentralizingMaps X N (B.ProPQuotientKernel p H₀.toSubgroup.normalCore) A)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit
