import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
def TailsWithCoordinateIn {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (Γ : Set (RingAut F)) (B C : IntermediateField (Qb p) F) (d : RingAut F) (m n : ℕ) : Prop := ∃ r ∈ B ⊓ C, ∃ w ∈ C, ∃ U : ValuationSubring F,
  (∀ c : Qb p, (algebraMap _ F c ∈ U ↔ ‖c‖ ≤ 1) ∧ (‖c‖ ≤ 1 → U.valuation (r - algebraMap _ F c) = 1)) ∧ w ∈ U ∧ U.valuation (w ^ p - w - r ^ 2) < 1 ∧ d r = r ∧ U.valuation ((d ^ p ^ m) w - w - 1) < 1 ∧
  (∀ a ∈ C, a ∈ U → (d ^ p ^ m) a ∈ U ∧ ∀ A, A = Subring.closure ({r, w} ∪ algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1}) → ∃ b ∈ A, ∃ b' ∈ A, U.valuation b = 1 ∧ U.valuation (a * b - b') < 1) ∧
  ∃ γ : Fin n → Γ, ∀ i k, i ≠ k → ∃ σ ∈ Γ, ∃ a : Fin n → ℕ, ¬ a i ≡ a k [MOD p ^ (m + 1)] ∧ ∀ s, ∀ z ∈ C, z ∈ U → U.valuation ((d ^ a s * (γ s * σ * (γ s).1⁻¹)) z - z) < 1
def TM : Prop := AW fun p _ Y T v D ζ O => ∀ N (B : IntermediateField (Qb p) T.KK) (l : O →* Multiplicative ℤ_[p]), B ≤ fx _ T.af O → (HasLocalZeroOrbit T v D ζ l N B fun a b => l a ≠ l b) → ∀ᶠ m in atTop, ∀ y, Km T ζ l m y →
  ∃ (d : O) (k : ℕ), IsPrimitiveRoot (ζ m ^ (l d).toAdd.appr m) (p ^ (k + 1)) ∧ TailsWithCoordinateIn N B (B⟮y⟯.restrictScalars (Qb p)) (T.af d) k (Y.nn O)
def OfT : Prop := (LocalDiscPointsLemma → LocalSheetsOfOneRadius → LocalPoleRemovalLemma → LocalKummerRootsExist → LocalDiscEquivariance → TM) ∧ (K.SmoothLayersFormModPower → B.GenusOneLocalTowerLemma → LocalDiscAuxiliaryLemma → TM → B.B3) ∧ (U.SurfaceWordLemma → A.P.ClassesWithTwoPoles → B.LeadingTermExists → B.GenusOneConnectingLemma → T.GenusOneOrbitLemma)
end ProPGrothendieck.CurveTowers.T.L
