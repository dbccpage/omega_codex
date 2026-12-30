import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Presentation
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.LimitKatzMeasure

noncomputable section
namespace ArtinSoluble.C.Typ
open Z Filter
variable {p : ℕ} [Fact p.Prime] {B : Base p} (t : Typ B) (K : LimitField p) (T : Set (Place p))

def Over : Prop := ∀ g ∈ K, toAbsoluteGalois p g ∈ t.k

variable {K} in
def Cond {X : Type} (N : ℕ) (f : K.toSubgroup → X) : Prop :=
  ∀ w ∈ above p t.mixed, ∀ g i : K.toSubgroup, ↑i ∈ w.I → f (g * i ^ N) = f g

structure IsZero (Θ : (K.toSubgroup → Ultra ℂ_[p]) →ₗ[Ultra ℂ_[p]] Ultra ℂ_[p]) : Prop where
  bound : ∀ N > 0, ∃ C : ℝ, ∀ f, IsLimFn T f → t.Cond N f → ∀ r : ℝ, (∀ g, ‖f g‖ ≤ r) → ‖Θ f‖ ≤ C * r
  val : ∀ (χ : K.toSubgroup →* ℂ_[p]) (G : ℕ → Subgroup GQ) S (χ' : ℕ → GQ → ℂ_[p]), IsFinChar T χ →
    IsFieldSeq K.toSubgroup G → IsSetSeq T S → (∀ s (g : K.toSubgroup), ofSeq p s = g → ∀ᶠ m in NatHyperfilter, χ' m (s m) = χ g) →
    Ultra.HasLim (fun m => t.val₀ (G m) (S m) (χ' m)) (Θ (up χ))

def zero : (K.toSubgroup → Ultra ℂ_[p]) →ₗ[Ultra ℂ_[p]] Ultra ℂ_[p] := Classical.epsilon (t.IsZero K T)

def thetaZeroSeries (χ : K.toSubgroup → Ultra ℂ_[p]) (l : Dir p (Cl K.toSubgroup T)) : PowerSeries (Ultra ℂ_[p]) :=
  .mk fun n => t.zero K T fun g => χ g * ofZp p (Ring.choose (l (toCl _ T g)).toAdd n)

def HasPole : Prop :=
  ∃ (r : ℕ) (w : Fin (r + 1) → Place p) (P : t.Pres K T w) (u : Ultra ℂ_[p]), t.IsEtale K T w ∧ ‖u‖ = 1 ∧
    ∀ l : Dir p (Cl K.toSubgroup T), t.Cond 1 (l ∘ toCl _ T) →
      Expansion.Lead r (t.thetaZeroSeries K T 1 l) (u * algebraMap ℂ_[p] _ (P.det l))

end ArtinSoluble.C.Typ
