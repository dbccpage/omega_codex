import Gln.AbelianVarieties.PadicPeriodBound.HadamardCones.ReadingsOfBoxSums

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone Hadamard HeightLimitLattices HadamardCones
universe u
def AllX (p : ∀ (X : Type u) [MetricSpace X] [Hadamard X] [HCone X], Prop) : Prop :=
  ∀ (X : Type u) [MetricSpace X] [Hadamard X] [HCone X], p X
section
variable {X : Type u} [MetricSpace X] [Hadamard X] [HCone X]
structure IsCopyExchange (s : ℕ → ℕ → X → X) : Prop where
  iso : ∀ i k, Iso (s i k)
  conj : ∀ i k a b x, s i k (s a b x) = s (Equiv.swap i k a) (Equiv.swap i k b) (s i k x)
def IsCopyExchange.on {s : ℕ → ℕ → X → X} (h : IsCopyExchange s) (A : Set ℕ) : IsometryFamily X := .of (fun p : A × A => s p.1 p.2) fun _ => h.iso _ _
end
def MeanIndependentOfCopySet : Prop := AllX.{u} fun X _ _ _ => ∀ (s : ℕ → ℕ → X → X) (h : IsCopyExchange s) (x : ℕ → X), (∀ i k a, s i k (x a) = x (Equiv.swap i k a)) →
  ∀ A : Set ℕ, A.Infinite → ∀ a ∈ A, (h.on A).av (x a) = (h.on univ).av (x 0)
def OffStatement : Prop := AllX.{u} fun X _ _ _ => ∀ (s : ℕ → ℕ → X → X) (h : IsCopyExchange s) (x : ℕ → X), (∀ i k a, s i k (x a) = x (Equiv.swap i k a)) →
  ∀ (A B : Set ℕ) (τ φ : X → X), A.Infinite → B.Infinite → Iso τ → Iso φ → (h.on A).Comm τ → (h.on A).Comm φ → (h.on B).Comm φ →
    ∀ a ∈ A, ∀ b ∈ B, τ (x a) = φ (x a) → φ (x b) = x b → τ ((h.on univ).av (x 0)) = (h.on univ).av (x 0)
def CommutatorBesideFreeSource : Prop := AllX.{u} fun X _ _ _ => ∀ (σ τ ρ : X → X) (x y : X) (E : IsometryFamily X), Arr σ x y → Iso τ → τ x = x → τ y = y → Iso ρ → ρ y = y →
  (σ (x ⊞₂ y) = x ⊞₂ y → τ (x ⊞₂ y) = x ⊞₂ y → ρ (x ⊞₂ y) = x ⊞₂ y) → E.Free y → x ∈ E.Fix → ρ x ∈ E.Fix → ρ x = x
def ConstantsTimesColumns : Prop := AllX.{u} fun X _ _ _ => ∀ (σ σ' τ ρ : X → X) (y h : X) (E E' : IsometryFamily X), Arr σ' y h → Iso σ → σ y = σ' y → σ h = h → E.Comm σ →
  y ∈ E.Fix → (∀ z ∈ co (E.orb h), E'.Free z) → Iso τ → τ y = y → τ (E.av h) = E.av h → Iso ρ → E.Comm ρ → ρ h = h →
  (σ (y ⊞₂ E.av h) = y ⊞₂ E.av h → τ (y ⊞₂ E.av h) = y ⊞₂ E.av h → ρ (y ⊞₂ E.av h) = y ⊞₂ E.av h) → y ∈ E'.Fix → ρ y ∈ E'.Fix → ρ y = y
def ShiftedPointFar : Prop := AllX.{u} fun X _ _ _ => ∀ (σ : X → X) (x w a m : X) (E : IsometryFamily X), Iso σ → σ (x ⊞₂ a) = x ⊞₂ a → Perp {x} {a, m} →
  nrm m ^ 2 ≤ ip a m → E.av (σ a) = σ m → w ∈ E.Fix → a ∈ E.Fix → dist a m ≤ dist x w
def DistanceToMeanNonexpanding : Prop := AllX.{u} fun X _ _ _ => AllX.{u} fun Y _ _ _ => ∀ (r : X → Y) (a m : X) (E : IsometryFamily Y), LipschitzWith 1 r → r m ∈ E.Fix →
  nrm (r a) ^ 2 - nrm (E.av (r a)) ^ 2 ≤ dist a m ^ 2
def ColumnShiftStatement : Prop := AllX.{u} fun X _ _ _ => ∀ (σ' τ ρ : X → X) (x h m : X) (E : IsometryFamily X), Iso σ' → Iso τ → Iso ρ → σ' (x ⊞₂ τ h) = x ⊞₂ τ h → τ m = m →
  ρ (x ⊞₂ h) = σ' (x ⊞₂ h) → ρ h = h → 0 ≤ ip x h → E.Free h → x ∈ E.Fix → ρ x ∈ E.Fix → dist (ρ x) x ≤ 4 * dist h m
def MeanOfShiftsStatement : Prop := AllX.{u} fun X _ _ _ => ∀ (ρ : X → X) (x : X) (E : IsometryFamily X), Iso ρ → (x ∈ E.Fix → dist (E.av (ρ x)) x ≤ dist (ρ x) x) ∧
  ∀ σ, Iso σ → E.Comm σ → σ (ρ x) = ρ (σ x) → dist (σ (E.av (ρ x))) (E.av (ρ x)) ≤ dist (σ x) x ∧
    ∀ (h : X) (E' : IsometryFamily X), Arr σ x h → ρ h = h → h ∈ E.Fix → E'.Free h → E.orb (ρ x) ⊆ E'.Fix → Arr σ (E.av (ρ x)) h
def GradedPointExchangeMap : Prop := AllX.{u} fun X _ _ _ => AllX.{u} fun Y _ _ _ => ∀ (r : X → Y) (ι : X → X) (m P P' : X), Sh r →
  (∀ y ∈ ({P, P'} : Set X), dist (r (ι m)) (r (ι y)) = dist (r m) (r y)) → r (ι P) = r P' → r (ι P') = r P → nrm P = nrm P' →
  2 * |ip (r m) (r P) - ip (r m) (r P')| ≤ dist (ι m) m * dist P P'
def MeanStatement : Prop := AllX.{u} fun X _ _ _ => ∀ (m g : X) (P : ℕ → X) (J : ℕ) (c C : ℝ), Flat (insert g (P '' Iio J)) →
  (∀ i < J, dist (P i) g ≤ C ∧ ip g (P i) = nrm g ^ 2 ∧ c ≤ ip m (P i) ∧ ∀ k < J, i ≠ k → ip (P i) (P k) = nrm g ^ 2) → J * c ≤ J * ip m g + nrm m * (√J * |C|)
def ConeEndCount : Prop := (AllX.{u} fun X _ _ _ => ∀ (M M' F g : X) (ϱ c H η ε : ℝ), 0 ≤ ϱ → 0 ≤ c → 4 * η ^ 2 ≤ H → ϱ * H ≤ ip M F - ip M g →
  ip M' F - ip M' g ≤ ϱ * (η * √H) + ε → dist M M' ^ 2 ≤ 16 * c * H → dist F g ^ 2 ≤ ϱ * H → ϱ * H ≤ 8 * H * √(c * ϱ) + 2 * ε) ∧
  ∀ ϱ c H : ℝ, 0 < H → 0 ≤ c → (∀ ε > 0, ϱ * H ≤ 8 * H * √(c * ϱ) + ε) → ϱ ≤ 64 * c

end TranscendenceDegreeOne.E
