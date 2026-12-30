import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.N
open Filter ProPGrothendieck.CurveTowers.U.V
structure LimitField₂ (p : ℕ) {Ω : Type} [Field Ω] (v : AbsoluteValue Ω ℝ) where
  K : Type
  [k1 : NontriviallyNormedField K] [k2 : IsUltrametricDist K] [k3 : CompleteSpace K] [k4 : IsAlgClosed K] [k5 : CharP K p]
  F : Ultrafilter ℕ
  A : Subring (ℕ → Ω)
  r : A →+* K
  le : ↑F ≤ (atTop : Filter ℕ)
  mem : ∀ a, a ∈ A ↔ ∃ C, ∀ᶠ n in F, v (a n) ^ p ^ n ≤ C
  nrm : ∀ a : A, Tendsto (fun n => v (a.1 n) ^ p ^ n) F (nhds ‖r a‖)
  sur : Function.Surjective r
attribute [instance] LimitField₂.k1 LimitField₂.k2 LimitField₂.k3 LimitField₂.k4 LimitField₂.k5
section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] {v : AbsoluteValue Ω ℝ} (L : LimitField₂ p v)
def LimitField₂.HasLimitInField (a : ℕ → Ω) (k : L.K) : Prop := ∃ h, L.r ⟨a, h⟩ = k
def LimitField₂.Lc (a : ℕ → PadicAlgCl p) (k : L.K) : Prop := L.HasLimitInField (fun n => algebraMap _ _ (a n)) k
def IsCompatibleSequence (a : ℕ → PadicAlgCl p) : Prop := ∃ c < (1 : ℝ), ∀ᶠ n in atTop, ‖a (n + 1) ^ p - a n‖ ≤ c
variable (H : ℕ → OpenSubgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
def LimitFieldCondition : Prop := ∀ n, H (n + 1) ≤ H n ∧ (H (n + 1)).toSubgroup.relIndex (H n).toSubgroup ≤ p
def SequenceCondition (a : ℕ → PadicAlgCl p) : Prop := IsCompatibleSequence a ∧ ∀ᶠ n in atTop, ∀ σ ∈ H n, σ (a n) = a n
def LimitField₂.F0 : Subfield L.K := .closure {k | ∃ a, SequenceCondition H a ∧ L.Lc a k}
end
def AV (T : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (PadicAlgCl p) Ω], AbsoluteValue Ω ℝ → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] (v : AbsoluteValue Ω ℝ),
  p ≠ 2 → IsNonarchimedean v → (∀ c : PadicAlgCl p, v (algebraMap _ Ω c) = ‖c‖) → T p Ω v
def LimitFieldStatement : Prop := AV fun p _ _ _ _ v => Nonempty (LimitField₂ p v)
def ConstantsAndShiftsAreRoots : Prop := AV fun p _ _ _ _ v => ∀ L : LimitField₂ p v, (∃ C : Subfield L.K, (∀ k, k ∈ C ↔ ∃ a, L.Lc a k) ∧ IsClosed (C : Set L.K) ∧ ∀ k, IsAlgebraic C k → k ∈ C) ∧ ∀ a, IsCompatibleSequence a → ∃ k, L.Lc a k ∧ (∀ s, L.Lc (fun n => a (n - s)) (k ^ p ^ s)) ∧
  (k ≠ 0 → ∃ α : ℚ, ‖k‖ = (p : ℝ) ^ (α : ℝ) ∧ ∀ᶠ n in atTop, ‖a n‖ ^ p ^ n = ‖k‖) ∧ (IsAlgebraic (⊥ : Subfield L.K) k → ∀ n₀ (c : ℝ), (p : ℝ)⁻¹ ≤ c → c < 1 → (∀ n ≥ n₀, ‖a (n + 1) ^ p - a n‖ ≤ c) →
    ∃ t : PadicAlgCl p, (∃ m ≠ 0, t ^ p ^ m = t) ∧ ‖a n₀ - t‖ ≤ c)
def RootsModuloP : Prop := ∀ (p : ℕ) [Fact p.Prime] H (l : ℕ → PadicAlgCl p) (ρ : ℝ), LimitFieldCondition H → SequenceCondition H l → 0 < ρ → ρ < 1 → (∀ᶠ n in atTop, ‖l n‖ ^ p ^ n = ρ) → ∀ a n, ‖a‖ ≤ 1 → (∀ σ ∈ H n, σ a = a) →
  ∃ b m, (∀ σ ∈ H m, σ b = b) ∧ ‖b ^ p - a‖ ≤ (p : ℝ)⁻¹
def LimitOrbitLemma : Prop := AV fun p _ _ _ _ v => ∀ (L : LimitField₂ p v) H J l x l' x' (C : ℕ), LimitFieldCondition H → Antitone J → (∀ s n, (J s).toSubgroup.relIndex (H n).toSubgroup ≤ C * p ^ s) → SequenceCondition H l → SequenceCondition (H ⊓ J) x → L.Lc l l' → L.Lc x x' → l' ≠ 0 → ‖l'‖ < 1 → IsThinOver (AuxiliarySubfieldHull p {l'}) x'
def LF : Prop := AV fun p _ _ _ _ v => ∀ (L : LimitField₂ p v) H (μ : L.K), LimitFieldCondition H → IsAlgebraic (L.F0 H) μ → Transcendental (⊥ : Subfield L.K) μ → (∃ l l', SequenceCondition H l ∧ L.Lc l l' ∧ l' ≠ 0 ∧ ‖l'‖ < 1) ∧
  ∃ (m : ℕ) (π : L.K) (α : ℚ), m ≠ 0 ∧ (μ ^ p ^ m - μ = π ∨ μ ^ p ^ m - μ = π⁻¹) ∧ ‖π‖ < 1 ∧ ‖π‖ = (p : ℝ) ^ (-α : ℝ) ∧ ∀ k, IsAlgebraic (L.F0 H) k → k ∈ AuxiliaryFieldSubset π
def OfN : Prop := (ConstantsAndShiftsAreRoots → RootsModuloP → LimitOrbitLemma) ∧ (ConstantsAndShiftsAreRoots → LF)
end ProPGrothendieck.CurveTowers.U.N
