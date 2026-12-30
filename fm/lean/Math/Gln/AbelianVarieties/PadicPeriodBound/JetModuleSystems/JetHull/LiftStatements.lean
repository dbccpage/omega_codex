import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.Defs

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)

def AtP (w C : ℕ) (P : ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p), Jets W w (1 / 8) (AbuttingWindows p) → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (𝒥 : Jets W w (1 / 8) (AbuttingWindows p)) (t a b : ℝ), 𝒥.CurveNorms → C ≤ t → Real.log p ≤ t →
    t ^ C ≤ a → P p W 𝒥 t a b
def SyStmt : Prop := ∀ (A : Arith) (w : ℕ), Nonempty (PrimeJetSystems A w)
def JetLineStatement : Prop := ∀ w c : ℕ, ∃ C : ℕ, AtP w C fun p _ _ _ 𝒥 t a b => ∀ (j ν i : ℕ) (E E' : NameSampleSpace → ZMod (p ^ w)), j ≤ w → b * t ^ C ≤ ν → ν < p →
  i * t ^ C ≤ a → JetTheory.Unif (pair E E') → LineIntervalCondition (fun s => zt 𝒥 a b ![j, j - 1] ![fun ω => E ω + s * E' ω, E']) ν i (t⁻¹ ^ c)
def ResStmt : Prop := ∀ (K : Type) [Field K] (W : LeveledPartitionPartyModel K) (τ : Type) [Fintype τ] [DecidableEq τ] (z : (τ → ℤ) → W.M.F) (ν i : ℕ) (ε ε' : ℝ) (R : ℝ≥0),
  (∀ c : ℕ, 0 < c → c ≤ ν → (c : K) ≠ 0) → (∀ s s' : τ → ℤ, (∀ v, (s v : K) = s' v) → z s = z s') → (∀ s v, LineIntervalCondition (fun x => z (Function.update s v x)) ν i ε) →
  (∀ s, dist (z s) ((z s).clip R) ≤ ε') → ∀ (m m' : PointNilpotentModule K τ i) (θ : Matrix m'.κ m.κ K) (η : ℝ), Bij θ → IntertwinesOffShare m m' θ ν η →
  ∃ c : τ → ℤ, dist (op θ (ds fun x => z (m.w x + c))) (ds fun x => z (m'.w x + c)) ≤ 2 * card τ * ε + 2 * ε' + 4 * R * √η
def JetWindowStatement : Prop := ∀ w c : ℕ, ∃ C : ℕ, AtP w C fun p _ _ _ 𝒥 t a b => ∀ (τ : Type) [Fintype τ] (𝓜 : Finset (τ → ℕ)) (D j ν i : ℕ)
  (G : NameSampleSpace → 𝓜 → ZMod (p ^ w)), card τ ≤ t → IsLowerSet (𝓜 : Set (τ → ℕ)) → (∀ m ∈ 𝓜, ∀ v, m v ≤ D) → j ≤ w → D * b * t ^ C ≤ ν → ν < p →
  i * t ^ C ≤ a → JetTheory.Unif G → ∀ r > 0, Cv (zj 𝒥 a b j G) ν i (t⁻¹ ^ c + C * (card τ + 1) ^ (j - 1) * t / r) r

def ShortJetLiftStatement : Prop := ∀ {A : Arith} (dg : Degree A) (w : ℕ) (𝒮 : PrimeJetSystems A w), ∃ C : ℕ, ∀ (c : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ Q : ℕ in atTop,
  ∀ (t a T : ℝ) (β j : ℕ) (𝒬 : Finset Nat.Primes) (p : Nat.Primes), t = Real.log Q → t ^ C ≤ a → a ≤ t ^ c → a ≤ T → j ≤ w →
    Q ^ (4 * w + 4) ≤ β → β ≤ Q ^ c → PrimesInRange Q (Q ^ 2) 𝒬 → T * Q ^ (2 * ε) ≤ min Q 𝒬.card → T * t ^ C ≤ p.1 → p.1 ≤ T * t ^ c →
    Has dg β (T * Q ^ ε) (t ^ C) fun V y => ReadsInMean 𝒮 𝒬 a T j V (t / Real.log t ^ c) y ∧
      dist (A.reduceFiltration p y) (FZ (A.res p) (JetTheory.rs (p.1 ^ j) V)) ^ 2 ≤ t / Real.log t ^ c
def HZeroStatement : Prop := ∀ {A : Arith} (dg : Degree A) (w : ℕ) (𝒮 : PrimeJetSystems A w), ∃ C : ℕ, ∀ (c : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ Q : ℕ in atTop,
  ∀ (t a T : ℝ) (β j : ℕ) (𝒬 : Finset Nat.Primes), t = Real.log Q → t ^ C ≤ a → a ≤ t ^ c → a ≤ T → j ≤ w →
    Q ^ (4 * w + 4) ≤ β → PrimesInRange Q (Q ^ 2) 𝒬 → T * Real.log β * Q ^ (2 * ε) ≤ min Q 𝒬.card →
    Has dg β (T * Real.log β * Q ^ ε) (t ^ C) (ReadsInMean 𝒮 𝒬 a T j · (t / Real.log t ^ c))
def JetWindowLiftStatement : Prop := ∀ {A : Arith} (dg : Degree A) (𝒮 : PrimeJetSystems A 1), ∃ C : ℕ, ∀ (c : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ L : ℕ in atTop,
  ∀ (t a b : ℝ) (β : ℕ) (𝓛 : Finset Nat.Primes), t = Real.log L → t ^ C ≤ a → a ≤ b → L ^ 8 ≤ β → β ≤ L ^ c → PrimesInRange L (2 * L) 𝓛 →
    b * L ^ (2 * ε) ≤ 𝓛.card → Has dg β (b * L ^ ε) (t ^ C) (ReadsInMean 𝒮 𝓛 a b 1 · (t / Real.log t ^ c))
def GhostComponentStatement : Prop := ∀ {A : Arith} (dg : Degree A) (w : ℕ) (𝒮 : PrimeJetSystems A w) (𝒮₁ : PrimeJetSystems A 1), ∃ C : ℕ, ∀ (c : ℕ) (ε : ℝ), 0 < ε → ∃ c' : ℕ,
  ∀ᶠ Q : ℕ in atTop, ∀ (t a T : ℝ) (L β n i j : ℕ) (𝒬 𝓛 : Finset Nat.Primes) (I : ℕ → Finset Name) (y : ℕ → A.M.F),
    t = Real.log Q → t ^ C ≤ a → a ≤ t ^ c → a ≤ T → i + j ≤ w → Q ^ (2 * w + 2) ≤ L → L ^ 9 ≤ β → β ≤ Q ^ c → PrimesInRange Q (c * Q) 𝒬 → PrimesInRange L (2 * L) 𝓛 →
    T * Q ^ ε ≤ min Q 𝒬.card → Q ^ (w + 2) ≤ 𝓛.card →
    (∀ r < j, Lo dg (I r) (Q ^ (w + 1)) (t ^ c) (y r) ∧ ReadsInMean 𝒮₁ 𝓛 (Q ^ (i + r) * a) (Q ^ (i + r) * T) 1 (iv (coord β n)) (t / Real.log t ^ c') (y r)) →
    ReadsInMean 𝒮 𝒬 a T j (iv (coord β n)) (t / Real.log t ^ c) (JetTheory.boxSum y j)

end JetModuleSystems.U
