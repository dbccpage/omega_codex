import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.LimitStatements

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)

def vd (ν s : ℕ) : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℤ := vandermonde fun c => (s + c : ℕ)
def dv {K : Type} [Field K] {W : LeveledPartitionPartyModel K} (ν p : ℕ) (g : ℕ → Ren) (u : W.M.F) : ℝ :=
  dist (op (intCastMatrix₂ K (vd ν 0))⁻¹ (ds fun s => g s • u)) (op (intCastMatrix₂ K (vd ν p))⁻¹ (ds fun s => g (p + s) • u))
structure CompanionConfiguration (β β' : ℕ) where
  l : ℕ
  B : ℕ → Box β β'
  lX : ∀ i, (B i).lX = l
  I : ℕ → Finset Name
  disj : Pairwise fun i k => Disjoint (I i) (I k)
  mem₀ : nm β l ∈ I 0
  mem : ∀ i, nm β' (B i).lY ∈ I (i + 1)
def CompanionConfiguration.all {β β'} (c : CompanionConfiguration β β') (J : ℕ) : Finset Name := (Finset.range (J + 1)).biUnion c.I
def ShortVariableCoreStatement : Prop := ∀ {A : Arith} (dg : Degree A), ∃ C : ℕ, ∀ (𝒬 : Finset Nat.Primes) (p : Nat.Primes) (j J ν N κ β β'' : ℕ) (c : CompanionConfiguration β (p.1 ^ j * β''))
  (x : ℕ → A.M.F) (H R B η : ℝ) (k : Type) [Fintype k] [Nonempty k] (z : ∀ q, k → (A.res q).M.F), 2 ≤ β'' → p.1 ^ (j + 1) * β'' ≤ β → β ≤ κ * (p.1 ^ (j + 1) * β'') →
  0 < J → J < N → 3 ≤ N → 0 < η → η ≤ 1 → 1 ≤ η ^ 2 * N → 1 ≤ η ^ 2 * B → Real.log (2 * κ) ≤ (η * B) ^ 2 → B * N ≤ R → ν < p.1 → (∀ q ∈ 𝒬, ν < q.1) →
  (ν + 1) * Real.log (2 * p.1) ≤ H → R ^ (C * N) * H ≤ 𝒬.card → (∀ i ≤ J, Lo dg (c.I i) H R (x i) ∧ (x i).mean = 0) →
  Real.log β + J * j * Real.log p.1 ≤ B ^ 2 → (J + 1) * dist (x 0) (FZ A.toLeveledPartitionPartyModel (coord β c.l)) ≤ η ^ 2 * B →
  (∀ i < J, (J + 1) * dist (A.reduceFiltration p (x (i + 1))) (FZ (A.res p) (JetTheory.rs (p.1 ^ j) (iv (c.B i).Y))) ≤ η ^ 2 * B) →
  (∀ q ∈ 𝒬, ∀ a, nrm (z q a) ≤ B) → (∀ i < J, MeanOverPrimesAndTests 𝒬 (fun q a => dv ν p.1 (c.B i).g (z q a) ^ 2) ≤ (η ^ 2 * B) ^ 2) →
  ∀ X, MeanOverPrimesAndTests 𝒬 (fun q a => nrm (z q a) ^ 2 - 2 * ∑ i ∈ Finset.range (J + 1), ip (A.reduceFiltration q (x i)) (z q a)) + (j + 1 + J * j) * Real.log p.1 + Real.log β / J + C * η * B ^ 2 ≤ X →
  ∃ u, Lo dg (c.all J) (R ^ (C * N) * H) (R ^ C) u ∧ nrm u ≤ C * B ∧ MeanOverPrimesAndTests 𝒬 (fun q a => dist (A.reduceFiltration q u) (z q a) ^ 2) ≤ X ∧
    dist (projLivesOn {nm β c.l} (A.reduceFiltration p u)) (FZ (A.res p) (JetTheory.rs (p.1 ^ (j + 1)) (iv (coord β c.l)))) ≤ √X + √(Real.log β / J)
def MeanStatement : Prop := ∀ {A : Arith} (dg : Degree A), ∃ C : ℕ, ∀ (I₀ I I' : Finset Name) (H R : ℝ) (N : ℕ) (u : A.M.F), 2 ≤ R → 0 < N → N ≤ R → 1 ≤ H → Lo dg I H R u →
  ∃ y I₂, Disjoint I₂ I' ∧ Lo dg (I₀ ∪ I₂) (R ^ (C * N) * H) (R ^ C) y.ctr ∧ dist y (projLivesOn I₀ u) ≤ nrm u / √N + 1 ∧
    ∃ f : Nat.Primes → ℝ, HasTotalWeightAtMost (R ^ (C * N) * H) (fun q => f q ^ 2) ∧ ∀ q, dist (A.reduceFiltration q y) (projLivesOn I₀ (A.reduceFiltration q u)) ≤ nrm u / √N + 1 + f q
def ProjectionReductionStatement : Prop := (∀ {K : Type} [Field K] {W : LeveledPartitionPartyModel K} (I₀ I U : Finset Name) (u : W.M.F), LivesOn I u → Disjoint U I → projLivesOn (I₀ ∪ U) u = projLivesOn I₀ u) ∧
  ∀ (A : Arith) (p : Nat.Primes) (I₀ : Finset Name) (u : A.M.F),
    dist (A.reduceFiltration p (projLivesOn I₀ u)) (projLivesOn I₀ (A.reduceFiltration p u)) ^ 2 ≤ nrm (projLivesOn I₀ (A.reduceFiltration p u)) ^ 2 - nrm (projLivesOn I₀ u) ^ 2
def ShortVariableTestStatement : Prop := ∀ w : ℕ, ∃ C : ℕ, ∀ {A : Arith} (𝒮 : PrimeJetSystems A w) (q : Nat.Primes) (h : 7 ≤ q.1) (t a T : ℝ) (p j J ν β β' : ℕ) (c : CompanionConfiguration β β'), C ≤ t → Real.log q.1 ≤ 2 * t → t ^ 10 ≤ q.1 →
  t ^ C ≤ a → a ≤ T → j < w → T * t ^ C ≤ ν → ν < q.1 → ν < p → J ≤ t → 2 * q.1 ^ (w + 1) ≤ β' → t ^ 10 * (p * β') ≤ β → Real.log β ≤ t ^ 2 →
  ∃ (z : (A.res q).M.F) (E : ℕ → NameSampleSpace → ZMod (q.1 ^ w)) (U : Finset Name), nrm z ^ 2 = (j + 1 + J * j) * om a T ∧ (∀ i < J, dv ν p (c.B i).g z ≤ 1) ∧
    (j + 1) * om a T - 1 ≤ ip (FZ (A.res q) (coord β c.l)) z ∧ (∀ i, JetTheory.Unif (E i)) ∧ Disjoint U (c.all J) ∧
    pr (fun ω => E 0 ω ≠ JetTheory.rs _ (iv (coord β c.l)) ω) ≤ (q.1 : ℝ)⁻¹ ∧ (∀ I₀ ⊆ c.I 0, nm β c.l ∈ I₀ → projLivesOn (I₀ ∪ U) z = z1 (𝒮 q h).1 a T (j + 1) (E 0)) ∧
    ∀ i < J, pr (fun ω => E (i + 1) ω ≠ JetTheory.rs _ (iv (c.B i).Y) ω) ≤ (q.1 : ℝ)⁻¹ ∧ ip (z1 (𝒮 q h).1 a T j (E (i + 1))) z = j * om a T

variable {A : Arith} (dg : Degree A) {w : ℕ} (𝒮 : PrimeJetSystems A w)
def IsParameterRangeAtDepth (w j C c Q β : ℕ) (ε t a T : ℝ) (𝒬 : Finset Nat.Primes) (p : Nat.Primes) : Prop := t = Real.log Q ∧ t ^ C ≤ a ∧ a ≤ t ^ c ∧ a ≤ T ∧
  Q ^ (2 * w + 2 * j + 4) ≤ β ∧ β ≤ Q ^ c ∧ PrimesInRange Q (Q ^ 2) 𝒬 ∧ T * Q ^ (2 * ε) ≤ min Q 𝒬.card ∧ T * t ^ C ≤ p.1 ∧ p.1 ≤ T * t ^ c
def Claim (j : ℕ) : Prop := ∃ C : ℕ, ∀ (c : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ Q : ℕ in atTop, ∀ t a T β 𝒬 p, IsParameterRangeAtDepth w j C c Q β ε t a T 𝒬 p →
  Has dg β (T * Q ^ ε) (t ^ C) fun V y => ReadsInMean 𝒮 𝒬 a T j V (t / Real.log t ^ c) y ∧
    dist (A.reduceFiltration p y) (FZ (A.res p) (JetTheory.rs (p.1 ^ j) V)) ^ 2 ≤ t / Real.log t ^ c
def Step (j : ℕ) : Prop := ∃ C : ℕ, ∀ (c : ℕ) (ε : ℝ), 0 < ε → ∃ c₁ : ℕ, ∀ c₂ : ℕ, ∀ᶠ Q : ℕ in atTop, ∀ t a T β 𝒬 p, IsParameterRangeAtDepth w (j + 1) C c Q β ε t a T 𝒬 p →
  ∃ J β' : ℕ, J ≤ Real.log t ^ c₁ ∧ β' ≤ β ∧ β ≤ Q ^ 2 * β' ∧ t ^ 10 * (p.1 * β') ≤ β ∧ ∀ (l : ℕ) (I₀ : Finset Name) (Φ : ℕ → Finset Name → Prop), nm β l ∈ I₀ →
    (∀ l' I', ∃ U, Disjoint U I' ∧ Φ l' (insert (nm β' l') U)) → ∃ (f : CompanionConfiguration β β') (x : ℕ → A.M.F), f.l = l ∧ f.I 0 = I₀ ∧ (∀ i, ∃ U ⊆ f.I (i + 1), Φ (f.B i).lY U) ∧
      dist (x 0) (FZ A.toLeveledPartitionPartyModel (coord β l)) ≤ t⁻¹ ∧ (∀ i, ReadsInMean 𝒮 𝒬 a T j (iv (f.B i).Y) (t / Real.log t ^ c₂) (x (i + 1))) ∧
      ∀ (k : Type) [Fintype k] [Subsingleton k] (z : ∀ q, k → (A.res q).M.F), (∀ q ∈ 𝒬, ∀ b, nrm (z q b) ^ 2 ≤ 2 * (J + 1) * w * t) →
        (∀ b, ∀ i < J, ∑ q ∈ 𝒬, dv (p.1 - 1) p.1 (f.B i).g (z q b) ^ 2 ≤ t / Real.log t ^ c₁ * 𝒬.card) →
        (∀ b, ∑ q ∈ 𝒬, (nrm (z q b) ^ 2 - 2 * ∑ i ∈ Finset.range (J + 1), ip (A.reduceFiltration q (x i)) (z q b) + (j + 1 + J * j) * om a T) ≤ t / Real.log t ^ c₁ * 𝒬.card) →
        ∃ u, Lo dg (f.all J) (T * Q ^ ε) (t ^ C) u ∧ nrm u ^ 2 ≤ Real.log t ^ c₁ * t ∧ (∀ b, ∑ q ∈ 𝒬, dist (A.reduceFiltration q u) (z q b) ^ 2 ≤ t / Real.log t ^ c * 𝒬.card) ∧
          (∃ φ : Nat.Primes → ℝ, (∀ q, 0 ≤ φ q) ∧ ∑ q ∈ 𝒬, φ q ≤ t / Real.log t ^ c * 𝒬.card ∧ ∀ q ∈ 𝒬, ∀ h E, JetTheory.Unif E →
            pr (fun ω => E ω ≠ JetTheory.rs _ (iv (coord β l)) ω) ≤ (q.1 : ℝ)⁻¹ → dist (projLivesOn I₀ (A.reduceFiltration q u)) (z1 (𝒮 q h).1 a T (j + 1) E) ^ 2 ≤ φ q) ∧
          dist (projLivesOn {nm β l} (A.reduceFiltration p u)) (FZ (A.res p) (JetTheory.rs (p.1 ^ (j + 1)) (iv (coord β l)))) ^ 2 ≤ t / Real.log t ^ c
def StepStmt : Prop := ∀ {A : Arith} (dg : Degree A) (w : ℕ) (𝒮 : PrimeJetSystems A w), ∀ j < w, Step dg 𝒮 j
def JetProductMassStatement : Prop := ∀ (p w : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (𝒥 : Jets W w (1 / 8) (AbuttingWindows p)) (t a T : ℝ) (β l j : ℕ) E, 100 * (w + 1) ≤ t → Real.log p ≤ 2 * t →
  t ^ 10 ≤ p → 2 * T ≤ p → j ≤ w → 2 * p ^ (w + 1) ≤ β → Real.log β ≤ t ^ 2 → JetTheory.Unif E → pr (fun ω => E ω ≠ JetTheory.rs _ (iv (coord β l)) ω) ≤ (p : ℝ)⁻¹ →
  j * om a T - 1 ≤ ip (FZ W (coord β l)) (z1 𝒥 a T j E)

end JetModuleSystems.U
