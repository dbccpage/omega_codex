import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Gap.ModelSteps
import Gln.AbcConjecture.Foundations.JetTheory.Jets

open Filter Matrix Fintype
open scoped NNReal
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)

section
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {ι κ τ : Type}
abbrev IndexedFiltrationSpace (W : LeveledPartitionPartyModel K) (ι : Type) [Fintype ι] [Nonempty ι] := Fil (Tm W ι)
variable [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
def ds (z : ι → W.M.F) : IndexedFiltrationSpace W ι := if h : ∃ y : IndexedFiltrationSpace W ι, ∀ c, y.step c () = HarderNarasimhan.directSumSub fun a => (z a).step c then h.choose else 0
def op (θ : Matrix κ ι K) (x : IndexedFiltrationSpace W ι) : IndexedFiltrationSpace W κ := if h : ∃ y : IndexedFiltrationSpace W κ, ∀ c, y.step c () = (x.step c ()).map θ then h.choose else 0
def Bij (θ : Matrix κ ι K) : Prop := Function.Bijective θ.mulVec
end

structure PointNilpotentModule (K τ : Type) [Field K] (i : ℕ) : Type 1 where
  κ : Type
  [fin : Fintype κ]
  [dec : DecidableEq κ]
  [ne : Nonempty κ]
  w : κ → τ → ℤ
  φ : MvPolynomial τ ℤ →+* Matrix κ κ K
  blk : ∀ v x y, φ (.X v) x y ≠ 0 → ∀ u, (w x u : K) = w y u
  nil : ∀ v, (φ (.X v) - diagonal fun x => (w x v : K)) ^ i = 0
attribute [instance] PointNilpotentModule.fin PointNilpotentModule.dec PointNilpotentModule.ne

section
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {τ : Type} {i : ℕ}
def IntertwinesOffShare (m m' : PointNilpotentModule K τ i) (θ : Matrix m'.κ m.κ K) (ν : ℕ) (η : ℝ) : Prop := ∃ U : Submodule K (m.κ → K),
  (1 - η) * card m.κ ≤ Module.finrank K U ∧ ∀ P : MvPolynomial τ ℤ, (∀ v, P.degreeOf v ≤ ν) → ∀ u ∈ U, θ *ᵥ m.φ P *ᵥ u = m'.φ P *ᵥ θ *ᵥ u
def Cv (z : (τ → ℤ) → W.M.F) (ν i : ℕ) (ε R : ℝ) : Prop := ∀ (m m' : PointNilpotentModule K τ i) (θ : Matrix m'.κ m.κ K) (η : ℝ), Bij θ → IntertwinesOffShare m m' θ ν η →
  dist (op θ (ds fun x => z (m.w x))) (ds fun x => z (m'.w x)) ≤ ε + R * √η
def evN {B : Type} [Fintype B] [DecidableEq B] (ν : ℕ) (s : ℤ) (N : Matrix B B K) : Matrix (Fin (ν + 1) × B) (Fin (ν + 1) × B) K :=
  fun x y => ((((s + x.1 : ℤ) : K) • (1 : Matrix B B K) + N) ^ (y.1 : ℕ)) x.2 y.2
def LineIntervalCondition (z : ℤ → W.M.F) (ν i : ℕ) (ε : ℝ) : Prop := ∀ (B : Type) [Fintype B] [DecidableEq B] [Nonempty B] (N : Matrix B B K) (s : ℤ), N ^ i = 0 →
  dist (op (evN ν s N * (evN ν 0 (0 : Matrix B B K))⁻¹) (ds fun x => z x.1)) (ds fun x => z (s + x.1)) ≤ ε
end

def AbuttingWindows (p : ℕ) : Finset ℝ := ((Finset.range (20 * p)).image fun i => 2 * (34 / 31 : ℝ) ^ i).filter fun l => 2 * l ≤ p
section
variable {p w : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} (𝒥 : Jets W w (1 / 8) (AbuttingWindows p)) (a b : ℝ)
def zt {σ : Type} [Fintype σ] (d : σ → ℕ) (E : σ → NameSampleSpace → ZMod (p ^ w)) : W.M.F :=
  𝒥.comb E fun x => if a ≤ x.2.1.1 ∧ x.2.1.1 < b ∧ (x.2.2 : ℕ) + 1 = d x.1 then 1 else 0
def z1 (j : ℕ) (E : NameSampleSpace → ZMod (p ^ w)) : W.M.F := zt 𝒥 a b (fun _ : Unit => j) fun _ => E
def tay {τ R : Type} [Fintype τ] [CommRing R] {𝓜 : Finset (τ → ℕ)} (G : 𝓜 → R) (s : τ → ℤ) (α : 𝓜) : R :=
  ∑ m : 𝓜, (∏ v, ((m.1 v).choose (α.1 v) : R) * (s v : R) ^ (m.1 v - α.1 v)) * G m
def zj (j : ℕ) {τ : Type} [Fintype τ] {𝓜 : Finset (τ → ℕ)} (G : NameSampleSpace → 𝓜 → ZMod (p ^ w)) (s : τ → ℤ) : W.M.F :=
  zt 𝒥 a b (fun α : 𝓜 => j - ∑ v, α.1 v) fun α ω => tay (G ω) s α
end
def om (a b : ℝ) : ℝ := {i : ℕ | a ≤ 2 * (34 / 31 : ℝ) ^ i ∧ 2 * (34 / 31 : ℝ) ^ i < b}.ncard * Real.log (34 / 31)

variable {A : Arith} (dg : Degree A) {w : ℕ}
def PrimeJetSystems (A : Arith) (w : ℕ) := ∀ p : Nat.Primes, 7 ≤ p.1 → {𝒥 : Jets (p := p.1) (A.res p) w (1 / 8) (AbuttingWindows p.1) // 𝒥.CurveNorms}
def ReadsInMean (𝒮 : PrimeJetSystems A w) (𝒬 : Finset Nat.Primes) (a b : ℝ) (j : ℕ) (V : NameSampleSpace → ℤ) (e : ℝ) (y : A.M.F) : Prop :=
  ∃ f : Nat.Primes → ℝ, (∀ q, 0 ≤ f q) ∧ ∑ q ∈ 𝒬, f q ≤ e * 𝒬.card ∧ ∀ q ∈ 𝒬, ∀ h E, JetTheory.Unif E →
    pr (fun ω => E ω ≠ JetTheory.rs _ V ω) ≤ (q.1 : ℝ)⁻¹ → dist (A.reduceFiltration q y) (z1 (𝒮 q h).1 a b j E) ^ 2 ≤ f q
def Lo (I : Finset Name) (H R : ℝ) (y : A.M.F) : Prop :=
  (Set.range y.step).encard ≤ ⌊R⌋₊ ∧ y.Within R ∧ ∀ c, WOn I (y.step c) ∧ -dg.deg (y.step c) ≤ H
def Has (β : ℕ) (H R : ℝ) (P : (NameSampleSpace → ℤ) → A.M.F → Prop) : Prop := ∀ (l : ℕ) (I' : Finset Name), ∃ y I, Disjoint I I' ∧
  Lo dg (insert (nm β l) I) H R y ∧ y.mean = 0 ∧ P (iv (coord β l)) y
def PrimesInRange (X Y : ℕ) (𝒬 : Finset Nat.Primes) : Prop := ∀ q ∈ 𝒬, X ≤ q.1 ∧ q.1 ≤ Y

end JetModuleSystems.U
