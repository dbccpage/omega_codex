import Gln.GaussianModel.AllRanks.Ample.SmoothCutoff
import Gln.GaussianModel.AllRanks.Chart.Heights
import Gln.GaussianModel.AllRanks.EntryTimes.Defs
import Gln.GaussianModel.AllRanks.Limit.Chains
noncomputable section
namespace Grand.Ample
open Limit Tube Entry
open scoped SchwartzMap
variable {n : ℕ} {ι : Type}

def annulus (s : ℝ) : ℝ := hat (2 * s) * (1 - hat (32 * s))

open Classical in
def cut {N : Window} (r : ℝ) (B : AtomicBall n N) : ℝ :=
  if Moderate (2 * r) B then hat (B.q'.trace / r ^ 2) * hat (2 * B.theta fun x b => annulus (r ^ 2 * (b + ‖x.1‖ ^ 2))) else 0

structure OnFrames (b : ℝ) (f : Coord n → ℝ) : Prop where
  smooth {x : Coord n} : x.Valid → ContDiffAt ℝ 2 f x
  le {x : Coord n} : x.Valid → ∀ k ≤ 2, ‖iteratedFDeriv ℝ k f x‖ ≤ b
  height {x : Coord n} : x.Valid → f x ≠ 0 → x.HeightLE b

inductive Weight (R : ι → ℝ) (N : ι → Window) : (∀ i, AtomicBall n (N i) → ℝ) → Prop
  | const {b : ι → ℝ} : Bounded R b → Weight R N fun i _ => b i
  | cut {r : ι → ℝ} : Bounded R r → (∀ i, 1 ≤ r i) → Weight R N fun i => cut (r i)
  | frames {J : ι → Type} (s : ∀ i, Finset (J i)) (d : ∀ i, J i → Datum n (N i)) (f : ∀ i, J i → Coord n → ℝ) {b : ι → ℝ} : Bounded R b →
    (Bounded R fun i => ((s i).card : ℝ)) → (∀ i, ∀ j ∈ s i, OnFrames (b i) (f i j)) → Weight R N fun i B => ∑ j ∈ s i, (d i j).sum (f i j) B
  | add {F G} : Weight R N F → Weight R N G → Weight R N fun i B => F i B + G i B
  | mul {F G} : Weight R N F → Weight R N G → Weight R N fun i B => F i B * G i B

structure Basic (R : ι → ℝ) (N : ι → Window) (χ : ∀ i, AtomicBall n (N i) → ℝ) : Prop where
  size : Bounded R fun i => ((N i).size : ℝ)
  weight : Weight R N χ
  moderate : ∃ r : ι → ℝ, Bounded R r ∧ (∀ i, 0 < r i) ∧ ∀ i B, χ i B ≠ 0 → Moderate (r i) B

structure Central {N : Window} (r : ℝ) (B : AtomicBall n N) : Prop where
  pos : 0 < r
  moderate : Moderate r B
  late : B.Spans r ∨ 1 ≤ r * B.q'.trace

def Converges (c : Chain n) (N : Window) (F : AtomicBall n N → ℝ) : Prop :=
  MeasureTheory.Integrable fun t => (c.times N.mod).indicator (fun t => F (c.ball N t)) t - (Set.Iic 0).indicator (fun _ => F 0) t

variable {P : Type} [Places n P] (R : ι → ℝ) (N₀ : Window)

def ThinAt (N : ι → Window) (r : ι → ℝ) (u : ι → P → ℝ → ℝ) : Prop :=
  ∃ b ε : ι → ℝ, Bounded R b ∧ Negligible R ε ∧ ∀ i p, ∀ t ∈ (chain p).times (N i).mod, Central (r i) ((chain p).ball (N i) t) →
    |u i p t| ≤ b i * (z p + stay N₀ (b i) (chain p)) + ε i * majorant p

structure Standard (ψ : 𝓢(Euc (Fin n), ℝ)) (r : ι → ℝ) (H : ι → P → ℝ) : Prop where
  size : BoundedSize R H
  thin : ∃ a b ρ : ι → ℝ, Bounded R a ∧ Bounded R b ∧ Bounded R ρ ∧ (∀ i, 1 ≤ ρ i ∧ r i ≤ ρ i) ∧
    ThinAt R N₀ (fun _ => N₀) r fun i p t => H i p - a i * t - b i * (chain p).before N₀.mod t (Test.cell (stretch (ρ i) ψ) 0 (N₀.den : ℚ)⁻¹)

def IsAmple (ψ : 𝓢(Euc (Fin n), ℝ)) (r : ι → ℝ) {N : ι → Window} (χ : ∀ i, AtomicBall n (N i) → ℝ) (I : ι → P → ℝ → ℝ) (E : ι → P → ℝ) : Prop :=
  ∃ H u : ι → P → ℝ, Standard R N₀ ψ r H ∧ BoundedSize R u ∧ (∀ i, Dominates (H i) (u i)) ∧
    ThinAt R N₀ N r (fun i p t => u i p - χ i 0 * I i p t) ∧
    NegligibleOn R (fun i => {p | ∀ t ∈ (chain p).times (N i).mod, χ i ((chain p).ball (N i) t) ≠ χ i 0 →
      ∃ t' ≤ t, Central (r i) ((chain p).ball (N i) t')}) fun i p => u i p - E i p

variable {R} {N : ι → Window} {F G : ∀ i, AtomicBall n (N i) → ℝ}

theorem Weight.congr (h : Weight R N F) (e : ∀ i B, F i B = G i B) : Weight R N G := funext₂ e ▸ h

theorem Weight.sub (h : Weight R N F) (h' : Weight R N G) : Weight R N fun i B => F i B - G i B :=
  (h.add ((Weight.const (.const (-1))).mul h')).congr fun _ _ => by ring

theorem Weight.frame (d : ∀ i, Datum n (N i)) {f : ι → Coord n → ℝ} {b : ι → ℝ} (hb : Bounded R b) (h : ∀ i, OnFrames (b i) (f i)) :
    Weight R N fun i => (d i).sum (f i) :=
  (Weight.frames (fun _ => {()}) (fun i _ => d i) (fun i _ => f i) hb (.const _) fun i _ _ => h i).congr (by simp)
end Grand.Ample
