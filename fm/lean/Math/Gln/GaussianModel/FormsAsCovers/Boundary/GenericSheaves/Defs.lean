import Gln.GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.CuspFormTest
import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.WholeBoundary

noncomputable section

namespace FormsAsCovers.Boundary.Long

open FormsAsCovers.Tests

variable {P : Type} {ι : Type*}

structure Ground (P : Type) where
  τ : P → ℝ
  z : ℕ → P → ℝ
  band_nonneg : 0 ≤ τ
  nonneg (m) : 0 ≤ z m
  grows (m) : z m + z m ≤ z (m + 1)

namespace Ground

variable (W : Ground P)

theorem mono : Monotone W.z := monotone_nat_of_le_succ fun m => (le_add_of_nonneg_left (W.nonneg m)).trans (W.grows m)

structure IsFlat (N : PointedCone ℝ (P → ℝ)) : Prop where
  band : W.τ ∈ N ∧ -W.τ ∈ N
  z (m) : W.z m ∈ N ∧ -W.z m ∈ N

structure Generic (T : Sheaves P) (M : T.Ob) : Prop where
  lies : T.LiesOn W.τ M
  avoids (m) : T.mass (T.cone (W.z m) M) = 0

def NormLeOffBand (T : ι → Sheaves P) (D : P → ℝ) (t : ∀ i, (T i).Ob → ℝ) (a : ℝ) : Prop := ∃ C : ℝ, ∀ i M m, W.Generic (T i) M → (T i).Kills (D ⊔ 0 + W.z m) M →
  |t i M| ≤ a * (T i).mass M + C * (T i).mass ((T i).cone W.τ M)

def norms (T : ι → Sheaves P) : Good.Norms P (∀ i, (T i).Ob → ℝ) where
  le := W.NormLeOffBand T
  mono := fun ⟨C, h⟩ l e => ⟨C, fun i M m g k => (h i M m g ((T i).kills_mono k fun p _ => by have := l p; simp only [Pi.add_apply, Pi.sup_apply]; gcongr)).trans
    (by have := (T i).mass_nonneg M; gcongr)⟩
  pos := by simp [NormLeOffBand]
  add := fun ⟨C, h⟩ ⟨C', h'⟩ => ⟨C + C', fun i M m g k => (abs_add_le ..).trans (by linarith [h i M m g k, h' i M m g k])⟩
  smul r := fun ⟨C, h⟩ => ⟨|r| * C, fun i M m g k => (abs_mul r _).trans_le (by grw [h i M m g k]; linarith)⟩

end Ground

structure Vals where
  R : Type
  [ring : Ring R]
  [algebra : Algebra ℚ R]
  [length : RamanujanBound.BigLength R]

attribute [instance] Vals.ring Vals.algebra Vals.length

open Grand (Chain HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (graph band IsChains)
open FormsAsCovers.Tests.Global NumberField
open scoped ContDiff

variable {n m : ℕ} [Divisors P] [HasField n] [NeZero n] [NeZero m] [IsPrincipalIdealRing (𝓞 (Fld n))] [HasField m] [Graph.RankOne m] [Graph.IsGauss (Fld m)]
  [IsPrincipalIdealRing (𝓞 (Fld m))] (Ω : Set P) [Divisors Ω] (c : P → Chain n) (d : P → Chain m)

structure AreSharp : Prop where
  same : space Ω = allPlaces Ω
  chains : IsChains fun p : Ω => c p
  dets : IsChains d ∧ IsChains fun p : Ω => d p
  finite : ∀ p ∈ Ω, Graph.IsFinite (c p) ∧ Graph.IsFinite (d p)
  tropical : ∀ p ∈ Ω, Tube.Tropical (c p) (graph (d p))
  whole : ∀ p ∈ Ω, Bars.Whole (c p)
  lower : ∃ a : GL (Fin n) ℚ, (∀ i j, Bars.block i ≠ Bars.block j → a i j = 0) ∧ ∀ g (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → 0 ≤ ψ →
    0 < ψ (-RamanujanBound.Change.detPos g) → ∃ ε > 0, ∃ R, ∀ p ∈ Ω, ∀ x, Bars.Long ((Grand.𝔸.ratGL a * Grand.resGL n g) • c p) ε 2 x → x ≤ R * band (d p) ψ

end FormsAsCovers.Boundary.Long
