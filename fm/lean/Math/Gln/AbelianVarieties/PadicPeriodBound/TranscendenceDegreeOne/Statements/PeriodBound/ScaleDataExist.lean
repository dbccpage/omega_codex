import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.LettersMovesCarriers
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Statement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
def Rc.Deg {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} (c : Rc A 𝕂 k ℛ 𝒞) : Prop :=
  ∃ᶠ v in c.most, ∀ᶠ j in c.UU, Nat.card (v j).k = (v j).p.1
def ScaleDataExist : Prop := ∀ (k : ℕ) (ℛ 𝒞 : Type) [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] (A : Arith) (𝕂 : Fld) (c : Rc A 𝕂 k ℛ 𝒞)
  (V : Type) [Fintype V] [Nonempty V], c.Deg → 3 ≤ c.E → ∃ h : HullContext c V, Tendsto (fun j => Real.log (c.sc 4 j) / c.lg j) c.UU (𝓝 h.s2) ∧
    ∀ M : ℕ, (∀ᶠ j in c.UU, c.Q j ≤ c.Q₀ j ^ M) → 1 ≤ 2 * M * h.s2
def TameFramesAlongScalesExist : Prop := AllF fun {_ n g} Φ K l _ => ∀ [NumberField K] (A : Arith) (dg : Degree A) (k δ C E B h lam : ℕ) (𝒮 : U.PrimeJetSystems A (2 * k)) (𝒮₁ : U.PrimeJetSystems A 1)
  (Ax : Type) [Fintype Ax] [DecidableEq Ax] (𝒰 : Ultrafilter ℕ) (Q Q₀ κ I : ℕ → ℕ) (Z : Set Φ.T) (p p' : ℕ) [Fact p.Prime] [Fact p'.Prime]
  (P : Set (Fin n → ℂ_[p])) (P' : Set (Fin n → ℂ_[p'])), 0 < g → 0 < k → 0 < C ∧ 0 < E ∧ 2 ≤ h ∧ 4 * k + 2 ≤ lam →
  (Z.Finite ∧ Z.Nonempty ∧ ∀ z ∈ Z, Φ.fld z ≤ K) → P.Finite → P'.Finite → ↑𝒰 ≤ (atTop : Filter ℕ) → Tendsto Q 𝒰 atTop →
  (∀ᶠ j in (𝒰 : Filter ℕ), (κ j ^ (8 * E) ≤ Q₀ j ∧ Q₀ j ≤ Q j) ∧ Q j < (κ j + 1) ^ B ∧ l ^ I j ≤ Q j ^ (3 * lam)) →
  (∃ a > (0 : ℝ), ∀ᶠ j in (𝒰 : Filter ℕ), a * Q j / Real.log (Q j) ≤ Set.ncard {q ∈ Set.Icc (Q j) (2 * Q j) | q.Prime ∧ Nonempty (𝓞 K →+* ZMod q)}) →
  ∃ c : Cx A Φ K l k δ Ax, (c.g.dg = dg ∧ c.𝒮 = 𝒮 ∧ c.𝒮₁ = 𝒮₁ ∧ c.C = C ∧ c.E = E ∧ c.B = B ∧ c.h = h ∧ c.lam = lam) ∧
    (c.b.U = 𝒰 ∧ c.Q = Q ∧ c.Q₀ = Q₀ ∧ c.κ = κ ∧ c.μ' = (l ^ I ·) ∧ c.Z = Z) ∧ c.Deg ∧
    (∀ᶠ j in c.UU, c.μ () j ≤ c.Q j ^ (2 * c.lam) * c.τ j) ∧ ∀ j, c.ν j ≠ 0 ∧
      (∀ φ : (c.X j).S →+* ℂ_[p], (∀ f, ‖φ f‖ ≤ 1) → (fun i => φ ((c.X j).y i)) ∈ P → (c.fr j).Tame _ φ) ∧
      ∀ φ : (c.X j).S →+* ℂ_[p'], (∀ f, ‖φ f‖ ≤ 1) → (fun i => φ ((c.X j).y i)) ∈ P' → (c.fr j).Tame _ φ

end TranscendenceDegreeOne.E
