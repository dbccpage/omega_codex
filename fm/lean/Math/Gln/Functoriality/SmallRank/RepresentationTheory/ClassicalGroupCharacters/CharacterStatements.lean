import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.LocalHypotheses
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.LocalGlobalData
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer
variable {n : ℕ}
def symplecticEigenvalues (z : Fin n → ℂˣ) : Fin n ⊕ Fin n → ℂ := Sum.elim (fun i => (z i : ℂ)) fun i => ((z i)⁻¹ : ℂˣ)
def symplecticCharacter {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Fin n → ℤ) (t : ι → ℂ) : ℂ :=
  (Matrix.of fun i j : Fin n => if (j : ℕ) = 0 then hc t (μ i - i) else hc t (μ i - i + j) + hc t (μ i - i - j)).det
def symplecticAlternant (μ : Fin n → ℤ) (z : Fin n → ℂˣ) : ℂ :=
  (Matrix.of fun i j : Fin n => (z j : ℂ) ^ (μ i + n - i) - (z j : ℂ) ^ (-(μ i + n - i))).det
abbrev Dom (n : ℕ) := {μ : Fin n → ℤ // Antitone μ ∧ 0 ≤ lastZ μ}
def SymplecticWeylCharacterFormula : Prop := ∀ (n : ℕ) (μ : Fin n → ℤ) (z : Fin n → ℂˣ), Antitone μ → 0 ≤ lastZ μ →
  symplecticCharacter μ (symplecticEigenvalues z) * symplecticAlternant 0 z = symplecticAlternant μ z
def SymplecticCauchyIdentity : Prop := ∀ (n : ℕ) (z : Fin n → ℂˣ) (y : Fin n → ℂ), (∀ a i, ‖symplecticEigenvalues z a * y i‖ < 1) →
  HasSum (fun μ : Dom n => symplecticCharacter μ.1 (symplecticEigenvalues z) * schur μ.1 y)
    ((∏ i, ∏ j ∈ Finset.Ioi i, (1 - y i * y j)) / ∏ a, ∏ i, (1 - symplecticEigenvalues z a * y i))
def mix (μ ν : Fin n → ℤ) (a : Fin (2 * n + 1)) : ℤ := if h : (a : ℕ) < n then μ ⟨a, h⟩ else
  if h' : (a : ℕ) = n then 0 else -ν ⟨2 * n - a, by omega⟩
def KoikeCauchyIdentity : Prop := ∀ (n : ℕ) (t : Fin (2 * n + 1) → ℂ) (y y' : Fin n → ℂ), (∀ a, t a ≠ 0) →
  (∀ a i, ‖t a * y i‖ < 1 ∧ ‖(t a)⁻¹ * y' i‖ < 1) →
  HasSum (fun p : Dom n × Dom n => schur (mix p.1.1 p.2.1) t * schur p.1.1 y * schur p.2.1 y')
    ((∏ i, ∏ j, (1 - y i * y' j)) / ((∏ a, ∏ i, (1 - t a * y i)) * ∏ a, ∏ i, (1 - (t a)⁻¹ * y' i)))
def lowerBlockUnipotent₃ {A : Type} [CommRing A] (b : Fin n → Fin n → A) : GL (Fin n ⊕ Fin n) A :=
  ⟨fromBlocks 1 0 (of b) 1, fromBlocks 1 0 (-of b) 1, by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
def GindikinKarpelevichSiegelParabolic : Prop := ∀ (K : Type) [Field K] [NumberField K] (w : Pl K) (n : ℕ) (y y' : Fin n → ℂ)
  (F : GL (Fin n ⊕ Fin n) (Fv K w) → ℂ), (∀ i, y i ≠ 0 ∧ y' i ≠ 0) → (∀ i j, ‖y i * y' j‖ < 1) →
  (∀ u ∈ unipotentRadicalGL (wtB n) (Fv K w), ∀ (μ ν : Fin n → ℤ) (t : GL (Fin n ⊕ Fin n) (Fv K w)), ∀ k ∈ IntegralGLSubgroup w (Fin n ⊕ Fin n),
    t.val = diagonal (fun a => (unif w ^ Sum.elim μ (-ν) a).val) → F (u * t * k) =
      ∏ i, y i ^ μ i * y' i ^ ν i * (qv w ^ (-((n : ℝ) - i - 1 / 2) * (μ i + ν i)) : ℝ)) →
  letI : MeasurableSpace (Fin n → Fin n → Fv K w) := borel _
  Integrable (fun b => F (lowerBlockUnipotent₃ b)) (normalizedAddHaar _ {b | ‖b‖ ≤ 1}) ∧
    ∫ b, F (lowerBlockUnipotent₃ b) ∂normalizedAddHaar _ {b | ‖b‖ ≤ 1} = ∏ i, ∏ j, (1 - y i * y' j / (qv w : ℂ)) / (1 - y i * y' j)
end UnitaryLift
