import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TwoVariableSeries.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section D
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)
def LineDatumUnitPart (T : Set S) (ρ : ℝ) (u v : K) (ν : Fin (r + 1) → ℤ) : Prop :=
  C.h (v - 1) = v - 1 ∧ ‖v - 1‖ ≤ ρ ∧ u * v = mo C ν ∧ ∀ j n, C.co u j n ∈ T ∧ C.co v j n ∈ T
def LineDatumGeneratorPart {d : ℕ} (T : Set S) (t : Fin (d + 1) → K) (y : K) : Prop :=
  t 0 = 1 ∧ IsUnit y ∧ (∀ i, y * t i ∈ C.A) ∧ ∀ j n, C.co y j n ∈ T ∧ ∀ i, C.co (t i) j n ∈ T
theorem Ld_of_unitPart_of_generatorPart {d : ℕ} {T : Set S} {ρ : ℝ} {t : Fin (d + 1) → K} {u v y : K} {ν : Fin (r + 1) → ℤ}
    (h1 : LineDatumUnitPart C T ρ u v ν) (h2 : LineDatumGeneratorPart C T t y) : IsLineDatum C T ρ t u ν := by
  obtain ⟨hv, hn, huv, hc⟩ := h1
  obtain ⟨ht, hy, hyt, hcy⟩ := h2
  exact ⟨ht, v, y, hv, hn, huv, hy, hyt, fun j n => ⟨(hc j n).1, (hc j n).2, (hcy j n).1, (hcy j n).2⟩⟩
end D
def ProductPowerUnitFactorisation : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (a : κ) (ε : ℤˣ) (E : El P b a ε) (W : DoubleSeries S S') (n : ℕ) (T : Fin n → Tm E S S') (α w : Fin n → W.K),
  (∀ i, (T i).ComparesIdealsNearOne W (α i) (w i)) → (∀ γ, S.C.h (∑ i, W.la (w i) γ) = 0) → ∃ (N : ℕ) (ν : Fin (r' + 1) → ℤ) (γ β u₁ u₂ v₁ v₂ a₁ a₂ : W.K), 0 < N ∧
    LineDatumUnitPart W.C {x | x ∈ S.C.A ∧ S.CoverSeriesCondition x} ρ u₁ v₁ 0 ∧ LineDatumUnitPart W.C {x | x ∈ S.C.B ∧ S.CoverSeriesCondition x} ρ u₂ v₂ ν ∧
    IsUnit γ ∧ β ∈ W.C.B ∧ (∃ β' ∈ W.C.B, β * β' = 1) ∧ γ * u₁ = β * u₂ ∧
    (∀ j n j' n', S.C.co (W.C.co γ j n) j' n' ∈ k.1 ∧ S.C.co (W.C.co (Ring.inverse γ) j n) j' n' ∈ k.1) ∧
    γ = (∏ i, α i) ^ N * a₁ ∧ a₁ ∈ W.C.A ∧ a₂ ∈ W.C.A ∧ a₁ * a₂ = 1
def ProductPowerIdealGenerators : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (a : κ) (ε : ℤˣ) (E : El P b a ε) (W : DoubleSeries S S') (n : ℕ) (T : Fin n → Tm E S S') (α w : Fin n → W.K),
  (∀ i, (T i).ComparesIdealsNearOne W (α i) (w i)) → (∀ γ, S.C.h (∑ i, W.la (w i) γ) = 0) → ∀ N : ℕ, 0 < N → ∃ (d d' : ℕ) (t₁ : Fin (d + 1) → W.K) (t₂ : Fin (d' + 1) → W.K) (y₁ y₂ : W.K),
    LineDatumGeneratorPart W.C {x | x ∈ S.C.A ∧ S.CoverSeriesCondition x} t₁ y₁ ∧ LineDatumGeneratorPart W.C {x | x ∈ S.C.B ∧ S.CoverSeriesCondition x} t₂ y₂ ∧
    (∀ s, (∀ i, s * t₂ i ∈ W.C.A) ↔ ∀ i, s * (∏ i, α i) ^ N * t₁ i ∈ W.C.A) ∧
    ∀ (ν : Fin (r' + 1) → ℤ) (u₂ v₂ : W.K), LineDatumUnitPart W.C {x | x ∈ S.C.B ∧ S.CoverSeriesCondition x} ρ u₂ v₂ ν → ∀ j (z : Ω), ‖b.j z‖ < 1 →
      ∃ (k' : FinitePadicSubfield l) (e : S'.K), IsLineDatum S'.C k'.1 ρ (fun i => PT_ev W (t₂ i) j (b.j z)) (PT_ev W u₂ j (b.j z)) ν ∧
        U1 e ∧ (∀ j' m, S'.C.co e j' m ∈ k'.1) ∧ S'.C.toCe.cl e = N • ∑ i, (T i).ep j (b.j z) ∧
        ∀ s, (∀ i, s * PT_ev W (t₂ i) j 0 ∈ S'.C.A) ↔ ∀ i, s * e * PT_ev W (t₂ i) j (b.j z) ∈ S'.C.A
end PadicSections.G.LocalCurveModels.Q
