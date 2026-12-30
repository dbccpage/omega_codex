import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TwoVariableSeries.Evaluation
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
section D
variable {r d : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)
def mo (ν : Fin (r + 1) → ℤ) : K := C.of fun j => Pi.single (ν j) 1
def IsTwistedSectionAtLevel (t : Fin (d + 1) → K) (u : K) (n : ℕ) (s : K) : Prop := (∀ i, s * t i ∈ C.A) ∧ s * u * mo C (fun _ => n) ∈ C.B
def HasOrderAt₄ (x : K) (j : Fin (r + 1)) (o : ℤ) : Prop := C.co x j o ≠ 0 ∧ ∀ i < o, C.co x j i = 0
def IsLineDatum (T : Set S) (ρ : ℝ) (t : Fin (d + 1) → K) (u : K) (ν : Fin (r + 1) → ℤ) : Prop := t 0 = 1 ∧ ∃ v y : K, C.h (v - 1) = v - 1 ∧ ‖v - 1‖ ≤ ρ ∧ u * v = mo C ν ∧
  IsUnit y ∧ (∀ i, y * t i ∈ C.A) ∧ ∀ j n, C.co u j n ∈ T ∧ C.co v j n ∈ T ∧ C.co y j n ∈ T ∧ ∀ i, C.co (t i) j n ∈ T
end D
section E
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' d : ℕ} {R Ω κ F' : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F'] [Algebra Ω F'] {P : HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {S : Sv P r} {S' : Sv P r'} {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} (X' : ModelInDiscsAtInfinity M' τ' S'.C)
def D0 : HDiv Ω F' := ∑ j, Finsupp.single (X'.Q j 0) 1
def LineDatumHasDivisor (t : Fin (d + 1) → S'.K) (u : S'.K) (Δ : HDiv Ω F') : Prop := ∀ s E, IsPrincipalDivisorOf s E →
  (∀ n : ℕ, IsTwistedSectionAtLevel S'.C t u n (X'.ex s) ↔ 0 ≤ E + Δ + n • D0 X') ∧ ∀ j o, HasOrderAt₄ S'.C (X'.ex s * u) j o → (E + Δ) (X'.Q j 0) = o
def ExpansionIsSectionAtLevel (m : ℕ) (x : F') : Prop := IsTwistedSectionAtLevel (d := 0) S'.C 1 1 m (X'.ex x)
def IsJoinedLineData (W : DoubleSeries S S') {d' : ℕ} (t₁ : Fin (d + 1) → W.K) (t₂ : Fin (d' + 1) → W.K) (u₁ u₂ : W.K) (ν : Fin (r' + 1) → ℤ) : Prop :=
  IsLineDatum W.C {x | x ∈ S.C.A ∧ S.CoverSeriesCondition x} ρ t₁ u₁ 0 ∧ IsLineDatum W.C {x | x ∈ S.C.B ∧ S.CoverSeriesCondition x} ρ t₂ u₂ ν ∧ ∃ γ β : W.K, IsUnit γ ∧ β ∈ W.C.B ∧ (∃ β' ∈ W.C.B, β * β' = 1) ∧
    γ * u₁ = β * u₂ ∧ (∀ s, (∀ i, s * t₂ i ∈ W.C.A) ↔ ∀ i, s * γ * t₁ i ∈ W.C.A) ∧
    ∀ j n j' n', S.C.co (W.C.co γ j n) j' n' ∈ k.1 ∧ S.C.co (W.C.co (Ring.inverse γ) j n) j' n' ∈ k.1
end E
def ExponentialIdealsStatement : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (a : κ) (ε : ℤˣ) (E : El P b a ε) (W : DoubleSeries S S') (n : ℕ) (T : Fin n → Tm E S S') (α w : Fin n → W.K),
  (∀ i, (T i).ComparesIdealsNearOne W (α i) (w i)) → (∀ γ, S.C.h (∑ i, W.la (w i) γ) = 0) → ∃ (N d d' : ℕ) (t₁ : Fin (d + 1) → W.K) (t₂ : Fin (d' + 1) → W.K) (u₁ u₂ : W.K) (ν : _),
    0 < N ∧ IsJoinedLineData W t₁ t₂ u₁ u₂ ν ∧ ∀ j (z : Ω), ‖b.j z‖ < 1 → ∃ (k' : FinitePadicSubfield l) (e : S'.K), IsLineDatum S'.C k'.1 ρ (fun i => PT_ev W (t₂ i) j (b.j z)) (PT_ev W u₂ j (b.j z)) ν ∧
      U1 e ∧ (∀ j' m, S'.C.co e j' m ∈ k'.1) ∧ S'.C.toCe.cl e = N • ∑ i, (T i).ep j (b.j z) ∧
      ∀ s, (∀ i, s * PT_ev W (t₂ i) j 0 ∈ S'.C.A) ↔ ∀ i, s * e * PT_ev W (t₂ i) j (b.j z) ∈ S'.C.A
def TwoVariableSeriesStatementOne : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (d : ℕ) (k' : FinitePadicSubfield l) (t : Fin (d + 1) → S'.K) u ν, IsLineDatum S'.C k'.1 ρ t u ν → ∃ Δ, LineDatumHasDivisor X' t u Δ
def TwoVariableSeriesStatementTwo : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (d : ℕ) (k' : FinitePadicSubfield l) (t t' : Fin (d + 1) → S'.K) u u' ν (e : S'.K) Δ Δ', IsLineDatum S'.C k'.1 ρ t u ν → IsLineDatum S'.C k'.1 ρ t' u' ν →
  U1 e → (∀ j m, S'.C.co e j m ∈ k'.1) → (∀ s, (∀ i, s * t' i ∈ S'.C.A) ↔ ∀ i, s * e * t i ∈ S'.C.A) → LineDatumHasDivisor X' t u Δ → LineDatumHasDivisor X' t' u' Δ' →
  HDiv.deg Δ = HDiv.deg Δ' ∧ ∃ h, X'.io ⟨QuotientAddGroup.mk (Δ - Δ'), h⟩ - S'.C.toCe.cl e ∈ S'.C.toCe.G ρ
def LinearSystemOverCurveStatement : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (W : DoubleSeries S S') (d d' n n' m : ℕ)
    (t₁ : Fin (d + 1) → W.K) (t₂ : Fin (d' + 1) → W.K) u₁ u₂ ν (Si : Fin (r + 1) → Ω → ℕ → F' → Prop), IsJoinedLineData W t₁ t₂ u₁ u₂ ν →
  (∀ j z q s, Si j z q s ↔ IsTwistedSectionAtLevel S'.C (fun i => PT_ev W (t₂ i) j (b.j z)) (PT_ev W u₂ j (b.j z)) q (X'.ex s)) → (∀ j z, ‖b.j z‖ < 1 → ∃ s ≠ 0, Si j z n s) →
  ∃ (p p' : ℕ) (c : Fin p → Fin p' → F) (g : Fin p' → F') (Z : Set Ω) (o : Fin (r + 1) → Fin (r' + 1) → ℤ), Z.Finite ∧ ∀ j, ∀ z ∉ Z, ‖b.j z‖ < 1 →
    ∃ (s : F') (v : Fin p → Fin p' → Ω), s ≠ 0 ∧ Si j z n s ∧ (∀ j', HasOrderAt₄ S'.C (X'.ex s * PT_ev W u₂ j (b.j z)) j' (o j j')) ∧ (∀ i q, Val (X.Q j z) (c i q) (v i q)) ∧
      (∀ i, ∑ q, v i q • g q ≠ 0) ∧ ∀ x, x ∈ Submodule.span Ω (Set.range fun i => ∑ q, v i q • g q) ↔ ExpansionIsSectionAtLevel X' m x ∧ ∀ s', Si j z n' s' → ∃ q, ExpansionIsSectionAtLevel X' q (x * s' / s)
end PadicSections.G.LocalCurveModels.Q
