import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.LineTransfer
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

def SpanningRowsAtPoint : Prop := ∀ (l f r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (m n' q q' q'' G0 : ℕ), (∀ p ∈ S'.D.Γ, p.2 < G0) →
  ∀ (μ : PoleGeneratorIndex S'.D m → PoleGeneratorIndex S'.D q → PoleGeneratorIndex S'.D q'' → Ω) (μ' : PoleGeneratorIndex S'.D q → PoleGeneratorIndex S'.D q' → PoleGeneratorIndex S'.D q'' → Ω),
  (∀ a b, PoleGenerator X' m a * PoleGenerator X' q b = GeneratorCombination X' q'' (μ a b)) → (∀ a b, PoleGenerator X' q a * PoleGenerator X' q' b = GeneratorCombination X' q'' (μ' a b)) →
  ∀ KEm : Set (PoleGeneratorIndex S'.D m → Ω), (∀ x, ExpansionIsSectionAtLevel X' m x ↔ ∃ ξ ∈ KEm, x = GeneratorCombination X' m ξ) →
  ∀ (U : S'.K) (o : Fin (r' + 1) → ℤ), (∀ j', (m : ℤ) + n' + o j' ≤ q') →
  ∀ (Si' : F' → Prop) (K' : Set (PoleGeneratorIndex S'.D q → Ω)), (∀ s', Si' s' ↔ ∃ σ' ∈ K', s' = GeneratorCombination X' q σ') →
    (∀ s', Si' s' → X'.ex s' ∈ S'.C.A ∧ X'.ex s' * U * mo S'.C (fun _ => (n' : ℤ)) ∈ S'.C.B) →
  ∀ σ : PoleGeneratorIndex S'.D q → Ω, GeneratorCombination X' q σ ≠ 0 → (∀ j', HasOrderAt₄ S'.C (X'.ex (GeneratorCombination X' q σ) * U) j' (o j')) →
  ∀ (p : ℕ) (w : Fin p → PoleGeneratorIndex S'.D m → Ω), LinearIndependent Ω w →
    (Submodule.span Ω (Set.range w) : Set (PoleGeneratorIndex S'.D m → Ω)) = {ξ | ξ ∈ KEm ∧ ∀ σ' ∈ K', ∃ x' : PoleGeneratorIndex S'.D q' → Ω, ∀ c, ∑ a, ∑ b, μ a b c * ξ a * σ' b = ∑ a, ∑ b, μ' a b c * σ a * x' b} →
  (∀ i, ∑ a, w i a • PoleGenerator X' m a ≠ 0) ∧ ∀ x, x ∈ Submodule.span Ω (Set.range fun i => ∑ a, w i a • PoleGenerator X' m a) ↔
    ExpansionIsSectionAtLevel X' m x ∧ ∀ s', Si' s' → ∃ q₀, ExpansionIsSectionAtLevel X' q₀ (x * s' / GeneratorCombination X' q σ)

def SpanningRowsGeneric : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (W : DoubleSeries S S') (d d' n n' m : ℕ)
    (t₁ : Fin (d + 1) → W.K) (t₂ : Fin (d' + 1) → W.K) u₁ u₂ ν (Si : Fin (r + 1) → Ω → ℕ → F' → Prop), IsJoinedLineData W t₁ t₂ u₁ u₂ ν →
  (∀ j z q s, Si j z q s ↔ IsTwistedSectionAtLevel S'.C (fun i => PT_ev W (t₂ i) j (b.j z)) (PT_ev W u₂ j (b.j z)) q (X'.ex s)) → (∀ j z, ‖b.j z‖ < 1 → ∃ s ≠ 0, Si j z n s) →
  ∃ (q q' q'' G0 : ℕ) (μ : PoleGeneratorIndex S'.D m → PoleGeneratorIndex S'.D q → PoleGeneratorIndex S'.D q'' → Ω) (μ' : PoleGeneratorIndex S'.D q → PoleGeneratorIndex S'.D q' → PoleGeneratorIndex S'.D q'' → Ω)
    (KEm : Set (PoleGeneratorIndex S'.D m → Ω)) (o : Fin (r' + 1) → ℤ) (p : ℕ) (c : Fin p → PoleGeneratorIndex S'.D m → F) (Z : Set Ω),
  (∀ p ∈ S'.D.Γ, p.2 < G0) ∧ (∀ a b, PoleGenerator X' m a * PoleGenerator X' q b = GeneratorCombination X' q'' (μ a b)) ∧ (∀ a b, PoleGenerator X' q a * PoleGenerator X' q' b = GeneratorCombination X' q'' (μ' a b)) ∧
  (∀ x, ExpansionIsSectionAtLevel X' m x ↔ ∃ ξ ∈ KEm, x = GeneratorCombination X' m ξ) ∧ (∀ j', (m : ℤ) + n' + o j' ≤ q') ∧ Z.Finite ∧
  ∀ j, ∀ z ∉ Z, ‖b.j z‖ < 1 → ∃ (K' : Set (PoleGeneratorIndex S'.D q → Ω)) (σ : PoleGeneratorIndex S'.D q → Ω) (w : Fin p → PoleGeneratorIndex S'.D m → Ω),
    (∀ s', Si j z n' s' ↔ ∃ σ' ∈ K', s' = GeneratorCombination X' q σ') ∧
    (∀ s', Si j z n' s' → X'.ex s' ∈ S'.C.A ∧ X'.ex s' * PT_ev W u₂ j (b.j z) * mo S'.C (fun _ => (n' : ℤ)) ∈ S'.C.B) ∧
    GeneratorCombination X' q σ ≠ 0 ∧ Si j z n (GeneratorCombination X' q σ) ∧ (∀ j', HasOrderAt₄ S'.C (X'.ex (GeneratorCombination X' q σ) * PT_ev W u₂ j (b.j z)) j' (o j')) ∧
    (∀ i a, Val (X.Q j z) (c i a) (w i a)) ∧ LinearIndependent Ω w ∧
    (Submodule.span Ω (Set.range w) : Set (PoleGeneratorIndex S'.D m → Ω)) = {ξ | ξ ∈ KEm ∧ ∀ σ' ∈ K', ∃ x' : PoleGeneratorIndex S'.D q' → Ω, ∀ c, ∑ a, ∑ b, μ a b c * ξ a * σ' b = ∑ a, ∑ b, μ' a b c * σ a * x' b}

theorem sy_of_spanningRows (hZ : SpanningRowsAtPoint) (hC : SpanningRowsGeneric) : LinearSystemOverCurveStatement := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b S S' F' _ _ M' τ' X' F _ _ M τ X W d d' n n' m t₁ t₂ u₁ u₂ ν Si hTw hSi hex
  obtain ⟨q, q', q'', G0, μ, μ', KEm, o, p, c, Z, hG0, hμ, hμ', hKEm, hoq, hZf, hpt⟩ :=
    hC l f r r' k ρ R Ω κ P b S S' F' M' τ' X' F M τ X W d d' n n' m t₁ t₂ u₁ u₂ ν Si hTw hSi hex
  let e := Fintype.equivFin (PoleGeneratorIndex S'.D m)
  refine ⟨p, Fintype.card (PoleGeneratorIndex S'.D m), fun i a => c i (e.symm a), fun a => PoleGenerator X' m (e.symm a), Z, fun _ => o, hZf, ?_⟩
  intro j z hz hz1
  obtain ⟨K', σ, w, hK', hK'2, hσ0, hσS, hσo, hval, hw, hspan⟩ := hpt j z hz hz1
  obtain ⟨hnz, hiff⟩ := hZ l f r' k ρ R Ω κ P b S' F' M' τ' X' m n' q q' q'' G0 hG0 μ μ' hμ hμ' KEm hKEm (PT_ev W u₂ j (b.j z)) o hoq
    (Si j z n') K' hK' hK'2 σ hσ0 hσo p w hw hspan
  have hsum : ∀ i, (∑ a, w i (e.symm a) • PoleGenerator X' m (e.symm a)) = ∑ a, w i a • PoleGenerator X' m a := fun i =>
    Equiv.sum_comp e.symm (fun a => w i a • PoleGenerator X' m a)
  refine ⟨GeneratorCombination X' q σ, fun i a => w i (e.symm a), hσ0, hσS, hσo, fun i a => hval i _, fun i => by rw [hsum]; exact hnz i, fun x => ?_⟩
  have hf : (fun i => ∑ a, w i (e.symm a) • PoleGenerator X' m (e.symm a)) = fun i => ∑ a, w i a • PoleGenerator X' m a := funext hsum
  rw [hf]; exact hiff x
end PadicSections.G.LocalCurveModels.Q
