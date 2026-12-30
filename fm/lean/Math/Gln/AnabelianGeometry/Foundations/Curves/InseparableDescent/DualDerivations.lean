import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def U1P : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
    ∀ L : Subfield k, SL p L → IsSeparableOverFinitelyGenerated L →
    ∃ (r : ℕ) (x : Fin r → k) (Dd : Fin r → Ω → Ω), (∀ i, x i ∈ L) ∧ (∀ i, DerOn (iO L) (Dd i)) ∧
      (∀ i j, Dd i (algebraMap k Ω (x j)) = if i = j then 1 else 0) ∧
      (∀ i, ∀ c ∈ iO (Lpw p 1 L), Dd i c = 0) ∧
      (∀ E : Ω → Ω, DerOn (iO L) E → (∀ j, E (algebraMap k Ω (x j)) = 0) →
        (∀ c ∈ iO (Lpw p 1 L), E c = 0) → ∀ c ∈ iO L, E c = 0) ∧
      (∀ c ∈ L, ∃ a : (Fin r → Fin p) → k, (∀ α, a α ∈ Lpw p 1 L) ∧
        c = ∑ α, a α * ∏ i, x i ^ (α i : ℕ))

def U1L : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω,
    C.IsCurveModel → 2 ≤ C.g → ∀ (L : Subfield k) (F₁ : Subfield C.F), SL p L → IsFormOver₂ C L F₁ →
    ∀ D : Ω → Ω, DerOn (iO L) D →
    (∀ (Δ : CoordinateDerivation₂ C) (ks : C.F → Ω), IsKodairaSpencerMapAlongForm Δ L F₁ D ks → ∀ q ∈ B.LSp (2 • Δ.K₀), ks q = 0) →
    ∃ δ : C.F → C.F, DerOn F₁ δ ∧ (∀ b ∈ iO L, δ (algebraMap Ω C.F b) = algebraMap Ω C.F (D b)) ∧
      ∀ V : C.CurvePlace₂, ∀ f ∈ F₁, f ∈ V.1 → δ f ∈ V.1

def U1U : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω,
    C.IsCurveModel → 2 ≤ C.g → ∀ (L : Subfield k) (F₁ : Subfield C.F), SL p L → IsFormOver₂ C L F₁ →
    ∀ δ : C.F → C.F, DerOn F₁ δ → (∀ b ∈ iO L, δ (algebraMap Ω C.F b) = 0) →
    (∀ V : C.CurvePlace₂, ∀ f ∈ F₁, f ∈ V.1 → δ f ∈ V.1) → ∀ f ∈ F₁, δ f = 0

def U1T : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω,
    C.IsCurveModel → ∀ (L : Subfield k) (F₁ : Subfield C.F), SL p L → IsFormOver₂ C L F₁ →
    ∀ (r : ℕ) (x : Fin r → k) (δ : Fin r → C.F → C.F), (∀ i, x i ∈ L) →
    (∀ c ∈ L, ∃ a : (Fin r → Fin p) → k, (∀ α, a α ∈ Lpw p 1 L) ∧
        c = ∑ α, a α * ∏ i, x i ^ (α i : ℕ)) →
    (∀ i, DerOn F₁ (δ i)) → (∀ i j, δ i (algebraMap k C.F (x j)) = if i = j then 1 else 0) →
    (∀ i, ∀ c ∈ Lpw p 1 L, δ i (algebraMap k C.F c) = 0) →
    (∀ i j, ∀ f ∈ F₁, δ i (δ j f) = δ j (δ i f)) → (∀ i, ∀ f ∈ F₁, (δ i)^[p] f = 0) →
    (∀ i, ∀ V : C.CurvePlace₂, ∀ f ∈ F₁, f ∈ V.1 → δ i f ∈ V.1) →
    ∃ F' ≤ F₁, IsFormOver₂ C (Lpw p 1 L) F'

def DerivationPthIterate : Prop :=
  ∀ (R : Type) [Field R] (p : ℕ), p.Prime → CharP R p → ∀ (S : Subfield R) (δ : R → R),
    DerOn S δ → DerOn S (δ^[p])

end PadicSections.G.Mv

namespace PadicSections.G.DerivationOnSubset

open PadicSections.G.Mv

theorem derOn_zero {R : Type} [Field R] {S : Subfield R} {δ : R → R} (h : DerOn S δ) : δ 0 = 0 := by
  have := (h 0 S.zero_mem 0 S.zero_mem).2.1
  simp only [add_zero] at this
  exact left_eq_add.1 this

theorem derOn_one {R : Type} [Field R] {S : Subfield R} {δ : R → R} (h : DerOn S δ) : δ 1 = 0 := by
  have := (h 1 S.one_mem 1 S.one_mem).2.2
  simp only [mul_one, one_mul] at this
  exact left_eq_add.1 this

theorem derOn_comm {R : Type} [Field R] {S : Subfield R} {δ δ' : R → R} (h : DerOn S δ)
    (h' : DerOn S δ') : DerOn S (fun f => δ (δ' f) - δ' (δ f)) := by
  intro a ha b hb
  have ha1 := (h a ha a ha).1
  have ha2 := (h' a ha a ha).1
  have hb1 := (h b hb b hb).1
  have hb2 := (h' b hb b hb).1
  refine ⟨sub_mem ((h _ ha2 _ ha2).1) ((h' _ ha1 _ ha1).1), ?_, ?_⟩
  · dsimp only
    rw [(h' a ha b hb).2.1, (h a ha b hb).2.1, (h _ ha2 _ hb2).2.1, (h' _ ha1 _ hb1).2.1]; ring
  · dsimp only
    rw [(h' a ha b hb).2.2, (h a ha b hb).2.2]
    rw [(h _ (S.mul_mem ha hb2) _ (S.mul_mem hb ha2)).2.1, (h' _ (S.mul_mem ha hb1) _ (S.mul_mem hb ha1)).2.1]
    rw [(h a ha _ hb2).2.2, (h b hb _ ha2).2.2, (h' a ha _ hb1).2.2, (h' b hb _ ha1).2.2]
    ring

end PadicSections.G.DerivationOnSubset
