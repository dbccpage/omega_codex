import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorBasis.SectionTimesThetas

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace SectionProduct

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω}

theorem sec_prod (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {R : ℕ} (b₁ b₂ : Fin R → T.M)
    (hb : ∀ i, T.IsFixedOverSubfield (k0 K k Ω) (b₁ i) ∧ T.IsFixedOverSubfield (k0 K k Ω) (b₂ i)) {n : ℕ} (hn : 2 ≤ n) {A : T.M}
    (hA : T.IsFixedOverSubfield (k0 K k Ω) A) {F : T.M → Ω} (hF : F ∈ T.Sec (k0 K k Ω) n A) (s : Finset (Fin R)) :
    (fun X => F X * ∏ i ∈ s, (T.ϑ (X + b₁ i) * T.ϑ (X + b₂ i))) ∈
      T.Sec (k0 K k Ω) (n + 2 * s.card) (A + ∑ i ∈ s, (b₁ i + b₂ i)) := by
  have hk : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have hS := Products₂.s0a p K k Ω hp hU h T hT _ hk
  induction s using Finset.induction_on with
  | empty => simpa using hF
  | insert j s hj ih =>
    have hAs : T.IsFixedOverSubfield (k0 K k Ω) (A + ∑ i ∈ s, (b₁ i + b₂ i)) := by
      refine GenericFixedTheta.fixedPoint_add hA ?_
      intro σ hσ
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl (fun i _ => by
        rw [smul_add, (hb i).1 σ hσ, (hb i).2 σ hσ])
    have h1 := hS.2.2.1 _ _ (b₁ j) _ (by omega) hAs (hb j).1 ih
    have h2 := hS.2.2.1 _ _ (b₂ j) _ (by omega) (GenericFixedTheta.fixedPoint_add hAs (hb j).1) (hb j).2 h1
    rw [Finset.card_insert_of_notMem hj, Finset.sum_insert hj]
    have e1 : n + 2 * s.card + 1 + 1 = n + 2 * (s.card + 1) := by ring
    have e2 : A + ∑ i ∈ s, (b₁ i + b₂ i) + b₁ j + b₂ j = A + (b₁ j + b₂ j + ∑ i ∈ s, (b₁ i + b₂ i)) := by
      abel
    rw [e1, e2] at h2
    convert h2 using 2 with X
    rw [Finset.prod_insert hj]
    ring

end SectionProduct

end PadicSections.G.Mv
