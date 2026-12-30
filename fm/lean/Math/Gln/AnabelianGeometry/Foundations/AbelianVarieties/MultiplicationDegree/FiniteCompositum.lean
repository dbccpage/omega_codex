import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.AlgebraicOverCoordinates
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.FiniteGeneration

noncomputable section

open Classical

namespace PadicSections.G.SectionPowerFiniteSup

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree IntermediateField

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem pow_mem_sections_zero {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (f : T.M → Ω) (n : ℕ) (hn : 2 ≤ n) (hf : f ∈ T.Sec (k0 K k Ω) n 0) :
    ∀ e : ℕ, 1 ≤ e → (fun Y => f Y ^ e) ∈ T.Sec (k0 K k Ω) (n * e) 0 := by
  have hC : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have hF0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  intro e he
  induction e, he using Nat.le_induction with
  | base => simpa using hf
  | succ e he ih =>
    have hl : 2 ≤ n * e := le_trans hn (Nat.le_mul_of_pos_right n he)
    have := (Products₂.s0a p K k Ω hp hU h T hT (k0 K k Ω) hC).2.1 (n * e) n 0 0 _ _ hl hn hF0 hF0 ih hf
    rw [add_zero, show n * e + n = n * (e + 1) by ring] at this
    convert this using 1
    funext Y
    simp [pow_succ]

theorem fin_sup (F G k' : IntermediateField K Ω) (hk : k' ≤ F) (hG : G.FG)
    (halg : ∀ a ∈ G, IsAlgebraic F a) (hle : F ≤ k' ⊔ G) : relfinrank F (k' ⊔ G) ≠ 0 := by
  obtain ⟨t, htf, ht⟩ := fg_def.1 hG
  have hext : extendScalars hle = adjoin F t := by
    apply le_antisymm
    · intro x hx
      rw [mem_extendScalars] at hx
      have h3 : k' ⊔ G ≤ (adjoin F t).restrictScalars K := by
        refine sup_le ?_ ?_
        · intro c hc
          exact (adjoin F t).algebraMap_mem ⟨c, hk hc⟩
        · rw [← ht, adjoin_le_iff]
          intro z hz
          exact subset_adjoin F t hz
      exact h3 hx
    · rw [adjoin_le_iff]
      intro z hz
      rw [SetLike.mem_coe, mem_extendScalars]
      apply le_sup_right (a := k')
      rw [← ht]
      exact subset_adjoin K t hz
  have : Finite t := htf.to_subtype
  have hfd : FiniteDimensional F (adjoin F t) := by
    apply finiteDimensional_adjoin
    intro z hz
    apply (halg z _).isIntegral
    rw [← ht]
    exact subset_adjoin K t hz
  rw [relfinrank_eq_finrank_of_le hle, hext]
  exact Module.finrank_pos.ne'

end PadicSections.G.SectionPowerFiniteSup
