import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem grdOne2Rho6Gen_dep {L M F Lw : Type} [Field L] [Field M] [Algebra L M] [Field F] [Field Lw]
    [Algebra Lw F] (W : ValuationSubring M) (N : IntermediateField L M) [FiniteDimensional L N]
    (red : W →+* F)
    (hcomp : ∀ (c : L) (h : algebraMap L M c ∈ W), ∃ r : Lw, algebraMap Lw F r = red ⟨_, h⟩)
    (m : ℕ) (hm : Module.finrank L N < m) (a : Fin m → W) (ha : ∀ i, ((a i : W) : M) ∈ N) :
    ¬ LinearIndependent Lw (fun i => red (a i)) := by
  intro hli
  have hnot : ¬ LinearIndependent L (fun i => (⟨(a i : M), ha i⟩ : N)) := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot
  obtain ⟨g, hg, i0, hi0⟩ := hnot
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i0, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => W.valuation (algebraMap L M (g i))) hne
  have hgj : g j ≠ 0 := by
    intro h0
    have h1 := hj i0 (Finset.mem_univ _)
    rw [h0, map_zero, map_zero] at h1
    have h2 : W.valuation (algebraMap L M (g i0)) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (map_ne_zero _).2 hi0
    exact h2 (le_antisymm h1 zero_le)
  have hvj : 0 < W.valuation (algebraMap L M (g j)) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hgj
  have hc : ∀ i, algebraMap L M (g i / g j) ∈ W := by
    intro i
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_div₀, div_le_one₀ hvj]
    exact hj i (Finset.mem_univ _)
  choose r hr using fun i => hcomp (g i / g j) (hc i)
  have hsum : ∑ i, r i • red (a i) = 0 := by
    have e : ∑ i, (⟨_, hc i⟩ : W) * a i = 0 := by
      apply Subtype.ext
      have := congrArg (fun x : N => ((x : M) * algebraMap L M (g j)⁻¹)) hg
      simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, Finset.sum_mul,
        ZeroMemClass.coe_zero, zero_mul] at this
      rw [show ((0 : W) : M) = 0 from rfl, ← this]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_eq_mul_inv, Algebra.smul_def]
      ring
    have := congrArg red e
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← hr i, Algebra.smul_def]
  have := Fintype.linearIndependent_iff.1 hli r hsum j
  have h1 : algebraMap Lw F (r j) = 1 := by
    rw [hr j]
    have : (⟨_, hc j⟩ : W) = 1 := Subtype.ext (by simp [div_self hgj])
    rw [this, map_one]
  rw [this, map_zero] at h1
  exact zero_ne_one h1

theorem grdOne2Rho6Gen_fin {L M F Lw : Type} [Field L] [Field M] [Algebra L M] [Field F] [Field Lw]
    [Algebra Lw F] (W : ValuationSubring M) (N : IntermediateField L M) [FiniteDimensional L N]
    (red : W →+* F)
    (hcomp : ∀ (c : L) (h : algebraMap L M c ∈ W), ∃ r : Lw, algebraMap Lw F r = red ⟨_, h⟩)
    (T : IntermediateField Lw F) (hin : ∀ a : W, red a ∈ T) :
    ∃ s : Finset T, ∀ a : W, (a : M) ∈ N →
      (⟨red a, hin a⟩ : T) ∈ IntermediateField.adjoin Lw (s : Set T) := by
  classical
  let X : Set T := {x | ∃ a : W, (a : M) ∈ N ∧ (x : F) = red a}
  obtain ⟨b, hbX, hspan, hli⟩ := exists_linearIndependent Lw X
  have hfin : b.Finite := by
    by_contra hinf
    let e := (Set.Infinite.natEmbedding b hinf)
    let f : Fin (Module.finrank L N + 1) → b := fun i => e i
    have finj : Function.Injective f := fun i i' h => Fin.ext (e.injective h)
    have hx : ∀ i, ∃ a : W, (a : M) ∈ N ∧ (((f i : b) : T) : F) = red a := fun i => hbX (f i).2
    choose a ha hfa using hx
    have h1 : LinearIndependent Lw (fun i => ((f i : b) : T)) := hli.comp f finj
    have h2 : LinearIndependent Lw (fun i => (((f i : b) : T) : F)) :=
      h1.map' T.val.toLinearMap (LinearMap.ker_eq_bot.2 T.val.injective)
    have h3 : (fun i => (((f i : b) : T) : F)) = fun i => red (a i) := funext hfa
    rw [h3] at h2
    exact grdOne2Rho6Gen_dep W N red hcomp _ (Nat.lt_succ_self _) a ha h2
  refine ⟨hfin.toFinset, fun a haN => ?_⟩
  have hX : (⟨red a, hin a⟩ : T) ∈ X := ⟨a, haN, rfl⟩
  have hsp : (⟨red a, hin a⟩ : T) ∈ Submodule.span Lw b := by
    rw [hspan]; exact Submodule.subset_span hX
  have hle : Submodule.span Lw b ≤
      (IntermediateField.adjoin Lw ((hfin.toFinset : Finset T) : Set T)).toSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    intro y hy
    exact IntermediateField.subset_adjoin Lw _ (by simpa using hy)
  exact hle hsp

end G
end PadicSections
