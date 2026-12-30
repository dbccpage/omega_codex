import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.RationalValueGroup
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.ResidueFieldSpan

noncomputable section

namespace PadicSections
namespace H

open B Polynomial

section
variable {E FE : Type} [Field E] [Field FE] [Algebra E FE] [Algebra (RatFunc E) FE]
  [IsScalarTower E (RatFunc E) FE] [FiniteDimensional (RatFunc E) FE]

theorem one_le_place_deg₄ (V : HPlace E FE)
    (hX : V.1.valuation (algebraMap (RatFunc E) FE RatFunc.X) ≤ 1) : 1 ≤ V.deg := by
  classical
  obtain ⟨p, hpm, hirr, hdvd, -, -⟩ := exists_irreducible_generating_ratFunc_values V hX
  set v := V.1.valuation
  let PI : ℕ → Prop := fun s => ∃ b : Fin s → FE, (∀ j, b j ∈ V.1) ∧
    ∀ q : Fin s → E[X], v (∑ j, PolynomialToFunField (q j) * b j) < 1 → ∀ j, p ∣ q j
  have hPI0 : PI 0 := ⟨Fin.elim0, fun j => j.elim0, fun _ _ j => j.elim0⟩
  have hbd : ∀ s, PI s → s ≤ Module.finrank (RatFunc E) FE := fun s ⟨b, _, hb⟩ =>
    card_le_finrank_of_residue_independent V hirr b hb
  set s₀ := Nat.findGreatest PI (Module.finrank (RatFunc E) FE)
  have hs₀ : PI s₀ := Nat.findGreatest_spec (Nat.zero_le _) hPI0
  have hns : ¬ PI (s₀ + 1) := by
    by_cases h : s₀ + 1 ≤ Module.finrank (RatFunc E) FE
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) h
    · exact fun hP => h (hbd _ hP)
  obtain ⟨b, hbV, hb⟩ := hs₀
  have hmax : ∀ a : FE, a ∈ V.1 → ∃ q : Fin (s₀ + 1) → E[X],
      v (∑ j, PolynomialToFunField (q j) * (Fin.snoc b a : Fin (s₀ + 1) → FE) j) < 1 ∧ ∃ j, ¬ p ∣ q j := by
    intro a ha
    by_contra hno
    push Not at hno
    refine hns ⟨Fin.snoc b a, fun j => ?_, hno⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using ha
    · simpa using hbV j
  set W := Submodule.span E (Set.range fun ij : Fin p.natDegree × Fin s₀ =>
    algebraMap (RatFunc E) FE RatFunc.X ^ (ij.1 : ℕ) * b ij.2)
  have hXV : algebraMap (RatFunc E) FE RatFunc.X ∈ V.1 := (V.1.valuation_le_one_iff _).1 hX
  have hW : W ≤ V.ring := by
    rw [Submodule.span_le]
    rintro _ ⟨ij, rfl⟩
    show _ ∈ V.1
    exact V.1.mul_mem _ _ (V.1.pow_mem hXV _) (hbV _)
  set N := (V.max).comap V.ring.subtype
  let φ : W →ₗ[E] V.ring ⧸ N := N.mkQ.comp (Submodule.inclusion hW)
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective N x
    obtain ⟨y, hy, hvy⟩ := integral_mem_span_mod_maximalIdeal V hX hpm hirr hdvd b hbV hb hmax a.1 a.2
    refine ⟨⟨y, hy⟩, ?_⟩
    simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    change V.1.valuation (y - a.1) < 1
    rw [Valuation.map_sub_swap]
    exact hvy
  have : FiniteDimensional E W := FiniteDimensional.span_of_finite E (Set.finite_range _)
  have : Module.Finite E (V.ring ⧸ N) := Module.Finite.of_surjective φ hsurj
  have : Nontrivial (V.ring ⧸ N) := by
    refine ⟨⟨N.mkQ ⟨1, V.1.one_mem⟩, 0, fun h => ?_⟩⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
    change v 1 < 1 at h
    rw [map_one] at h
    exact lt_irrefl _ h
  unfold HPlace.deg
  exact Module.finrank_pos

end
end H
end PadicSections
