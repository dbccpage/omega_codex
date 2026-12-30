import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.IndependenceOverRationalFunctions

noncomputable section

universe u

namespace PadicSections
namespace K

open B V Polynomial

variable {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F] [Algebra E F]
  {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem exists_goodFamily_spanning (G : GoodRed E O F Fb) : RDimCut_Family G := by
  intro hN
  classical
  obtain ⟨x, hxA, hxt, hpos, heq⟩ := hN
  set Ex := IntermediateField.adjoin E ({x} : Set F) with hEx
  set Kb := IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb) with hKb
  set n := Module.finrank Ex F with hn
  have : FiniteDimensional Ex F := Module.finite_of_finrank_pos hpos
  have : FiniteDimensional Kb Fb := Module.finite_of_finrank_pos (by rw [← heq]; exact hpos)
  let yb : Module.Basis (Fin n) Kb Fb := Module.finBasisOfFinrankEq Kb Fb heq.symm
  choose yA hyA using fun j => G.res_surj (yb j)
  let y : Fin n → F := fun j => (yA j : F)
  have hyred : ∀ j, G.red (y j) = yb j := fun j => by
    rw [Defs_red_mem G (yA j).2]; exact hyA j
  have hpow : ∀ a : ℕ, G.red (x ^ a) = G.red x ^ a := by
    intro a
    induction a with
    | zero =>
      rw [pow_zero, pow_zero, Defs_red_mem G (one_mem _)]
      exact map_one G.res
    | succ a ih =>
      rw [pow_succ, pow_succ, reduction_mul_of_mem G (pow_mem hxA _) hxA, ih]
  let b : ℕ × Fin n → F := fun p => x ^ p.1 * y p.2
  have hbA : ∀ p, b p ∈ G.A := fun p => mul_mem (pow_mem hxA _) (yA p.2).2
  have hbred : ∀ p, G.red (b p) = G.red x ^ p.1 * yb p.2 := by
    intro p
    rw [reduction_mul_of_mem G (pow_mem hxA _) (yA p.2).2, hyred, hpow]
  have hgood : RDimCut_Good G b := by
    refine ⟨hbA, ?_⟩
    have h0 := linearIndependent_pow_of_transcendental₈ hxt
    have h1 : LinearIndependent (IsLocalRing.ResidueField O)
        (fun a : ℕ => (IntermediateField.AdjoinSimple.gen _ (G.red x) : Kb) ^ a) := by
      refine LinearIndependent.of_comp Kb.val.toLinearMap ?_
      have e : ⇑Kb.val.toLinearMap ∘
          (fun a : ℕ => (IntermediateField.AdjoinSimple.gen _ (G.red x) : Kb) ^ a) =
          fun a : ℕ => G.red x ^ a := by
        ext a
        simp
      rw [e]
      exact h0
    have h2 := linearIndependent_smul h1 yb.linearIndependent
    have e2 : (fun p : ℕ × Fin n =>
        (IntermediateField.AdjoinSimple.gen _ (G.red x) : Kb) ^ p.1 • yb p.2) =
        fun p => G.red (b p) := by
      ext p
      rw [hbred, Algebra.smul_def, IntermediateField.algebraMap_apply]
      simp
    rw [← e2]
    exact h2
  refine ⟨ℕ × Fin n, b, hgood, ?_⟩
  have hind : LinearIndependent E b := goodFamily_linearIndependent G hgood
  have hyind := linearIndependent_adjoin_of_pow_mul₃ x y hind
  have hspan : Submodule.span Ex (Set.range y) = ⊤ :=
    hyind.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin n).trans rfl)
  have hden : ∀ f : F, ∃ q : E[X], aeval x q ≠ 0 ∧
      aeval x q * f ∈ Submodule.span E (Set.range b) := by
    intro f
    have hf : f ∈ Submodule.span Ex (Set.range y) := by rw [hspan]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ex).1 hf
    obtain ⟨q, hq, hP⟩ := exists_common_denominator_aeval₂ x (P := fun f => ∃ p : E[X], aeval x p = f)
      (fun q f ⟨p, hp⟩ => ⟨q * p, by rw [map_mul, hp]⟩) Finset.univ (fun j => (c j : F))
      (fun j _ => by
        obtain ⟨q, hq, p, hp⟩ := exists_aeval_mul_eq_aeval_of_mem_adjoin x (c j).2
        exact ⟨q, hq, p, hp⟩)
    refine ⟨q, hq, ?_⟩
    rw [← hc, Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨p, hp⟩ := hP j (Finset.mem_univ j)
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, ← mul_assoc, ← hp]
    have := aeval_mul_mem_span_pow_mul x y p (Submodule.subset_span ⟨(0, j), rfl⟩)
    simpa using this
  intro L hL
  let bL := Module.finBasis E L
  obtain ⟨q, hq, hP⟩ := exists_common_denominator_aeval₂ x (P := fun f => f ∈ Submodule.span E (Set.range b))
    (fun q f hf => aeval_mul_mem_span_pow_mul x y q hf) Finset.univ (fun i => (bL i : F))
    (fun i _ => hden _)
  refine ⟨aeval x q, hq, fun f hf => ?_⟩
  have hf' : f = ∑ i, bL.repr ⟨f, hf⟩ i • (bL i : F) := by
    have := congrArg Subtype.val (bL.sum_repr ⟨f, hf⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  rw [hf', Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_smul_comm]
  exact Submodule.smul_mem _ _ (hP i (Finset.mem_univ i))

end K
end PadicSections
