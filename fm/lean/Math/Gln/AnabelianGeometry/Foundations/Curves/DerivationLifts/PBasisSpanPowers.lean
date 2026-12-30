import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.CommonDenominator

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_linearMap_sum_smul_ne_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
    (L : IntermediateField K Ω) {ι : Type} [Fintype ι] (u : ι → Ω) (z : ι → C.F)
    (hne : ∑ i, u i • z i ≠ 0) : ∃ π : Ω →ₗ[L] L, ∑ i, ((π (u i) : L) : Ω) • z i ≠ 0 := by
  set W : Submodule L Ω := Submodule.span L (Set.range u)
  have : FiniteDimensional L W := FiniteDimensional.span_of_finite L (Set.finite_range u)
  have : Module.Free L W := Module.Free.of_divisionRing L W
  set b := Module.finBasis L W
  have hg : ∀ s, ∃ g : Ω →ₗ[L] L, g.comp W.subtype = b.coord s :=
    fun s => LinearMap.exists_extend (b.coord s)
  choose g hg using hg
  have huW : ∀ i, u i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hexp : ∀ i, u i = ∑ s, ((g s (u i) : L) : Ω) * (b s : Ω) := by
    intro i
    have h1 := b.sum_repr ⟨u i, huW i⟩
    have h2 : ∀ s, g s (u i) = b.repr ⟨u i, huW i⟩ s := fun s => by
      have := LinearMap.congr_fun (hg s) ⟨u i, huW i⟩
      simpa using this
    have h3 := congrArg Subtype.val h1
    rw [Submodule.coe_sum] at h3
    calc u i = ((⟨u i, huW i⟩ : W) : Ω) := rfl
      _ = _ := h3.symm
      _ = _ := ?_
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Submodule.coe_smul, h2 s, Algebra.smul_def]
    rfl
  by_contra hall
  push Not at hall
  apply hne
  calc ∑ i, u i • z i = ∑ i, ∑ s, (b s : Ω) • (((g s (u i) : L) : Ω) • z i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        conv_lhs => rw [hexp i]
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [smul_smul, mul_comm]
    _ = ∑ s, (b s : Ω) • ∑ i, ((g s (u i) : L) : Ω) • z i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.smul_sum]
    _ = 0 := Finset.sum_eq_zero (fun s _ => by rw [hall (g s), smul_zero])

theorem isPBasisCombination_pow {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {p : ℕ}
    {t : C.F} {L : IntermediateField K Ω} (hp : 0 < p) (ht : t ∈ C.FunctionSubfieldOver L) {x : C.F}
    (hx : IsPBasisCombination C p t L x) (n : ℕ) : IsPBasisCombination C p t L (x ^ n) := by
  induction n with
  | zero =>
    have := isPBasisCombination_algebraMap (C := C) (t := t) (L := L) 1 L.one_mem hp
    simpa using this
  | succ n ih => rw [pow_succ]; exact isPBasisCombination_mul ht ih hx

end PadicSections.G.Mv
