import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FieldOfDefinition.SubspaceDescent

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties.FixedFieldStableSpan

open Module PadicSections.G.EchelonPivots PadicSections.G.CoordinateSeparation PadicSections.G.SpanDescent

variable {K Ω M ι : Type} [Field K] [Field Ω] [Algebra K Ω] [AddCommGroup M] [Module Ω M]
  {b : ι → M} (hb : LinearIndependent Ω b)

def fixF (σ : Ω ≃ₐ[K] Ω) : IntermediateField K Ω where
  carrier := {a | σ a = a}
  mul_mem' := by
    intro a c ha hc
    simp only [Set.mem_setOf_eq] at *
    rw [map_mul, ha, hc]
  one_mem' := map_one σ
  add_mem' := by
    intro a c ha hc
    simp only [Set.mem_setOf_eq] at *
    rw [map_add, ha, hc]
  zero_mem' := map_zero σ
  algebraMap_mem' := fun c => σ.commutes c
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rw [map_inv₀, ha]

theorem mem_fixF (σ : Ω ≃ₐ[K] Ω) (a : Ω) : a ∈ fixF σ ↔ σ a = a := Iff.rfl

theorem coord (σ : Ω ≃ₐ[K] Ω) (τ : M →+ M) (hτs : ∀ (c : Ω) (x : M), τ (c • x) = σ c • τ x)
    (hτb : ∀ i, τ (b i) = b i) {x : M} (hx : x ∈ Submodule.span Ω (Set.range b)) :
    ∃ h : τ x ∈ Submodule.span Ω (Set.range b),
      ∀ i, hb.repr ⟨τ x, h⟩ i = σ (hb.repr ⟨x, hx⟩ i) := by
  set l := hb.repr ⟨x, hx⟩ with hldef
  have hl : Finsupp.linearCombination Ω b l = x := hb.linearCombination_repr ⟨x, hx⟩
  set l' : ι →₀ Ω := l.mapRange σ (map_zero σ) with hl'def
  have hl' : Finsupp.linearCombination Ω b l' = τ x := by
    rw [← hl, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, hl'def,
      Finsupp.sum_mapRange_index (fun i => zero_smul Ω (b i))]
    simp only [Finsupp.sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hτs, hτb]
  have hmem : τ x ∈ Submodule.span Ω (Set.range b) := by
    rw [← hl']
    rw [← Finsupp.range_linearCombination]
    exact LinearMap.mem_range_self _ _
  refine ⟨hmem, fun i => ?_⟩
  have := hb.repr_eq (x := ⟨τ x, hmem⟩) hl'
  rw [this, hl'def, Finsupp.mapRange_apply]

theorem stable_spanned (U : Submodule Ω M) [FiniteDimensional Ω U]
    (hU : U ≤ Submodule.span Ω (Set.range b)) (σ : Ω ≃ₐ[K] Ω) (τ : M →+ M)
    (hτs : ∀ (c : Ω) (x : M), τ (c • x) = σ c • τ x) (hτb : ∀ i, τ (b i) = b i)
    (hst : ∀ x ∈ U, τ x ∈ U) :
    U = Submodule.span Ω ((U : Set M) ∩ FbG hb (fixF σ)) := by
  rw [span_iff hb U]
  obtain ⟨T, _, a, hbij⟩ := pivots (coordinateFunctional₂ hb U hU) (eq_zero_of_crd_eq_zero hb U hU)
  set ψ : U →ₗ[Ω] (T → Ω) := LinearMap.pi fun t => coordinateFunctional₂ hb U hU (a t) with hψdef
  let e := LinearEquiv.ofBijective ψ hbij
  let u : T → U := fun t => e.symm (Pi.single t 1)
  have hψu : ∀ t, ψ (u t) = Pi.single t 1 := fun t => e.apply_symm_apply _
  have key : ∀ t, ((u t : U) : M) ∈ FbG hb (fixF σ) := by
    intro t
    have hx := hU (u t).2
    obtain ⟨h', hcoord⟩ := coord hb σ τ hτs hτb hx
    have hτU : τ (u t) ∈ U := hst _ (u t).2
    let v : U := ⟨τ (u t), hτU⟩
    have hψv : ψ v = ψ (u t) := by
      funext s
      have h1 : ψ v s = hb.repr ⟨τ (u t), h'⟩ (a s) := rfl
      have h2 : ψ (u t) s = hb.repr ⟨(u t : M), hx⟩ (a s) := rfl
      rw [h1, hcoord, ← h2, hψu]
      by_cases hst' : s = t
      · subst hst'; simp
      · simp [Pi.single_apply, hst']
    have hv : v = u t := hbij.1 hψv
    have hval : τ (u t) = (u t : M) := congrArg Subtype.val hv
    refine ⟨hx, fun i => ?_⟩
    rw [mem_fixF, ← hcoord i]
    congr 2
    exact Subtype.ext hval
  rw [eq_top_iff]
  have hfun : ⇑((Pi.basisFun Ω T).map e.symm) = u := funext fun t => by simp [u]
  have hbas : Submodule.span Ω (Set.range u) = ⊤ := by
    rw [← hfun]
    exact ((Pi.basisFun Ω T).map e.symm).span_eq
  rw [← hbas]
  exact Submodule.span_mono (by rintro _ ⟨t, rfl⟩; exact key t)

end PadicSections.G.ThetaVarieties.FixedFieldStableSpan
