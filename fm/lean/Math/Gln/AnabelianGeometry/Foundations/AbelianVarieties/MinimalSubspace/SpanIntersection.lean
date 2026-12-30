import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.SpanFieldIntersection

variable {K Ω X : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem smul_fun_apply (L : IntermediateField K Ω) (a : L) (f : X → Ω) (x : X) :
    (a • f) x = (a : Ω) * f x := rfl

theorem span_le_field (L0 L : IntermediateField K Ω) (hle : L0 ≤ L) (s : Set Ω) (hs : s ⊆ L) :
    ∀ w ∈ Submodule.span L0 s, w ∈ L := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact hs hx
  | zero => exact L.zero_mem
  | add x y _ _ hx hy => exact L.add_mem hx hy
  | smul a x _ hx =>
    rw [Algebra.smul_def]
    exact L.mul_mem (hle a.2) hx

theorem span_meet (L0 L : IntermediateField K Ω) (hle : L0 ≤ L) (N N' : Submodule L0 (X → Ω))
    (hD : ∀ (ι : Type) [Fintype ι] (c : ι → Ω) (γ : ι → X → Ω) (x : X), (∀ i, c i ∈ L) →
      (∀ i, γ i ∈ N ∨ γ i ∈ N') → ∑ i, c i * γ i x = 0 →
        ∀ π : Ω →ₗ[L0] L0, ∑ i, (π (c i) : Ω) * γ i x = 0)
    (Ψ : X → Ω) (h₁ : Ψ ∈ Submodule.span L (N : Set (X → Ω)))
    (h₂ : Ψ ∈ Submodule.span L (N' : Set (X → Ω))) :
    Ψ ∈ Submodule.span L ((N ⊓ N' : Submodule L0 (X → Ω)) : Set (X → Ω)) := by
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 h₁
  obtain ⟨n', f', g', hfg'⟩ := Submodule.mem_span_set'.1 h₂
  let c : Fin n ⊕ Fin n' → Ω := Sum.elim (fun i => (f i : Ω)) (fun j => -(f' j : Ω))
  let γ : Fin n ⊕ Fin n' → X → Ω := Sum.elim (fun i => (g i : X → Ω)) (fun j => (g' j : X → Ω))
  have hc : ∀ i, c i ∈ L := by
    rintro (i | j)
    · exact (f i).2
    · exact L.neg_mem (f' j).2
  have hγ : ∀ i, γ i ∈ N ∨ γ i ∈ N' := by
    rintro (i | j)
    · exact Or.inl (g i).2
    · exact Or.inr (g' j).2
  have e1 : ∀ x, ∑ i, (f i : Ω) * (g i : X → Ω) x = Ψ x := by
    intro x; rw [← hfg, Finset.sum_apply]; rfl
  have e2 : ∀ x, ∑ j, (f' j : Ω) * (g' j : X → Ω) x = Ψ x := by
    intro x; rw [← hfg', Finset.sum_apply]; rfl
  have hsum : ∀ x, ∑ i, c i * γ i x = 0 := by
    intro x
    rw [Fintype.sum_sum_type]
    simp only [c, γ, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
    rw [e1 x, e2 x, add_neg_cancel]
  let Φ : (Ω →ₗ[L0] L0) → X → Ω := fun π => ∑ i, π (f i : Ω) • (g i : X → Ω)
  have hΦN : ∀ π, Φ π ∈ N := fun π => N.sum_mem fun i _ => N.smul_mem _ (g i).2
  have hΦ' : ∀ π, Φ π = ∑ j, π (f' j : Ω) • (g' j : X → Ω) := by
    intro π; funext x
    have h := hD _ c γ x hc hγ (hsum x) π
    rw [Fintype.sum_sum_type] at h
    simp only [c, γ, Sum.elim_inl, Sum.elim_inr, map_neg] at h
    simp only [Φ, Finset.sum_apply]
    show ∑ i, ((π (f i : Ω) : L0) : Ω) * (g i : X → Ω) x = ∑ j, ((π (f' j : Ω) : L0) : Ω) * (g' j : X → Ω) x
    have h' : ∑ i, ((π (f i : Ω) : L0) : Ω) * (g i : X → Ω) x +
        ∑ j, -((π (f' j : Ω) : L0) : Ω) * (g' j : X → Ω) x = 0 := by
      convert h using 3 <;> simp
    simp only [neg_mul, Finset.sum_neg_distrib] at h'
    exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h')
  have hΦN' : ∀ π, Φ π ∈ N' := fun π => by
    rw [hΦ']; exact N'.sum_mem fun j _ => N'.smul_mem _ (g' j).2
  let W : Submodule L0 Ω := Submodule.span L0 (Set.range fun i : Fin n => (f i : Ω))
  have : FiniteDimensional L0 W := FiniteDimensional.span_of_finite L0 (Set.finite_range _)
  have : Module.Free L0 W := Module.Free.of_divisionRing _ _
  let b := Module.finBasis L0 W
  have hext : ∀ t, ∃ π : Ω →ₗ[L0] L0, π.comp W.subtype = b.coord t := fun t =>
    LinearMap.exists_extend (b.coord t)
  choose π hπ using hext
  have hWL : ∀ w ∈ W, w ∈ L := span_le_field L0 L hle _ (by rintro _ ⟨i, rfl⟩; exact (f i).2)
  have hrec : ∀ i, (f i : Ω) = ∑ t, (π t (f i : Ω) : Ω) * (b t : Ω) := by
    intro i
    have hm : (f i : Ω) ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hs := b.sum_repr ⟨_, hm⟩
    have hc' := congrArg (fun w : W => (w : Ω)) hs
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hc'
    conv_lhs => rw [← hc']
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Algebra.smul_def]
    have := congrArg (fun F => F ⟨_, hm⟩) (hπ t)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coord_apply] at this
    rw [this]
    rfl
  have hΨ : Ψ = ∑ t, (⟨(b t : Ω), hWL _ (b t).2⟩ : L) • Φ (π t) := by
    funext x
    rw [← e1 x, Finset.sum_apply]
    simp only [smul_fun_apply, Φ, Finset.sum_apply]
    show _ = ∑ t, (b t : Ω) * ∑ i, ((π t (f i : Ω) : L0) : Ω) * (g i : X → Ω) x
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [hrec i]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hΨ]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨hΦN _, hΦN' _⟩)

end PadicSections.G.SpanFieldIntersection
