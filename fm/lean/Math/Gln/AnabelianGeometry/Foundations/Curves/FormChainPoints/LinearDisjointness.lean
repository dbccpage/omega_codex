import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.SymmetricLinearIndependence

theorem eq_zero_of_sum_smul_eq_zero_of_linearDisjoint {k Ω F : Type} [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [Algebra k F]
    [IsScalarTower k Ω F] (L : Subfield k) (Fi : Subfield F)
    (hL : ∀ c ∈ L, algebraMap k F c ∈ Fi)
    (h3 : ∀ (n : ℕ) (x : Fin n → F), (∀ i, x i ∈ Fi) →
      (∀ c : Fin n → k, (∀ i, c i ∈ L) → ∑ i, c i • x i = 0 → ∀ i, c i = 0) → LinearIndependent Ω x)
    {m : ℕ} (lam : Fin m → k)
    (hlam : ∀ μ : Fin m → k, (∀ r, μ r ∈ L) → ∑ r, μ r * lam r = 0 → ∀ r, μ r = 0)
    (x : Fin m → F) (hx : ∀ r, x r ∈ Fi) (h0 : ∑ r, lam r • x r = 0) : ∀ r, x r = 0 := by
  have hsm : ∀ (c : L) (y : F), c • y = (c : k) • y := fun _ _ => rfl
  let W : Submodule L F := Submodule.span L (Set.range x)
  haveI : FiniteDimensional L W := FiniteDimensional.span_of_finite L (Set.finite_range x)
  let b := Module.finBasis L W
  let β : Fin (Module.finrank L W) → F := fun q => ((b q : W) : F)
  have hWF : ∀ y ∈ W, y ∈ Fi := by
    intro y hy
    refine Submodule.span_induction (fun z hz => ?_) Fi.zero_mem (fun _ _ _ _ h1 h2 => Fi.add_mem h1 h2)
      (fun c z _ hz => ?_) hy
    · obtain ⟨r, rfl⟩ := hz
      exact hx r
    · rw [hsm, Algebra.smul_def]
      exact Fi.mul_mem (hL c c.2) hz
  have hxW : ∀ r, x r ∈ W := fun r => Submodule.subset_span ⟨r, rfl⟩
  have hrep : ∀ r, x r = ∑ q, ((b.repr ⟨x r, hxW r⟩ q : L) : k) • β q := by
    intro r
    have h2 := congrArg Subtype.val (b.sum_repr ⟨x r, hxW r⟩)
    rw [Submodule.coe_sum] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun q _ => ?_)
    rw [Submodule.coe_smul]
    exact hsm _ _
  have hβli : LinearIndependent L β := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hβ : LinearIndependent Ω β := by
    refine h3 _ β (fun q => hWF _ (b q).2) ?_
    intro c hc hsum q
    have h1 : ∑ q, (⟨c q, hc q⟩ : L) • β q = 0 := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun q _ => hsm _ _
    have := (Fintype.linearIndependent_iff.1 hβli) _ h1 q
    exact congrArg Subtype.val this
  let ν : Fin m → Fin (Module.finrank L W) → k := fun r q => ((b.repr ⟨x r, hxW r⟩ q : L) : k)
  have hd : ∀ q, ∑ r, ν r q * lam r = 0 := by
    have h1 : ∑ q, (algebraMap k Ω (∑ r, ν r q * lam r)) • β q = 0 := by
      rw [← h0]
      simp_rw [algebraMap_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hrep r, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_smul, mul_comm]
    intro q
    have := (Fintype.linearIndependent_iff.1 hβ) _ h1 q
    exact (algebraMap k Ω).injective (by rw [this, map_zero])
  intro r
  rw [hrep r]
  refine Finset.sum_eq_zero fun q _ => ?_
  have := hlam (fun r => ν r q) (fun r => (b.repr ⟨x r, hxW r⟩ q).2) (hd q) r
  show ν r q • β q = 0
  rw [this, zero_smul]

end PadicSections.G.SymmetricLinearIndependence
