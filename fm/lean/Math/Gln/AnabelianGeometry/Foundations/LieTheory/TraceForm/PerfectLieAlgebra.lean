import Gln.AnabelianGeometry.Foundations.LieTheory.TraceForm.CartanCriterion

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Module LinearMap

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]

theorem not_invariant_map_of_perfect_lieAlgebra (L : LieSubalgebra K (Module.End K M))
    (hperf : ∀ x ∈ L, x ∈ Submodule.span K (bracketSet (L : Set (Module.End K M)) L))
    (G : Set (M ≃ₗ[K] M)) (hGs : ∀ g ∈ G, g.symm ∈ G)
    (hGL : ∀ g ∈ G, ∀ x ∈ L, endConj g x ∈ L)
    (H1 : ∀ I : Submodule K (Module.End K M), (∀ x ∈ I, x ∈ L) →
      (∀ a ∈ L, ∀ x ∈ I, ⁅a, x⁆ ∈ I) → (∀ g ∈ G, ∀ x ∈ I, endConj g x ∈ I) →
      (∀ x ∈ I, IsNilpotent x) → ∀ x ∈ I, x = 0)
    (H2 : ∀ c ∈ L, (∀ g ∈ G, endConj g c = c) → ∀ x ∈ L, c * x = x * c)
    (f : Module.End K M →ₗ[K] K) (hf : ∀ g ∈ G, ∀ x ∈ L, f (endConj g x) = f x)
    (hf0 : ∃ x ∈ L, f x ≠ 0) : False := by
  let rr : Submodule K (Module.End K M) :=
    { carrier := {x | x ∈ L ∧ ∀ y ∈ L, trace K M (x * y) = 0}
      add_mem' := fun {a b} ha hb => ⟨L.add_mem ha.1 hb.1, fun y hy => by
        rw [add_mul, map_add, ha.2 y hy, hb.2 y hy, add_zero]⟩
      zero_mem' := ⟨L.zero_mem, fun y _ => by rw [zero_mul, map_zero]⟩
      smul_mem' := fun c x hx => ⟨L.smul_mem c hx.1, fun y hy => by
        rw [smul_mul_assoc, map_smul, hx.2 y hy, smul_zero]⟩ }
  have hrrL : ∀ x ∈ rr, x ∈ L := fun x hx => hx.1
  have hrrI : ∀ a ∈ L, ∀ x ∈ rr, ⁅a, x⁆ ∈ rr := fun a ha x hx =>
    ⟨L.lie_mem ha hx.1, fun y hy => by rw [trace_lie_mul_eq_trace_mul_lie₂]; exact hx.2 _ (L.lie_mem hy ha)⟩
  have hrrG : ∀ g ∈ G, ∀ x ∈ rr, endConj g x ∈ rr := fun g hg x hx =>
    ⟨hGL g hg x hx.1, fun y hy => by rw [trace_endConj_mul]; exact hx.2 _ (hGL _ (hGs g hg) y hy)⟩
  let R : LieSubalgebra K (Module.End K M) :=
    { rr with lie_mem' := fun {x y} hx hy => hrrI x hx.1 y hy }
  have hC := cartan_criterion_isNilpotent_of_mem_span_bracket R (fun x hx y hy => hx.2 y hy.1)
  have hD := H1 (Submodule.span K (bracketSet (rr : Set (Module.End K M)) rr))
    (bracketSet_span_le L _ _ hrrL hrrL)
    (bracketSet_span_ideal (L : Set (Module.End K M)) _ _ hrrI hrrI)
    (fun g hg => endConj_mem_span_bracketSet g _ _ (hrrG g hg) (hrrG g hg))
    (fun z hz => hC z hz)
  have hab : ∀ a ∈ rr, ∀ b ∈ rr, Commute a b := fun a ha b hb => by
    have h := hD _ (Submodule.subset_span ⟨a, ha, b, hb, rfl⟩)
    rw [Ring.lie_def, sub_eq_zero] at h; exact h
  have hsub : Submodule.span K (bracketSet (L : Set (Module.End K M)) rr) ≤ rr := by
    rw [Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩; exact hrrI a ha b hb
  have hD2 := H1 (Submodule.span K (bracketSet (L : Set (Module.End K M)) rr))
    (bracketSet_span_le L _ _ (fun x hx => hx) hrrL)
    (bracketSet_span_ideal (L : Set (Module.End K M)) _ _ (fun a ha x hx => L.lie_mem ha hx) hrrI)
    (fun g hg => endConj_mem_span_bracketSet g _ _ (hGL g hg) (hrrG g hg))
    (fun z hz => by
      have hzr : z ∈ rr := hsub hz
      apply isNilpotent_of_trace_pow_eq_zero₂
      intro j
      rw [pow_succ']
      exact trace_mul_eq_zero_of_mem_span_lie _ _ (fun w hw => by
        obtain ⟨a, _, b, hb, rfl⟩ := hw
        exact ⟨a, b, rfl, (hab z hzr b hb).pow_left j⟩) z hz)
  have descentField1 : ∀ a ∈ rr, ∀ x ∈ L, Commute a x := fun a ha x hx => by
    have h := hD2 _ (Submodule.subset_span ⟨x, hx, a, ha, rfl⟩)
    rw [Ring.lie_def, sub_eq_zero] at h; exact h.symm
  have hrr0 := H1 rr hrrL hrrI hrrG (fun a ha => by
      apply isNilpotent_of_trace_pow_eq_zero₂; intro j; rw [pow_succ']
      exact trace_mul_eq_zero_of_mem_span_lie _ _ (fun w hw => by
        obtain ⟨x, _, b, hb, rfl⟩ := hw
        exact ⟨x, b, rfl, (descentField1 a ha b hb).pow_left j⟩) a (hperf a ha.1))
  have hnd : ∀ x ∈ L, (∀ y ∈ L, trace K M (x * y) = 0) → x = 0 := fun x hx h => hrr0 x ⟨hx, h⟩
  let Φ : L.toSubmodule →ₗ[K] Module.Dual K L.toSubmodule :=
    LinearMap.mk₂ K (fun x y => trace K M ((x : Module.End K M) * y))
      (fun a b c => by simp [add_mul]) (fun c a b => by simp)
      (fun a b c => by simp [mul_add]) (fun c a b => by simp)
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    apply Subtype.ext
    exact hnd x x.2 (fun y hy => LinearMap.congr_fun hx ⟨y, hy⟩)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).mp hinj
  obtain ⟨c, hc⟩ := hsurj (f ∘ₗ L.toSubmodule.subtype)
  have hc' : ∀ y ∈ L, trace K M ((c : Module.End K M) * y) = f y := fun y hy =>
    LinearMap.congr_fun hc ⟨y, hy⟩
  have hcL : (c : Module.End K M) ∈ L := c.2
  have hfix : ∀ g ∈ G, endConj g c = c := fun g hg => by
    have h := hnd (endConj g c - c) (L.sub_mem (hGL g hg _ hcL) hcL) (fun y hy => by
      rw [sub_mul, map_sub, trace_endConj_mul, hc' _ (hGL _ (hGs g hg) y hy), hc' y hy,
        hf _ (hGs g hg) y hy, sub_self])
    exact sub_eq_zero.mp h
  have hcomm := H2 _ hcL hfix
  obtain ⟨x, hx, hfx⟩ := hf0
  apply hfx
  rw [← hc' x hx, trace_end_mul_comm]
  exact trace_mul_eq_zero_of_mem_span_lie _ _ (fun w hw => by
    obtain ⟨a, _, b, hb, rfl⟩ := hw
    exact ⟨a, b, rfl, hcomm b hb⟩) x (hperf x hx)

end Hzk
end G
end PadicSections
