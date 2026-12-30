import Mathlib

namespace PadicSections
namespace K

open Submodule

section
variable {k X M Y : Type*} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup M] [Module k M]
  [AddCommGroup Y] [Module k Y]

def AnnihilatorOfSupRange (ι : M →ₗ[k] X) (dg : Y →ₗ[k] X) (A : Submodule k X) :
    Submodule k (Module.Dual k M) where
  carrier := {ω | ∀ a : M, ι a ∈ A ⊔ LinearMap.range dg → ω a = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy a ha => by simp [hx a ha, hy a ha]
  smul_mem' := fun c x hx a ha => by simp [hx a ha]

theorem finrank_sup_span_singleton_of_notMem (p : Submodule k Y) [FiniteDimensional k p] (f : Y) (hf : f ∉ p) :
    Module.finrank k ↥(p ⊔ span k {f}) = Module.finrank k p + 1 := by
  have h0 : f ≠ 0 := fun h => hf (h ▸ p.zero_mem)
  have hinf : p ⊓ span k {f} = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.1 hx with ⟨hxp, hxs⟩
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hxs
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      apply hf
      have := p.smul_mem c⁻¹ hxp
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have := finrank_sup_add_finrank_inf_eq p (span k {f})
  rw [hinf] at this
  simp only [finrank_bot, finrank_span_singleton h0, add_zero] at this
  omega

theorem comap_sup_span_of_new_preimage (ι : M →ₗ[k] X) (dg : Y →ₗ[k] X) (A : Submodule k X) (e : X) (f : Y)
    (hf : dg f ∈ A ⊔ span k {e}) (hnf : dg f ∉ A) :
    (A ⊔ span k {e}).comap dg = A.comap dg ⊔ span k {f} ∧
      AnnihilatorOfSupRange ι dg (A ⊔ span k {e}) = AnnihilatorOfSupRange ι dg A := by
  obtain ⟨a, ha, y, hy, hsum⟩ := mem_sup.1 hf
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hy
  have hc : c ≠ 0 := by
    rintro rfl
    apply hnf
    rw [← hsum, zero_smul, add_zero]
    exact ha
  have heq : e = c⁻¹ • (dg f - a) := by
    rw [← hsum, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hem : e ∈ A ⊔ LinearMap.range dg := by
    rw [heq]
    exact smul_mem _ _ (sub_mem (mem_sup_right ⟨f, rfl⟩) (mem_sup_left ha))
  have hS : (A ⊔ span k {e}) ⊔ LinearMap.range dg = A ⊔ LinearMap.range dg :=
    le_antisymm (sup_le (sup_le le_sup_left (span_le.2 (Set.singleton_subset_iff.2 hem)))
      le_sup_right) (sup_le_sup_right le_sup_left _)
  refine ⟨le_antisymm ?_ (sup_le (comap_mono le_sup_left)
    (span_le.2 (Set.singleton_subset_iff.2 hf))), ?_⟩
  · intro h hh
    obtain ⟨a', ha', y', hy', hsum'⟩ := mem_sup.1 (mem_comap.1 hh)
    obtain ⟨c', rfl⟩ := mem_span_singleton.1 hy'
    refine mem_sup.2 ⟨h - (c' * c⁻¹) • f, ?_, (c' * c⁻¹) • f,
      mem_span_singleton.2 ⟨_, rfl⟩, sub_add_cancel _ _⟩
    show dg (h - (c' * c⁻¹) • f) ∈ A
    rw [map_sub, map_smul, ← hsum, ← hsum']
    have : a' + c' • e - (c' * c⁻¹) • (a + c • e) = a' - (c' * c⁻¹) • a := by
      rw [smul_add, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
      abel
    rw [this]
    exact sub_mem ha' (smul_mem _ _ ha)
  · ext ω
    show (∀ a : M, ι a ∈ (A ⊔ span k {e}) ⊔ LinearMap.range dg → ω a = 0) ↔
      (∀ a : M, ι a ∈ A ⊔ LinearMap.range dg → ω a = 0)
    rw [hS]

theorem annihilator_sup_span_codim_one (ι : M →ₗ[k] X) (dg : Y →ₗ[k] X) (A : Submodule k X) (e : X) (e' : M)
    (he' : ι e' = e) (hne : e ∉ A) (hL : (A ⊔ span k {e}).comap dg ≤ A.comap dg) :
    ∃ ω₀ ∈ AnnihilatorOfSupRange ι dg A, ω₀ ∉ AnnihilatorOfSupRange ι dg (A ⊔ span k {e}) ∧
      ∀ ω ∈ AnnihilatorOfSupRange ι dg A, ∃ c : k, ω - c • ω₀ ∈ AnnihilatorOfSupRange ι dg (A ⊔ span k {e}) := by
  have hnS : e ∉ A ⊔ LinearMap.range dg := by
    intro h
    obtain ⟨a, ha, y, ⟨f, rfl⟩, hsum⟩ := mem_sup.1 h
    have hd : dg f = e - a := by rw [← hsum, add_sub_cancel_left]
    have hfA : dg f ∈ A := hL (show dg f ∈ A ⊔ span k {e} by
      rw [hd]; exact sub_mem (mem_sup_right (mem_span_singleton_self e)) (mem_sup_left ha))
    exact hne (hsum ▸ add_mem ha hfA)
  have hnW : e' ∉ (A ⊔ LinearMap.range dg).comap ι := by
    intro h; rw [mem_comap, he'] at h; exact hnS h
  obtain ⟨ω₀, h0, hW⟩ := Submodule.exists_le_ker_of_notMem hnW
  have hω₀ : ∀ a : M, ι a ∈ A ⊔ LinearMap.range dg → ω₀ a = 0 :=
    fun a ha => LinearMap.mem_ker.1 (hW (mem_comap.2 ha))
  refine ⟨ω₀, hω₀, fun h => h0 (h e' ?_), fun ω hω => ⟨ω e' * (ω₀ e')⁻¹, fun a ha => ?_⟩⟩
  · rw [he']; exact mem_sup_left (mem_sup_right (mem_span_singleton_self e))
  · obtain ⟨x, hx, y, hy, hxy⟩ := mem_sup.1 ha
    obtain ⟨a1, ha1, z, hz, hz'⟩ := mem_sup.1 hx
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hz
    have hs : ι (a - r • e') ∈ A ⊔ LinearMap.range dg := by
      rw [map_sub, map_smul, he', ← hxy, ← hz']
      have : a1 + r • e + y - r • e = a1 + y := by abel
      rw [this]
      exact add_mem (mem_sup_left ha1) (mem_sup_right hy)
    have h1 := hω _ hs
    have h2 := hω₀ _ hs
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1 h2
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [h1, h2, show ω e' * (ω₀ e')⁻¹ * (r * ω₀ e') = r * ω e' * ((ω₀ e')⁻¹ * ω₀ e') by ring,
      inv_mul_cancel₀ h0, mul_one, sub_self]

theorem sup_span_comap_annihilator_dichotomy (ι : M →ₗ[k] X) (dg : Y →ₗ[k] X) (A : Submodule k X) (e : X) (e' : M)
    (he' : ι e' = e) (hne : e ∉ A) [FiniteDimensional k (A.comap dg)] :
    (Module.finrank k ↥((A ⊔ span k {e}).comap dg) = Module.finrank k ↥(A.comap dg) + 1 ∧
        AnnihilatorOfSupRange ι dg (A ⊔ span k {e}) = AnnihilatorOfSupRange ι dg A) ∨
      (Module.finrank k ↥((A ⊔ span k {e}).comap dg) = Module.finrank k ↥(A.comap dg) ∧
        ∃ ω₀ ∈ AnnihilatorOfSupRange ι dg A, ω₀ ∉ AnnihilatorOfSupRange ι dg (A ⊔ span k {e}) ∧
          ∀ ω ∈ AnnihilatorOfSupRange ι dg A, ∃ c : k, ω - c • ω₀ ∈ AnnihilatorOfSupRange ι dg (A ⊔ span k {e})) := by
  by_cases h : ∃ f : Y, dg f ∈ A ⊔ span k {e} ∧ dg f ∉ A
  · obtain ⟨f, hf, hnf⟩ := h
    obtain ⟨hL, hO⟩ := comap_sup_span_of_new_preimage ι dg A e f hf hnf
    left
    refine ⟨?_, hO⟩
    rw [hL]
    exact finrank_sup_span_singleton_of_notMem _ f hnf
  · push Not at h
    have hL : (A ⊔ span k {e}).comap dg ≤ A.comap dg := fun f hf => h f hf
    have hEq : (A ⊔ span k {e}).comap dg = A.comap dg := le_antisymm hL (comap_mono le_sup_left)
    right
    exact ⟨by rw [hEq], annihilator_sup_span_codim_one ι dg A e e' he' hne hL⟩

end

end K
end PadicSections
