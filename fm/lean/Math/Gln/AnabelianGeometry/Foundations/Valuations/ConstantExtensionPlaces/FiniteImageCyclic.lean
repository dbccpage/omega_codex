import Mathlib

namespace PadicSections
namespace G

theorem exists_generator_of_finite_range {R F : Type} [CommRing R] [Field F] (f : R →+* F)
    (hfin : (Set.range f).Finite) :
    ∃ (b : R) (N : ℕ), 0 < N ∧ f b ^ N = 1 ∧ ∀ a, f a = 0 ∨ ∃ n : ℕ, f a = f b ^ n := by
  classical
  have hS : ((f.range : Subring F) : Set F) = Set.range f := RingHom.coe_range f
  have : Finite f.range := by
    have : Finite (Set.range f) := hfin.to_subtype
    rw [← hS] at this
    exact this
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (f.range)ˣ)
  obtain ⟨b, hb⟩ := ((u : f.range)).2
  refine ⟨b, orderOf u, orderOf_pos u, ?_, fun a => ?_⟩
  · rw [hb, ← SubmonoidClass.coe_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]
    simp
  by_cases ha : f a = 0
  · exact Or.inl ha
  right
  let x : f.range := ⟨f a, a, rfl⟩
  have hx0 : x ≠ 0 := fun h => ha (congrArg Subtype.val h)
  have hinj : Function.Injective (fun y : f.range => x * y) := fun y z h =>
    mul_left_cancel₀ hx0 h
  obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.1 hinj) 1
  have hxu : IsUnit x := ⟨⟨x, y, hy, by rw [mul_comm]; exact hy⟩, rfl⟩
  obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers.2 (hu hxu.unit))
  refine ⟨n, ?_⟩
  have hn' : u ^ n = hxu.unit := hn
  have h3 : ((u ^ n : (f.range)ˣ) : f.range) = x := by rw [hn', IsUnit.unit_spec]
  have h4 := congrArg (fun y : f.range => (y : F)) h3
  rw [hb]
  simpa [x] using h4.symm

end G
end PadicSections
