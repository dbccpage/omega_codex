import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.TwistIsomorphismExistence

theorem theta_exists {A B : Type} [Field A] [Field B] (p : ℕ) [Fact p.Prime] [CharP B p] (i : ℕ)
    (j : A →+* B) (hr : ∀ z : B, z ∈ j.range ↔ ∃ y : B, z = y ^ p ^ i) :
    ∃ Θ : A ≃+* B, ∀ x, (Θ x) ^ p ^ i = j x := by
  have hroot : ∀ x : A, ∃ y : B, j x = y ^ p ^ i := fun x => (hr (j x)).1 ⟨x, rfl⟩
  choose θ hθ using hroot
  have hinj : Function.Injective (fun y : B => y ^ p ^ i) := by
    intro a b h
    exact (iterateFrobenius_inj B p i) (by simpa [iterateFrobenius_def] using h)
  have hmap : ∀ x : A, ∀ y : B, y ^ p ^ i = j x → θ x = y := fun x y h => hinj ((hθ x).symm.trans h.symm)
  let f : A →+* B :=
    { toFun := θ
      map_one' := hmap 1 1 (by simp)
      map_mul' := fun a b => hmap _ _ (by rw [mul_pow, ← hθ, ← hθ, map_mul])
      map_zero' := hmap 0 0 (by simp [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)])
      map_add' := fun a b => hmap _ _ (by
        rw [← iterateFrobenius_def (R := B) (p := p), map_add, iterateFrobenius_def,
          iterateFrobenius_def, ← hθ, ← hθ, map_add]) }
  have hbij : Function.Bijective f := by
    refine ⟨f.injective, fun y => ?_⟩
    obtain ⟨x, hx⟩ := (hr (y ^ p ^ i)).2 ⟨y, rfl⟩
    exact ⟨x, hmap x y hx.symm⟩
  exact ⟨RingEquiv.ofBijective f hbij, fun x => (hθ x).symm⟩

end PadicSections.G.TwistIsomorphismExistence
