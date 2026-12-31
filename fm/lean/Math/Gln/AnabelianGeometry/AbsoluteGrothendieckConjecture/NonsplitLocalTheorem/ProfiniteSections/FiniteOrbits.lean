import Mathlib

namespace AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections
open Polynomial

variable {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Field L]

theorem ringAut_action_mul_apply (Φ : G →* RingAut L) (a b : G) (y : L) : Φ (a * b) y = Φ a (Φ b y) := by
  rw [map_mul]; rfl

theorem ringAut_action_one_apply (Φ : G →* RingAut L) (y : L) : Φ 1 y = y := by
  rw [map_one]; rfl

theorem ringAut_action_inv_apply (Φ : G →* RingAut L) (a : G) (y : L) : Φ a⁻¹ (Φ a y) = y := by
  rw [← ringAut_action_mul_apply, inv_mul_cancel, ringAut_action_one_apply]

theorem finite_orbit_of_isOpen_stabilizer (Φ : G →* RingAut L) (hΦ : ∀ z : L, IsOpen {e : G | Φ e z = z}) (z : L) :
    (Set.range fun e : G => Φ e z).Finite := by
  letI : MulAction G L := MulAction.compHom L Φ
  have hH : IsOpen ((MulAction.stabilizer G z : Subgroup G) : Set G) := hΦ z
  have : Finite (G ⧸ MulAction.stabilizer G z) := Subgroup.quotient_finite_of_isOpen _ hH
  have : Finite (MulAction.orbit G z) :=
    Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer G z).symm
  exact Set.toFinite (MulAction.orbit G z)

theorem exists_action_eq_of_fixes_fixed (Φ : G →* RingAut L) (hΦ : ∀ z : L, IsOpen {e : G | Φ e z = z}) (T : RingAut L)
    (hT : ∀ z : L, (∀ e : G, Φ e z = z) → T z = z) (z : L) : ∃ e : G, Φ e z = T z := by
  classical
  set O := (finite_orbit_of_isOpen_stabilizer Φ hΦ z).toFinset with hO
  have hmO : ∀ w, w ∈ O ↔ ∃ e : G, Φ e z = w := fun w => by simp [hO]
  set f : L[X] := ∏ w ∈ O, (X - C w) with hf
  have hfix : ∀ e : G, f.map (Φ e : L ≃+* L).toRingHom = f := by
    intro e
    rw [hf, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    refine Finset.prod_nbij' (fun w => Φ e w) (fun w => Φ e⁻¹ w) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨a, rfl⟩ := (hmO w).1 hw
      exact (hmO _).2 ⟨e * a, ringAut_action_mul_apply Φ e a z⟩
    · intro w hw
      obtain ⟨a, rfl⟩ := (hmO w).1 hw
      exact (hmO _).2 ⟨e⁻¹ * a, ringAut_action_mul_apply Φ e⁻¹ a z⟩
    · intro w _
      exact ringAut_action_inv_apply Φ e w
    · intro w _
      simpa using ringAut_action_inv_apply Φ e⁻¹ w
    · intro w _
      rfl
  have hcoeff : ∀ n, T (f.coeff n) = f.coeff n := by
    intro n
    refine hT _ fun e => ?_
    have := congrArg (fun p : L[X] => p.coeff n) (hfix e)
    simpa using this
  have hTf : f.map (T : L ≃+* L).toRingHom = f := by
    ext n
    rw [Polynomial.coeff_map]
    exact hcoeff n
  have hz : f.eval z = 0 := by
    rw [hf, eval_prod]
    exact Finset.prod_eq_zero ((hmO z).2 ⟨1, ringAut_action_one_apply Φ z⟩) (by simp)
  have hTz : f.eval (T z) = 0 := by
    have h1 : (f.map (T : L ≃+* L).toRingHom).eval ((T : L ≃+* L).toRingHom z) =
        (T : L ≃+* L).toRingHom (f.eval z) := by
      rw [eval_map, eval₂_at_apply]
    rw [hTf, hz, map_zero] at h1
    exact h1
  rw [hf, eval_prod, Finset.prod_eq_zero_iff] at hTz
  obtain ⟨w, hw, hw0⟩ := hTz
  obtain ⟨e, he⟩ := (hmO w).1 hw
  refine ⟨e, ?_⟩
  rw [he]
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hw0
  exact hw0.symm

end AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections
