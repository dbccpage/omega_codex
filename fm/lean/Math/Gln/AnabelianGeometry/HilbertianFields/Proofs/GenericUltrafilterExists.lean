import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial Filter

theorem generic_ultrafilter_exists : HilbertianFields.GenericUltrafilterExists := by
  classical
  intro K R _ _ _ _ nr
  let F : Filter (R →ₐ[K] K) :=
    { sets := {s | ∃ (H : Finset R[X]) (g : R), g ≠ 0 ∧ (∀ h ∈ H, h.Monic ∧ IsGenericallySeparable h ∧ ∀ x, ¬ h.IsRoot x) ∧
        ∀ φ : R →ₐ[K] K, φ g ≠ 0 → (∀ h ∈ H, ∀ x, ¬ (h.map φ.toRingHom).IsRoot x) → φ ∈ s}
      univ_sets := ⟨∅, 1, one_ne_zero, by simp, fun _ _ _ => trivial⟩
      sets_of_superset := fun ⟨H, g, a, b, c⟩ l => ⟨H, g, a, b, fun φ u v => l (c φ u v)⟩
      inter_sets := fun ⟨H, g, a, b, c⟩ ⟨H', g', a', b', c'⟩ => ⟨H ∪ H', g * g', mul_ne_zero a a',
        fun h m => (Finset.mem_union.1 m).elim (b h) (b' h), fun φ u v => by
          rw [map_mul] at u
          exact ⟨c φ (left_ne_zero_of_mul u) fun h m => v h (Finset.mem_union_left _ m),
            c' φ (right_ne_zero_of_mul u) fun h m => v h (Finset.mem_union_right _ m)⟩⟩ }
  have nb : F.NeBot := forall_mem_nonempty_iff_neBot.1 fun s ⟨H, g, a, b, c⟩ => by
    obtain ⟨φ, u, v⟩ := nr H g a b
    exact ⟨φ, c φ u v⟩
  refine ⟨Ultrafilter.of F, fun g g0 => Ultrafilter.of_le F ⟨∅, g, g0, by simp, fun φ u _ => u⟩, fun h x => ?_⟩
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | _ n ih =>
    intro mo se ev
    by_cases ex : ∃ r, h.IsRoot r
    · obtain ⟨r, hr⟩ := ex
      obtain ⟨k, rfl⟩ := dvd_iff_isRoot.2 hr
      have mk : k.Monic := (monic_X_sub_C r).of_mul_monic_left mo
      have e2 : ∀ᶠ φ : R →ₐ[K] K in Ultrafilter.of F, φ r = x φ ∨ (k.map φ.toRingHom).IsRoot (x φ) := ev.mono fun φ e => by
        rw [Polynomial.map_mul, IsRoot.def, eval_mul, mul_eq_zero] at e
        refine e.imp (fun z => ?_) id
        rw [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C, sub_eq_zero] at z
        exact z.symm
      rcases Ultrafilter.eventually_or.1 e2 with e | e
      · exact ⟨r, e⟩
      · obtain ⟨a, b, d, d0, hd⟩ := se
        refine ih k.natDegree ?_ k rfl mk ⟨a * (X - C r) + b, b * (X - C r), d, d0, ?_⟩ e
        · rw [← hn, (monic_X_sub_C r).natDegree_mul mk, natDegree_X_sub_C]
          omega
        · rw [← hd, derivative_mul, derivative_X_sub_C]
          ring
    · have e2 : ∀ᶠ φ : R →ₐ[K] K in Ultrafilter.of F, ¬ (h.map φ.toRingHom).IsRoot (x φ) := Ultrafilter.of_le F
        ⟨{h}, 1, one_ne_zero, fun h' m => by rw [Finset.mem_singleton.1 m]; exact ⟨mo, se, not_exists.1 ex⟩,
          fun φ _ v => v h (Finset.mem_singleton_self h) _⟩
      obtain ⟨φ, u, v⟩ := (ev.and e2).exists
      exact absurd u v

end HilbertianFields.HilbertianProofs
