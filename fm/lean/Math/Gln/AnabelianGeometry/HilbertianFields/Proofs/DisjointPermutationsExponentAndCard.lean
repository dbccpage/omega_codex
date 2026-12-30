import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs

theorem disjoint_permutations_exponent_and_card : HilbertianFields.DisjointPermutationsExponentAndCard := by
  intro Ω p r u₀ u H hp o₀ h₀ hd eH fin
  classical
  have up : ∀ i, u i ^ p = 1 := fun i => by rw [← (h₀ i).1]; exact pow_orderOf_eq_one _
  have cu : ∀ i j, Commute (u i) (u j) := fun i j => by
    by_cases e : i = j
    · rw [e]
    · exact (hd i j e).commute
  have c0 : ∀ i, Commute u₀ (u i) := fun i => (h₀ i).2.commute
  have cg : ∀ i j, Commute (u₀ * (u i)⁻¹) (u₀ * (u j)⁻¹) := fun i j =>
    ((Commute.refl u₀).mul_right (c0 j).inv_right).mul_left (((c0 i).symm.mul_right (cu i j).inv_right).inv_left)
  subst eH
  refine ⟨fun h hh => ?_, ?_⟩
  · have cc : ∀ a ∈ Subgroup.closure (Set.range fun i => u₀ * (u i)⁻¹), ∀ b ∈ Subgroup.closure (Set.range fun i => u₀ * (u i)⁻¹),
        Commute a b := fun a ha b hb => by
      induction ha using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        induction hb using Subgroup.closure_induction with
        | mem y hy => obtain ⟨j, rfl⟩ := hy; exact cg i j
        | one => exact Commute.one_right _
        | mul y z _ _ hy hz => exact hy.mul_right hz
        | inv y _ hy => exact hy.inv_right
      | one => exact Commute.one_left _
      | mul y z _ _ hy hz => exact hy.mul_left hz
      | inv y _ hy => exact hy.inv_left
    induction hh using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      change (u₀ * (u i)⁻¹) ^ p = 1
      rw [(c0 i).inv_right.mul_pow, inv_pow, up, inv_one, mul_one, ← o₀, pow_orderOf_eq_one]
    | one => exact one_pow p
    | mul y z my mz hy hz => rw [(cc y my z mz).mul_pow, hy, hz, mul_one]
    | inv y _ hy => rw [inv_pow, hy, inv_one]
  let P : (Fin r → ℕ) → Prop := fun e => ∃ h ∈ Subgroup.closure (Set.range fun i => u₀ * (u i)⁻¹), ∀ j x, u j x ≠ x → h x = (u j ^ e j) x
  have z : P 0 := ⟨1, one_mem _, fun _ _ _ => rfl⟩
  have ad : ∀ e e', P e → P e' → P (e + e') := by
    rintro e e' ⟨h, m, q⟩ ⟨h', m', q'⟩
    refine ⟨h * h', mul_mem m m', fun j x hx => ?_⟩
    have mv : u j ((u j ^ e' j) x) ≠ (u j ^ e' j) x := fun w => hx ((u j ^ e' j).injective (by
      rwa [← Equiv.Perm.mul_apply, ← pow_succ', pow_succ, Equiv.Perm.mul_apply] at w))
    rw [Equiv.Perm.mul_apply, q' j x hx, q j _ mv, Pi.add_apply, pow_add, Equiv.Perm.mul_apply]
  have s1 : ∀ i, P (Pi.single i 1) := fun i => by
    refine ⟨(u₀ * (u i)⁻¹)⁻¹, inv_mem (Subgroup.subset_closure ⟨i, rfl⟩), fun j x hx => ?_⟩
    have f0 : u₀⁻¹ x = x := Equiv.Perm.inv_eq_iff_eq.2 (((h₀ j).2 x).resolve_right hx).symm
    rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, f0]
    by_cases e : j = i
    · rw [e, Pi.single_eq_same, pow_one]
    · rw [Pi.single_eq_of_ne e, pow_zero]
      exact (hd j i e x).resolve_left hx
  have all : ∀ e, P e := fun e => Pi.single_induction P e z ad fun i m => by
    induction m with
    | zero => rw [Pi.single_zero]; exact z
    | succ m ih => rw [Pi.single_add]; exact ad _ _ ih (s1 i)
  choose h hm hq using fun e : Fin r → Fin p => all fun i => e i
  have inj : Function.Injective fun e => (⟨h e, hm e⟩ : Subgroup.closure (Set.range fun i => u₀ * (u i)⁻¹)) := fun e e' q => by
    have q' : h e = h e' := congrArg Subtype.val q
    funext j
    obtain ⟨x, hx⟩ : ∃ x, u j x ≠ x := by
      by_contra n
      have : u j = 1 := Equiv.ext fun x => by_contra fun w => n ⟨x, w⟩
      exact hp.ne_one (by rw [← (h₀ j).1, this, orderOf_one])
    have := Fact.mk hp
    have mp : Function.minimalPeriod (u j) x = p := Function.minimalPeriod_eq_prime
      (by change (u j)^[p] x = x; rw [Equiv.Perm.iterate_eq_pow, up]; rfl) hx
    refine Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (f := u j) (x := x) (by rw [mp]; exact (e j).2) (by rw [mp]; exact (e' j).2) ?_)
    change (u j)^[e j] x = (u j)^[e' j] x
    rw [Equiv.Perm.iterate_eq_pow, Equiv.Perm.iterate_eq_pow, ← hq e j x hx, ← hq e' j x hx, q']
  simpa using Nat.card_le_card_of_injective _ inj

end HilbertianFields.HilbertianProofs
