import Gln.AnabelianGeometry.CoveringTowers.Profinite.Layer

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

namespace Lifts

variable {p g k : ℕ} {G : ProfiniteGrp.{0}} {X : Level p g k G} {N₁ N : Cover X}

theorem index_range_inclusion (hle : N₁.subgroup ≤ N.subgroup)
    (hab : derived N.subgroup 1 ≤ N₁.subgroup) :
    (Layer.inclusion hle).toMonoidHom.range.index = N₁.subgroup.relIndex N.subgroup := by
  rw [← Subgroup.index_comap_of_surjective _ (f := (Layer.mk _).toMonoidHom) (Layer.mk_surjective _)]
  congr 1
  ext x
  refine ⟨fun ⟨t, ht⟩ => ?_, fun hx => ⟨Layer.mk _ ⟨x, hx⟩, rfl⟩⟩
  obtain ⟨u, rfl⟩ := Layer.mk_surjective _ t
  exact (Subgroup.mul_mem_cancel_right _ (inv_mem u.2)).1
    (hab ((Layer.mk_eq_mk_iff (x := x) (y := ⟨u, hle u.2⟩)).1 ht.symm))

variable [Fact p.Prime]

theorem eq_one_of_pow_prime (hp : Odd p) {c : ℤ_[p]} (hc : c ^ p = 1) : c = 1 := by
  obtain ⟨b, hb⟩ : (p : ℤ_[p]) ∣ c - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    simpa [sub_eq_zero] using congrArg PadicInt.toZMod hc
  by_contra hne
  have hsum : ∑ i ∈ Finset.range p, c ^ i = 0 := by
    simpa [hc, sub_eq_zero, hne] using geom_sum_mul c p
  have := odd_sq_dvd_geom_sum₂_sub (1 : ℤ_[p]) b hp
  simp only [← hb, add_sub_cancel, one_pow, mul_one, hsum, zero_sub, dvd_neg] at this
  exact PadicInt.prime_p.not_isUnit (PadicInt.prime_p.squarefree _ (sq (p : ℤ_[p]) ▸ this))

theorem eq_one_of_pow_prime_pow (hp : Odd p) {c : ℤ_[p]} {n : ℕ} (hc : c ^ p ^ n = 1) : c = 1 := by
  induction n with
  | zero => simpa using hc
  | succ n ih => exact ih (eq_one_of_pow_prime hp (by rwa [← pow_mul]))

end Lifts

end MainClauses.AnabelianReciprocity.Tower
