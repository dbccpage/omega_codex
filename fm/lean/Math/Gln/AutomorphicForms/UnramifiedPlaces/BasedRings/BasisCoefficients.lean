import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Lattice.Lemmas
set_option autoImplicit false
open Filter Topology MonoidAlgebra
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
namespace Br
variable (d : Br)
theorem card_support_repr_le_trace (v) : ((d.b.repr v).support.card : ℤ) ≤ d.ε (v * d.s v) := by
  rw [trace_mul_star_eq_sum_repr, Finset.card_eq_sum_ones, Nat.cast_sum]
  exact Finset.sum_le_sum fun u m => mul_self_pos.2 (Finsupp.mem_support_iff.1 m)
theorem basedInner_eq_trace (v w) : d.ip v w = d.ε (v * d.s w) := rfl
theorem inner_basis_basis (u v) : d.ip (d.b u) (d.b v) = if u = v then 1 else 0 := d.ort u v
theorem basedInner_mul_left (a v w) : d.ip (a * v) w = d.ip v (d.s a * w) := by rw [ip, ip, map_mul, s_s]; congr 1; ring
theorem basedInner_self_nonneg₂ (v) : 0 ≤ d.ip v v := (Nat.cast_nonneg _).trans (d.card_support_repr_le_trace v)
theorem basedInner_add_left (u v w) : d.ip (u + v) w = d.ip u w + d.ip v w := by simp [ip, ε, add_mul]
theorem basedInner_sub_left (u v w) : d.ip (u - v) w = d.ip u w - d.ip v w := by simp [ip, ε, sub_mul]
theorem basedInner_neg_left (v w) : d.ip (-v) w = -d.ip v w := by simp [ip, ε]
theorem ip_finset_sum_left {ι : Type} (t : Finset ι) (f : ι → d.A) (w) : d.ip (∑ i ∈ t, f i) w = ∑ i ∈ t, d.ip (f i) w := by simp only [ip, ε_eq, Finset.sum_mul, map_sum]
theorem basedInner_comm₂ (v w) : d.ip v w = d.ip w v := d.trace_mul_star_symm v w
theorem a_sum (v : d.A) : v = ∑ u ∈ (d.b.repr v).support, d.b.repr v u • d.b u := by
  conv_lhs => rw [← d.b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
theorem eq_basis_or_neg_of_inner_self_eq_one₂ {v} (z : d.ip v v = 1) : ∃ u, v = d.b u ∨ v = -d.b u := by
  have c := d.card_support_repr_le_trace v
  rw [← basedInner_eq_trace, z] at c
  obtain e | ⟨u, e⟩ := (Finset.card_le_one_iff_subsingleton.1 (by exact_mod_cast c)).eq_empty_or_singleton
  · rw [basedInner_eq_trace, trace_mul_star_eq_sum_repr, Finset.coe_eq_empty.1 e] at z; simp at z
  · have e := Finset.coe_eq_singleton.1 e
    rw [basedInner_eq_trace, trace_mul_star_eq_sum_repr, e, Finset.sum_singleton] at z
    refine ⟨u, (Int.eq_one_or_neg_one_of_mul_eq_one z).imp (fun q => ?_) fun q => ?_⟩ <;> rw [d.a_sum v, e, Finset.sum_singleton, q] <;> simp
theorem pos_b (u) : 0 ≤ d.b.repr (d.b u) := fun v => by simp [Finsupp.single_apply]; split_ifs <;> simp
theorem pos_mul {a c : d.A} (p : 0 ≤ d.b.repr a) (q : 0 ≤ d.b.repr c) : 0 ≤ d.b.repr (a * c) := fun w => by
  rw [d.a_sum a, d.a_sum c, Finset.sum_mul_sum]
  simp only [map_sum, smul_mul_smul_comm, map_zsmul, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg (p u) (q v)) (d.pos u v w)
theorem pos_pow {a : d.A} (p : 0 ≤ d.b.repr a) (k : ℕ) : 0 ≤ d.b.repr (a ^ k) := k.rec (by rw [pow_zero, ← d.one]; exact d.pos_b _) fun k q => pow_succ a k ▸ d.pos_mul q p
theorem pos_x : 0 ≤ d.b.repr d.x := let ⟨u, e⟩ := d.hx; e ▸ d.pos_b u
theorem pos_y : 0 ≤ d.b.repr (d.s d.x) := let ⟨u, e⟩ := d.hx; let ⟨v, f⟩ := d.du u; by rw [e, f]; exact d.pos_b v
variable {d}
theorem IsGenericMap₂.pos {Φ : d.A →+* WeightLaurentPolynomials n} (g : d.IsGenericMap₂ Φ) {a} (p : 0 ≤ d.b.repr a) (η) : 0 ≤ (Φ a).coeff η := by
  rw [d.a_sum a, map_sum, co_sum]; exact Finset.sum_nonneg fun u _ => by rw [map_zsmul, coeff_zsmul_laurent]; exact mul_nonneg (p u) (g.2.2.1 u η)
theorem IsGenericMap₂.le {Φ : d.A →+* WeightLaurentPolynomials n} (g : d.IsGenericMap₂ Φ) {a u} (p : 0 ≤ d.b.repr a) (m : d.b.repr a u ≠ 0) (η) : (Φ (d.b u)).coeff η ≤ (Φ a).coeff η := by
  have := g.pos (a := a - d.b u) (fun v => by
    have := p v; have := p u
    simp [Finsupp.single_apply] at *; split_ifs with e
    · subst e; omega
    · assumption) η
  rw [map_sub] at this; exact sub_nonneg.1 ((map_sub (co η) _ _) ▸ this)
end Br
end UnramifiedPlaces.BasedRingRigidity
