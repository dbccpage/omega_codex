import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RootFixingStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
theorem exists_iterate_preservesValuationSubring {Ω : Type} [Field Ω] (g : Ω ≃+* Ω) (k : ℕ) : ∃ h : Ω ≃+* Ω, ⇑h = g^[k] ∧ ∀ V, PreservesValuationSubring₂ V g → PreservesValuationSubring₂ V h := by
  induction k with
  | zero => exact ⟨.refl Ω, rfl, fun _ _ _ => Iff.rfl⟩
  | succ k ih =>
    obtain ⟨h, a, b⟩ := ih
    exact ⟨g.trans h, by rw [Function.iterate_succ, ← a]; rfl, fun V v x => (b V v _).trans (v x)⟩
theorem t2_of (hy : RootFixingSubgroupProperties) (hr : RootFixingNearOne) : T2 := by
  intro l _ Ω _ _ _ g V fo cy kv vl lu W kw wt wl
  have pp : l.Prime := Fact.out
  have l0 : (l : Ω) ≠ 0 := Nat.cast_ne_zero.2 pp.ne_zero
  suffices h : ∀ a ∈ W, IterateFixesPowerRoots l g a from fun a => (W.mem_or_inv_mem a).elim (h a) fun m => by
    simpa using (hy l Ω g V fo cy 1).1 _ (h 1 W.one_mem) (h _ m)
  intro a aw
  by_contra na
  obtain ⟨x, hx⟩ : ∃ x, x ∉ W := not_forall.1 fun h => wt (top_le_iff.1 fun x _ => h x)
  have x0 : x ≠ 0 := fun e => hx (e ▸ W.zero_mem)
  have x1 : W.valuation x⁻¹ < 1 := W.mem_nonunits_iff.1 (W.inv_mem_nonunits_iff.2 (.inr hx))
  obtain ⟨m, m0, hm⟩ := fo x
  obtain ⟨n, -, r, r0, b, rfl, b1, b2⟩ := (hy l Ω g V fo cy a).2.2.2 na 0 m m0
  obtain ⟨h, hh, ke⟩ := exists_iterate_preservesValuationSubring g (m * r)
  have hx : h x = x := by rw [hh, Function.iterate_mul]; exact Function.iterate_fixed hm r
  have fo' : HasFiniteOrbits h := fun a => (fo a).imp fun j q => ⟨q.1, hh ▸ Function.IsPeriodicPt.iterate q.2 _⟩
  have cy' : FixesPowerRootsOfUnity l h := fun n z e => hh ▸ Function.iterate_fixed (cy n z e) _
  rw [← hh] at b1 b2
  have b0 : b ≠ 0 := fun e => b2 (by rw [e, map_zero])
  have bw : W.valuation b ≤ 1 := (pow_le_one_iff (pow_ne_zero n pp.ne_zero)).1 (by rw [← map_pow]; exact (W.valuation_le_one_iff _).2 aw)
  have key : ∀ w, w ≠ 0 → h (w ^ l) = w ^ l → W.valuation (w ^ l) < 1 → V.valuation (w ^ l)⁻¹ < V.valuation (l ^ 2) → h w = w := fun w w0 f p q => by
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (1 + w ^ l) pp.pos
    have d1 := (hy l Ω h V fo' cy' (1 + w ^ l)).2.2.1 (by rw [map_add, map_one, f]) ((hr l Ω h W fo' cy' (ke W kw)).2 wl _ (by rwa [add_sub_cancel_left])) 1 d (by rw [pow_one, hd])
    have d0 : d ≠ 0 := fun e => by
      rw [e, zero_pow pp.ne_zero, eq_comm, add_eq_zero_iff_neg_eq] at hd
      simp [← hd] at p
    have e : (d / w) ^ l = 1 + (w ^ l)⁻¹ := by rw [div_pow, hd]; field_simp; ring
    have := (hr l Ω h V fo' cy' (ke V kv)).1 (d / w) (by rw [e, map_add, map_one, map_inv₀, f]) (by rwa [e, add_sub_cancel_left])
    rw [map_div₀, d1, div_eq_mul_inv, div_eq_mul_inv] at this
    exact inv_injective (mul_left_cancel₀ d0 this)
  have sm : ∀ y (N k : ℕ), (l : Ω) ^ N * y ∈ V → V.valuation (l ^ (N + k + 3) * y) < V.valuation (l ^ 2) := fun y N k q => by
    rw [show (l : Ω) ^ (N + k + 3) * y = l ^ 2 * (l * (l ^ k * (l ^ N * y))) by ring, map_mul]
    refine mul_lt_of_lt_one_right (zero_lt_iff.2 ((map_ne_zero _).2 (pow_ne_zero _ l0))) ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (mul_mem (pow_mem (natCast_mem V l) _) q))) vl
  obtain ⟨N, n1, -⟩ := lu x x0
  obtain ⟨M, n2, -⟩ := lu (x / b ^ l) (div_ne_zero x0 (pow_ne_zero _ b0))
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((l : Ω) ^ (N + M + 3) * x)⁻¹ pp.pos
  have w0 : w ≠ 0 := fun e => inv_ne_zero (mul_ne_zero (pow_ne_zero _ l0) x0) (by rw [← hw, e, zero_pow pp.ne_zero])
  have f : h (w ^ l) = w ^ l := by rw [hw, map_inv₀, map_mul, map_pow, map_natCast, hx]
  have p : W.valuation (w ^ l) < 1 := by rwa [hw, mul_inv, map_mul, map_inv₀, map_pow, wl, one_pow, inv_one, one_mul]
  have k1 := key w w0 f p (by rw [hw, inv_inv]; exact sm x N M n1)
  have k2 := key (w * b) (mul_ne_zero w0 b0) (by rw [mul_pow, map_mul, f, b1]) (by
    rw [mul_pow, map_mul, map_pow _ b]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' bw _)) p) (by
    rw [mul_pow, hw, mul_inv, inv_inv, mul_assoc, ← div_eq_mul_inv, add_comm N]
    exact sm _ M N n2)
  rw [map_mul, k1] at k2
  exact b2 (mul_left_cancel₀ w0 k2)
end ProPGrothendieck.Birational₂
