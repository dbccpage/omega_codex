import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RankOneValuationStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.KummerTheory.RootOfFixedElement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.KummerTheory.RootBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.KummerTheory.Iteration

noncomputable section
namespace ProPGrothendieck.Birational₂
theorem valuation_mul_pow_mul_lt_sq {l : ℕ} {Ω : Type} [Field Ω] (l0 : (l : Ω) ≠ 0) (U : ValuationSubring Ω) (vl : U.valuation l < 1) {s y : Ω} (N k : ℕ) (hs : s ∈ U) (q : (l : Ω) ^ N * y ∈ U) :
    U.valuation ((l * s) ^ (N + k + 3) * y) < U.valuation (l ^ 2) := by
  rw [show ((l : Ω) * s) ^ (N + k + 3) * y = l ^ 2 * (l * (s ^ (N + k + 3) * l ^ k * (l ^ N * y))) by ring, map_mul]
  refine mul_lt_of_lt_one_right (zero_lt_iff.2 ((map_ne_zero _).2 (pow_ne_zero _ l0))) ?_
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 (mul_mem (mul_mem (pow_mem hs _) (pow_mem (natCast_mem U l) _)) q))) vl
theorem t3_one (l : ℕ) [hl : Fact l.Prime] (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (g : Ω ≃+* Ω) (V W : ValuationSubring Ω) (fo : HasFiniteOrbits g) (cy : FixesPowerRootsOfUnity l g)
    (kv : PreservesValuationSubring₂ V g) (kw : PreservesValuationSubring₂ W g) (vl : V.valuation l < 1) (wl : W.valuation l < 1) (lu : ∀ a ≠ 0, IsUnitAwayFromPrime l V a ∧ IsUnitAwayFromPrime l W a)
    (rk : ∀ a, V.valuation a < 1 → ∃ n : ℕ, V.valuation (a ^ n) ≤ V.valuation l) (x : Ω) (xw : x ∈ W) (xv : x ∉ V) (a : Ω) : IterateFixesPowerRoots l g a := by
  have hr := rootFixingNearOne_of_subgroupProperties rootFixingSubgroupProperties_holds
  have pp := hl.out
  have l0 : (l : Ω) ≠ 0 := Nat.cast_ne_zero.2 pp.ne_zero
  by_contra na
  have x0 : x ≠ 0 := fun e => xv (e ▸ V.zero_mem)
  obtain ⟨j, hj⟩ := rk x⁻¹ (V.mem_nonunits_iff.1 (V.inv_mem_nonunits_iff.2 (.inr xv)))
  have tv : x⁻¹ ^ j / l ∈ V := by
    rw [← V.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ hj zero_le'
  have ts : ((l : Ω) * x ^ (2 * j))⁻¹ = l * (x⁻¹ ^ j / l) ^ 2 := by rw [inv_pow, mul_comm 2 j, pow_mul]; field_simp
  obtain ⟨m, m0, hm⟩ := fo x
  obtain ⟨n, -, r, r0, b, -, b1, b2⟩ := (rootFixingSubgroupProperties_holds l Ω g V fo cy a).2.2.2 na 0 m m0
  obtain ⟨h, hh, fo', cy', ke⟩ := exists_iterate_fixesPowerRootsOfUnity fo cy (m * r)
  have hx : h x = x := by rw [hh, Function.iterate_mul]; exact Function.iterate_fixed hm r
  rw [← hh] at b1 b2
  have b0 : b ≠ 0 := fun e => b2 (by rw [e, map_zero])
  have key : ∀ w, w ≠ 0 → h (w ^ l) = w ^ l → W.valuation (w ^ l) < W.valuation (l ^ 2) → V.valuation (w ^ l)⁻¹ < V.valuation (l ^ 2) → h w = w := fun w w0 f p q => by
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (1 + w ^ l) pp.pos
    have d1 := (hr l Ω h W fo' cy' (ke W kw)).1 d (by rw [hd, map_add, map_one, f]) (by rwa [hd, add_sub_cancel_left])
    have d0 : d ≠ 0 := fun e => by
      rw [e, zero_pow pp.ne_zero, eq_comm, add_eq_zero_iff_neg_eq] at hd
      have := p.trans_le ((W.valuation_le_one_iff _).2 (pow_mem (natCast_mem W l) 2))
      simp [← hd] at this
    have e : (d / w) ^ l = 1 + (w ^ l)⁻¹ := by rw [div_pow, hd]; field_simp; ring
    have := (hr l Ω h V fo' cy' (ke V kv)).1 (d / w) (by rw [e, map_add, map_one, map_inv₀, f]) (by rwa [e, add_sub_cancel_left])
    rw [map_div₀, d1, div_eq_mul_inv, div_eq_mul_inv] at this
    exact inv_injective (mul_left_cancel₀ d0 this)
  obtain ⟨⟨N, -, n1, -⟩, M, n2, -⟩ := lu (b ^ l) (pow_ne_zero _ b0)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (((l : Ω) * x ^ (2 * j)) ^ (N + M + 3)) pp.pos
  have w0 : w ≠ 0 := fun e => pow_ne_zero (N + M + 3) (mul_ne_zero l0 (pow_ne_zero (2 * j) x0)) (by rw [← hw, e, zero_pow pp.ne_zero])
  have f : h (w ^ l) = w ^ l := by rw [hw, map_pow, map_mul, map_pow, map_natCast, hx]
  have k1 := key w w0 f (by simpa only [mul_one, hw] using valuation_mul_pow_mul_lt_sq l0 W wl (y := 1) N M (pow_mem xw (2 * j)) (by rw [mul_one]; exact pow_mem (natCast_mem _ _) _))
    (by rw [hw, ← inv_pow, ts]; simpa only [mul_one] using valuation_mul_pow_mul_lt_sq l0 V vl (y := 1) N M (pow_mem tv 2) (by rw [mul_one]; exact pow_mem (natCast_mem _ _) _))
  have k2 := key (w * b) (mul_ne_zero w0 b0) (by rw [mul_pow, map_mul, f, b1]) (by
    rw [mul_pow, hw, add_comm N]
    exact valuation_mul_pow_mul_lt_sq l0 W wl M N (pow_mem xw _) n2) (by
    rw [mul_pow, hw, mul_inv, ← inv_pow, ts]
    exact valuation_mul_pow_mul_lt_sq l0 V vl N M (pow_mem tv 2) n1)
  rw [map_mul, k1] at k2
  exact b2 (mul_left_cancel₀ w0 k2)
theorem t3_holds : T3 := by
  intro l _ Ω _ _ _ g V fo cy W kv kw vl wl lu rk
  refine or_iff_not_imp_right.2 fun h => le_antisymm (fun x xv => by_contra fun xw => h ?_) fun x xw => by_contra fun xv => h ?_
  · exact t3_one l Ω g W V fo cy kw kv wl vl (fun a o => (lu a o).symm) (fun a => (rk a).2) x xv xw
  · exact t3_one l Ω g V W fo cy kv kw vl wl lu (fun a => (rk a).1) x xw xv
end ProPGrothendieck.Birational₂
