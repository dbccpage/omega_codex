import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.ChangeOfLift

namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open Multiplicative Filter Topology MulAut
theorem infiniteOnDeepLevels_of_hypotheses (_ : M.ExistsDeepLevels₂) (a1 : M.A1) (a3 : M.A3) : InfiniteOnDeepLevels := by
  rintro p hp M τ s q u ⟨⟨c, -, -⟩, -, b⟩ inf
  by_contra! H
  have : MeasureValuedCocycles.Pf M.Q := {}
  obtain ⟨E, _, _, _, j, κ, π, σ, l, -, cj, ij, cπ, kπ, hκ, -, cl, h1, h2⟩ := sd_E M.pro c
  have := V.profinite_t2Space (B := E)
  have : TotallyDisconnectedSpace (Multiplicative ℤ_[p]) := inferInstanceAs (TotallyDisconnectedSpace ℤ_[p])
  have : T2Space (Multiplicative ℤ_[p]) := inferInstanceAs (T2Space ℤ_[p])
  have ct (z) : Continuous (τ z) := c.comp (.prodMk_right z)
  have pw (n m : ℕ) : τ (ofAdd n) ^ m = τ (ofAdd (n * m : ℕ)) := by rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm, Nat.cast_mul]
  obtain ⟨N₁, a1⟩ := a1 p M
  refine (Subgroup.exists_pow_mem_of_relIndex_ne_zero (a3 p M E _ j κ π cj ij cπ kπ hκ (fun e => (b (π e)).elim fun w o => ⟨fun i => l e * w i, h2 e ▸ ⟨(continuous_const.mul o.1).mul continuous_const,
    fun i => (congrArg (conj (l e)) (o.2 i)).trans (by simp [mul_assoc])⟩⟩) fun N => ?_) (a := τ (ofAdd (1 : ℕ))) ⟨σ (ofAdd (1 : ℕ)), by rw [h2, (h1 _).1, ← one_mul (σ _), ← map_one j, (h1 _).2]; simp⟩).elim
    fun n w => inf _ (mul_ne_zero one_ne_zero w.1.ne') (pw 1 n ▸ w.2.2.1)
  obtain ⟨L, le, cr, n, n0, d, g⟩ := H (N ⊓ N₁)
  obtain ⟨m, m0, t, -⟩ := C.exists_pow_trivial_on_level (p := p) (C.Ke_of_Cr cr (ct (ofAdd n)))
  have gm (m : ℕ) : L.In ⇑(τ (ofAdd n) ^ m) (conj (d ^ m)) := m.rec (fun s t e => by rw [show t = s from Subtype.ext e]; simp) fun m i s t e => by
    rw [pow_succ, map_mul, MulAut.mul_apply, ← g s ⟨_, cr.2 _ (ct _) _ s.2⟩ rfl]
    exact i _ t (by rw [pow_succ] at e; exact e)
  have fx := (b (ofAdd (n * m : ℕ))).elim fun w o => a1 L (fun y a => (le a).2) _ w _ o (pw n m ▸ t) (pw n m ▸ gm m)
  have k0 : ((n * m : ℕ) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero n0 m0)
  refine ⟨L.O, fun y a => (le a).1, ?_⟩
  filter_upwards [(cl.tendsto' 1 1 (by simpa using (h1 1).2 1)).eventually_mem (cr.1.mem_nhds (one_mem _)), ((continuous_toAdd.comp cπ).norm.tendsto' 1 0 (by simp)).eventually_lt_const (norm_pos_iff.2 k0)] with e a r f o
  obtain ⟨z, hz⟩ := (ValuationRing.dvd_total ((n * m : ℕ) : ℤ_[p]) (π e).toAdd).resolve_right fun ⟨y, x⟩ => r.not_ge (by rw [x, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) y.norm_le_one)
  have i (y) : f (l e * y * (l e)⁻¹) = f y := by
    by_cases v : y ∈ L.O.toSubgroup
    · rw [← add_left_inj (f (l e)), ← o.2.2 _ (mul_mem (mul_mem a v) (inv_mem a)) _ a, inv_mul_cancel_right, o.2.2 _ a _ v, add_comm]
    · rw [o.2.1 y v, o.2.1 _ (mt (Subgroup.le_normalizer a y).2 v)]
  refine funext fun y => h2 e ▸ (i _).trans ?_
  rw [show π e = ofAdd (_ * z) from hz]
  refine PadicInt.denseRange_natCast.induction_on (p := fun z => f (τ (ofAdd (((n * m : ℕ) : ℤ_[p]) * z)) y) = f y) z (isClosed_eq (o.1.comp ((c.comp (.prodMk_left y)).comp (continuous_const_mul _))) continuous_const) fun r => ?_
  rw [← Nat.cast_mul, ← pw]
  exact r.rec rfl fun r v => by rw [pow_succ']; exact (congrFun (fx f o) _).trans v
end ProPGrothendieck.SO.SurfaceGraphMultiplier
