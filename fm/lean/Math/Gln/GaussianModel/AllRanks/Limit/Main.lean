import Gln.GaussianModel.AllRanks.Defs.Shtukas
import Gln.GaussianModel.AllRanks.Limit.ToricClasses.Places
import Gln.GaussianModel.AllRanks.Limit.ToricClasses.HodgeSignLimit
import Gln.GaussianModel.AllRanks.Limit.ToricClasses.UnitAction
import Gln.GaussianModel.AllRanks.Limit.ToricClasses.TubeGreenFunction
import Gln.GaussianModel.AllRanks.Limit.PlaceSymmetries

namespace Grand.Limit

open Build Filter Topology
open Chow (of)

variable {n : ℕ}

theorem re_num_prod_eq_zero {P : Type} [Classes n P] {k : ℕ} {E Z : P → ℝ} {H : Fin k → P → ℝ} (pos : 0 ≤ E) (hZ : IsConvex Z) (c : ∀ i, IsConvex (H i))
    (h : num (cls Z * cls E * (cls fun p => ∑ i, H i p) ^ k) = 0) : (num (cls Z * cls E * ∏ i, cls (H i))).re = 0 := by
  have h := congrArg Complex.re h
  rw [cls_sum fun i _ => (c i).tame, Fintype.sum_pow, Finset.mul_sum, map_sum, Complex.re_sum] at h
  refine (Finset.sum_eq_zero_iff_of_nonneg fun f _ => ?_).1 h id (Finset.mem_univ _)
  rw [mul_comm (cls Z), mul_assoc]
  exact re_num_nonneg pos (mul_mem hZ.mem_nef (prod_mem fun _ _ => (c _).mem_nef))

theorem exists_setting [HasField n] (hn : 2 ≤ frank n) (Y : Shtukas n) : ∃ P : Type, Nonempty (Setting n P) := by
  obtain ⟨k₁, places⟩ := Y.places
  obtain ⟨k₂, exceptional⟩ := Y.exceptional
  obtain ⟨k, -, ψ, sum, cube⟩ := exists_cube n (max k₁ k₂)
  obtain ⟨l, hl, approx⟩ := exists_approx n k
  obtain ⟨r, C, hC, exponent⟩ := exists_exponent (HasField.pos n).ne' l
  have gauges {j} (h : j ≤ max k₁ k₂) : Summable fun i => (C • ψ i).gauge j := (sum.mul_left |C|).of_nonneg_of_le (fun _ => Test.gauge_nonneg ..)
    fun i => (gauge_le_size ..).trans ((size_mono h _).trans_eq (size_smul ..))
  have under {c : Chain n} {m} (h : c.HasMajorant (fun i => C • ψ i) m) : HasOrder k c ∧ C * maj k c ≤ m :=
    (hasOrder_and_majorant_le (M := m / C) fun φ s => let ⟨a, b, e⟩ := cube ⟨φ, s⟩; hasSum_le (fun i => (le_abs_self _).trans <| by
      simpa [abs_of_pos hC, hC.ne'] using mul_le_of_le_one_left (abs_nonneg (c.val (ψ i))) (b i)) (e c) (HasSum.div_const h C)).imp id (le_div_iff₀' hC).1
  obtain ⟨c₀, m₀, f₀, h₀, tube, sees⟩ := exceptional _ (gauges (le_max_right ..))
  have ne₀ := val_ne_zero tube fun φ => (exponent φ).imp fun _ h => h.2 _
  obtain ⟨o, rfl, rfl⟩ : ∃ o : Orders n, o.weak = k ∧ o.scale = C :=
    ⟨⟨k, l, r, C, hl, hC, approx, exponent, c₀, f₀, (under h₀).1, ne₀⟩, rfl, rfl⟩
  obtain ⟨m, hY, hv, hw⟩ : ∃ m : Model (Exponent n) (frank n) o.Place, m.Y = Y.numbers ∧ (∀ p, m.val p = p.chain.val) ∧ ∀ p, m.weak p = o.scale * maj o.weak p.chain := by
    refine ⟨⟨Y.numbers, by omega, Y.signed, fun p => p.chain.val, fun p => o.scale * maj o.weak p.chain,
      fun p => mul_le_mul_of_nonneg_left (p.weak.mono o.le).2 hC.le, ⟨?_, fun ⟨φ, e⟩ => ⟨φ.val, e.symm⟩⟩,
      fun h ε hε => by simpa only [mul_assoc] using h.1 _ (mul_pos hε hC), ?_⟩, rfl, fun _ => rfl, fun _ => rfl⟩
    · rintro ⟨φ, rfl⟩
      exact (o.exponent φ).imp fun _ e => funext fun p => e.2 _
    refine (places _ (gauges (le_max_left ..))).imp fun K h ε D Δ hε t p a b => h ε D Δ hε t p fun c m f hm => ?_
    obtain e | ne := eq_or_ne c.val 0
    · have m0 := HasSum.nonneg (fun _ => abs_nonneg _) hm
      simp [e, t.map_zero, (p _).toric.map_zero, m0, hε]
    · exact ⟨neg_le_of_abs_le ((a ⟨c, f, (under hm).1, ne⟩).trans (mul_le_mul_of_nonneg_left (under hm).2 hε.le)),
        fun j => (b j ⟨c, f, (under hm).1, ne⟩).trans (under hm).2⟩
  let _ : Module ℚ (Exponent n) := Module.compHom _ (algebraMap ℚ ℝ)
  let S : PlacesWithClasses n o.Place := { o.places, m.classes with }
  have scale {f : o.Place → o.Place} {K} (h : ∀ p, maj o.weak (f p).chain ≤ K * maj o.weak p.chain) (p) : m.weak (f p) ≤ K * m.weak p := by
    rw [hw, hw, mul_left_comm]; exact mul_le_mul_of_nonneg_left (h p) hC.le
  refine ⟨o.Place, ⟨{ toPlacesWithClasses := S, two_le := hn, symmetries := ⟨fun g => ?_, ?_, ⟨c₀, f₀, (under h₀).1, ne₀⟩, tube, fun E t pos lt => ?_⟩ }⟩⟩
  · obtain ⟨K, hK⟩ := exists_majorant_smul g.1 o.weak
    obtain ⟨T, a, b, c⟩ := m.exists_pull (g • ·) _ (by simpa only [hv] using Orders.val_smul (o := o) g) (scale fun p => (hK _ p.weak).2)
    exact ⟨T, ⟨S.convex_act g, a, b _⟩, c _ fun Δ p => by rw [hY, ← inv_pow, ← map_inv]; exact Y.act g⁻¹ Δ p⟩
  · obtain ⟨T, a, b, -⟩ := m.exists_pull .mirror _ (by simpa only [hv] using Orders.val_mirror (o := o)) (scale fun p => p.weak.hasOrder_fieldMirror.2)
    exact ⟨T, S.convex_mirror, a, b _⟩
  by_contra! null
  obtain ⟨D, a⟩ := m.approx_tame t
  have ext (p : o.Place) : Function.extend Orders.Place.chain E 0 p.chain = E p := S.chain_injective.extend_apply ..
  refine lt.ne' ((ext _).symm.trans (sees _ D (Function.extend_nonneg pos le_rfl) a.toric (fun ε hε => (a.eventually hε).mono fun j h c M f hM => ?_) ?_))
  · obtain e | ne := eq_or_ne c.val 0
    · rw [Function.extend_apply' _ _ _ fun ⟨p, k⟩ => p.ne_zero (k ▸ e), e, (a.toric j).map_zero]
      simpa using mul_nonneg hε.le (HasSum.nonneg (fun _ => abs_nonneg _) hM)
    · have := h ⟨c, f, (under hM).1, ne⟩
      rw [hv, hw, ← ext] at this
      exact this.trans (mul_le_mul_of_nonneg_left (under hM).2 hε.le)
  intro Z b Δ pZ eZ p
  have cl {Δ} (h : IsPolytope Δ) : m.gauge.inc (of Δ) = cls fun p => Δ (m.val p) := ((m.convex h).tame.cls_eq.trans (m.lim_polytope h)).symm
  have t : Tendsto (fun j => m.gauge.inc (of Z * of (D j) * ∏ i, of (Δ i))) atTop
      (𝓝 ((cls fun p => Z (m.val p)) * cls E * ∏ i, cls fun p => Δ i (m.val p) : Class o.Place)) := by
    simp only [map_mul, map_prod, cl pZ, cl (p _), t.cls_eq]
    exact (a.tendsto.const_mul _).mul_const _
  refine hY ▸ (Model.tendsto_num t).mono_right (congrArg 𝓝 (?_ : 0 = (num (P := o.Place) _).re)).ge
  rw [cls_congr fun p => (congrArg Z (hv p)).trans (eZ _), cls_real_mul, smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
  refine (mul_eq_zero_of_right _ (re_num_prod_eq_zero pos isConvex_z (fun i => m.convex (p i)) (null _ ?_))).symm
  obtain ⟨s, hs, e⟩ := IsPolytope.fun_sum (s := .univ) fun i _ => p i
  exact ⟨s, hs, funext fun q => by rw [hv]; exact congrFun e _⟩

end Grand.Limit
