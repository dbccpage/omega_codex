import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical

theorem am_iso {L F : Type} [NormedField L] [NormedField F] (g : L →+* F) (u : L) (h0 : 0 < ‖u‖) (h1 : ‖u‖ < 1)
    (hu : ‖g u‖ = ‖u‖) (hb : ∀ x, ‖x‖ ≤ 1 → ‖g x‖ ≤ 1) : Isometry g := by
  have hle : ∀ x, ‖g x‖ ≤ ‖x‖ := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx' := norm_pos_iff.mpr hx
    by_contra h
    push Not at h
    have hi : 1 < ‖u‖⁻¹ := (one_lt_inv₀ h0).mpr h1
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖u‖⁻¹ ((one_lt_div hx').mpr h)
    obtain ⟨m, hm1, hm2⟩ := exists_mem_Ioc_zpow (pow_pos hx' n) hi
    have hp : 0 < ‖u‖⁻¹ ^ (m + 1) := by positivity
    have h2 := hb (x ^ n / u⁻¹ ^ (m + 1)) (by
      rw [norm_div, norm_pow, norm_zpow, norm_inv]; exact (div_le_one hp).mpr hm2)
    rw [map_div₀, map_pow, map_zpow₀, map_inv₀, norm_div, norm_pow, norm_zpow, norm_inv, hu, div_le_one hp,
      zpow_add_one₀ (by positivity)] at h2
    rw [div_pow, lt_div_iff₀ (pow_pos hx' n)] at hn
    nlinarith
  refine AddMonoidHomClass.isometry_of_norm g fun x => le_antisymm (hle x) ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have := hle x⁻¹
  rw [map_inv₀, norm_inv, norm_inv] at this
  exact (inv_le_inv₀ (norm_pos_iff.mpr ((map_ne_zero g).mpr hx)) (norm_pos_iff.mpr hx)).mp this

theorem am_mem {L E : Type} [NormedField L] [Field E] (V : ValuationSubring E) (e : L →+* E) (u : L) (h1 : ‖u‖ < 1)
    (he : ∀ x, e x ∈ V ↔ ‖x‖ ≤ 1) (x : L) : ∃ n : ℕ, e u ^ n * e x ∈ V := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (‖x‖ + 1)⁻¹ by positivity) h1
  refine ⟨n, ?_⟩
  rw [← map_pow, ← map_mul, he, norm_mul, norm_pow]
  rw [← one_div, lt_div_iff₀ (by positivity)] at hn
  nlinarith [pow_nonneg (norm_nonneg u) n]

theorem am_holds : ValuationRingsMaximalIdealSurvives → RankOnePartOfValuation → UltrametricFieldAmalgamation := by
  intro a0 a1 k L M _ _ _ _ _ i j w h0 h1 hi hj
  have ni := hi.norm_map_of_map_zero (map_zero i)
  have nj := hj.norm_map_of_map_zero (map_zero j)
  let : NormedAlgebra k L := { i.toAlgebra with norm_smul_le := fun r x => ((norm_mul (i r) x).trans (by rw [ni])).le }
  let : NormedAlgebra k M := { j.toAlgebra with norm_smul_le := fun r x => ((norm_mul (j r) x).trans (by rw [nj])).le }
  obtain ⟨E, _, _, V, e, f, he, hf⟩ := a0 k L M w h0 h1
  have ce : ∀ x, e (i x) = algebraMap k E x := e.commutes
  have cf : ∀ x, f (j x) = algebraMap k E x := f.commutes
  have hw : algebraMap k E w ≠ 0 := (_root_.map_ne_zero _).mpr (norm_pos_iff.mp h0)
  have hv : V.valuation (algebraMap k E w) < 1 := by
    rw [← V.mem_nonunits_iff, ← inv_inv (algebraMap k E w), V.inv_mem_nonunits_iff]
    right
    rw [← map_inv₀, ← ce, he, ni, norm_inv, not_le]
    exact (one_lt_inv₀ h0).mpr h1
  obtain ⟨F, _, _, _, _, R, q, hR, hq, hq'⟩ := a1 E V _ _ hw hv h0 h1
  have me : ∀ x, (e : L →+* E) x ∈ R := fun x => (hR _).mpr (ce w ▸ am_mem V (e : L →+* E) (i w) (by rwa [ni]) he x)
  have mf : ∀ x, (f : M →+* E) x ∈ R := fun x => (hR _).mpr (cf w ▸ am_mem V (f : M →+* E) (j w) (by rwa [nj]) hf x)
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, q.comp ((e : L →+* E).codRestrict R me),
    q.comp ((f : M →+* E).codRestrict R mf), ?_, ?_, ?_⟩
  · exact am_iso _ (i w) (by rwa [ni]) (by rwa [ni]) ((hq _ (ce w)).trans (ni w).symm) fun x hx => hq' _ ((he x).mpr hx)
  · exact am_iso _ (j w) (by rwa [nj]) (by rwa [nj]) ((hq _ (cf w)).trans (nj w).symm) fun x hx => hq' _ ((hf x).mpr hx)
  · ext x
    exact congrArg q (Subtype.ext ((ce x).trans (cf x).symm))

end ProPGrothendieck.SurfaceActionLimitTower.A
