import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.LocalDefs
namespace ArtinSoluble.L.Multivectors
open Filter Loc Blk.StrictBoundaryNorm
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {G : Type} [CommGroup G] [TopologicalSpace G]

theorem eventually_wild {E : Edge p G} {φ : Kˣ →ₜ* G} (hE : Blk.IsLocal E φ) (ν : Chars Kˣ ℂ_[p]) {m : ℕ} (hm : 0 < m) :
    ∀ᶠ χ in E.near ℂ_[p], Wild m (ν * χ.comp φ) := by
  have := NeZero.of_pos hm
  have one : ‖(gen K : K)‖ = 1 :=
    (IsUltrametricDist.norm_eq_of_add_norm_lt_max (y := (-1 : K)) (lt_max_of_lt_right (by rw [← sub_eq_add_neg, norm_neg, norm_one]; exact gen_lt))).trans
      (by rw [norm_neg, norm_one])
  suffices ∀ ζ : rootsOfUnity m ℂ_[p], ∀ᶠ χ in E.near ℂ_[p], sm (ν * χ.comp φ) (gen K) ≠ ζ from
    (eventually_all.2 this).mono fun χ h => ⟨_, one, fun e => h ⟨_, e⟩ rfl⟩
  intro ζ
  obtain ⟨r, r0, r1, hr⟩ : ∃ r, (p : ℝ)⁻¹ ≤ r ∧ r < 1 ∧ (‖(ζ / ν (gen K) : ℂ_[p]ˣ).1 - 1‖ < 1 → ‖(ζ / ν (gen K) : ℂ_[p]ˣ).1 - 1‖ ≤ r) :=
    (em _).elim (fun h => ⟨_, le_max_left .., max_lt (Pow.inv_p_lt p) h, fun _ => le_max_right ..⟩) fun h => ⟨_, le_rfl, Pow.inv_p_lt p, h.elim⟩
  have pos {r} (h : (p : ℝ)⁻¹ ≤ r) := (Pow.inv_p_pos p).le.trans h
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (Pow.inv_p_pos p) r1
  filter_upwards [hE.strict ℂ_[p] c] with χ h e
  have key {r} (a : (p : ℝ)⁻¹ ≤ r) (b : r < 1) : ζ / ν (gen K) ∈ Pow.nearOne _ (pos a) b ↔ χ (φ (gen K)) ∈ Pow.nearOne _ (pos a) b := by
    rw [← e, sm, Chars.div_apply, Chars.mul_apply, mul_div_assoc, mul_div_cancel_left, div_eq_mul_inv, algHom, Chars.prod_apply]
    refine mul_mem_cancel_right (inv_mem (prod_mem fun σ _ => ?_))
    rw [Chars.zpow_apply]
    refine zpow_mem (?_ : _ ∈ Pow.nearOne _ (pos a) b) _
    show ‖embIn ℂ_[p] σ (p + 1) - 1‖ ≤ r
    rwa [map_add, map_one, map_natCast, add_sub_cancel_right, Pow.norm_p]
  have lt := max_lt (Pow.inv_p_lt p) h.scale.lt
  have : ‖Blk.tOf (χ.comp φ)‖ ≤ r := (key r0 r1).1 (hr (lt_of_le_of_lt ((key (le_max_left ..) lt).2 (le_max_right _ ‖Blk.tOf (χ.comp φ)‖)) lt))
  exact hc.not_ge ((Pow.norm_p p ℂ_[p]).ge.trans (h.prime.trans (by gcongr)))

end ArtinSoluble.L.Multivectors
