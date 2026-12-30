import Mathlib

set_option autoImplicit false

open Filter Topology

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives

variable {ℓ : ℕ} [Fact ℓ.Prime] {T : Type} [AddCommGroup T] {w w' : ℕ}

namespace TorsionBases

variable {b : (Fin w → ℚ_[ℓ]) →+ T} {b' : (Fin w' → ℚ_[ℓ]) →+ T}

theorem apply_eq_iff (hb : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) (u v : Fin w → ℚ_[ℓ]) :
    b u = b v ↔ u ∈ Metric.closedBall v 1 := by
  rw [← sub_eq_zero, ← map_sub, hb, mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg zero_le_one]

theorem eventually_apply_eq (hb : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) (v : Fin w → ℚ_[ℓ]) :
    ∀ᶠ u in 𝓝 v, b u = b v :=
  mem_of_superset (Metric.closedBall_mem_nhds v one_pos) fun u => (apply_eq_iff hb u v).2

theorem eq_of_forall_smul (hb : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) {u v : Fin w → ℚ_[ℓ]}
    (h : ∀ c : ℚ_[ℓ], b (c • u) = b (c • v)) : u = v := by
  by_contra hne
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[ℓ] (1 / ‖u - v‖)
  have hle := (apply_eq_iff hb _ _).1 (h c)
  rw [mem_closedBall_iff_norm, ← smul_sub, norm_smul] at hle
  rw [div_lt_iff₀ (norm_sub_pos_iff.2 hne)] at hc
  exact hc.not_ge hle

theorem apply_smul_eq (hb : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) (hb' : ∀ v, b' v = 0 ↔ ∀ i, ‖v i‖ ≤ 1)
    {v : Fin w → ℚ_[ℓ]} {u : Fin w' → ℚ_[ℓ]} (h : b' u = b v) (c : ℤ_[ℓ]) :
    b' ((c : ℚ_[ℓ]) • u) = b ((c : ℚ_[ℓ]) • v) := by
  have hc : Continuous fun d : ℤ_[ℓ] => (d : ℚ_[ℓ]) := continuous_subtype_val
  obtain ⟨n, hu, hv⟩ := PadicInt.denseRange_natCast.mem_nhds
    ((((hc.tendsto c).smul_const u).eventually (eventually_apply_eq hb' _)).and
      (((hc.tendsto c).smul_const v).eventually (eventually_apply_eq hb _)))
  rw [← hu, ← hv, PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul,
    map_nsmul, h]

theorem exists_forall_smul (hb : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1)
    (hb' : ∀ v, b' v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) (hr : ∀ v, b v ∈ b'.range) (v : Fin w → ℚ_[ℓ]) :
    ∃ u, ∀ c : ℚ_[ℓ], b' (c • u) = b (c • v) := by
  let S (c : ℚ_[ℓ]ˣ) : Set (Fin w' → ℚ_[ℓ]) := {u | b' (c.1 • u) = b (c.1 • v)}
  have hsub (c d : ℚ_[ℓ]ˣ) (h : ‖c.1‖ ≤ ‖d.1‖) : S d ⊆ S c := fun u hu => by
    have : b' ((c.1 / d.1) • d.1 • u) = b ((c.1 / d.1) • d.1 • v) := apply_smul_eq hb hb' hu
      ⟨c.1 / d.1, (norm_div _ _).trans_le (div_le_one_of_le₀ h (norm_nonneg _))⟩
    rwa [smul_smul, smul_smul, div_mul_cancel₀ _ d.ne_zero] at this
  have hdir : Directed (· ⊇ ·) S := fun c d => (le_total ‖c.1‖ ‖d.1‖).elim
    (fun h => ⟨d, hsub c d h, subset_rfl⟩) fun h => ⟨c, subset_rfl, hsub d c h⟩
  have hS (c : ℚ_[ℓ]ˣ) : (S c).Nonempty ∧ IsCompact (S c) := by
    obtain ⟨x, hx⟩ := hr (c.1 • v)
    let e : (Fin w' → ℚ_[ℓ]) ≃ₜ (Fin w' → ℚ_[ℓ]) := Homeomorph.smulOfNeZero c.1 c.ne_zero
    have : S c = e ⁻¹' Metric.closedBall x 1 :=
      Set.ext fun u => hx.symm.congr_right.trans (apply_eq_iff hb' _ x)
    rw [this]
    exact ⟨(Metric.nonempty_closedBall.2 zero_le_one).preimage e.surjective,
      e.isCompact_preimage.2 (isCompact_closedBall x 1)⟩
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hdir
    (fun c => (hS c).1) (fun c => (hS c).2) fun c => (hS c).2.isClosed
  refine ⟨u, fun c => ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact Set.mem_iInter.1 hu (Units.mk0 c hc)

end TorsionBases

open TorsionBases

theorem exists_pow_smul_eq_zero (b : (Fin w → ℚ_[ℓ]) →+ T) (hb : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1)
    (v : Fin w → ℚ_[ℓ]) : ∃ n : ℕ, ℓ ^ n • b v = 0 := by
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (Padic.norm_p_lt_one (p := ℓ))).smul_const v).eventually (eventually_apply_eq hb _)).exists
  rw [zero_smul, map_zero, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul] at hn
  exact ⟨n, hn⟩

theorem linearMap_eq_of_torsion {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
    (b : (Fin w → ℚ_[ℓ]) →+ T) (hb : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1)
    {M M' : V →ₗ[ℚ_[ℓ]] Fin w → ℚ_[ℓ]} (h : ∀ v, b (M v) = b (M' v)) : M = M' :=
  LinearMap.ext fun v => eq_of_forall_smul hb fun c => by rw [← M.map_smul, h, M'.map_smul]

theorem TorsionBases.exists_linearMap {b : (Fin w → ℚ_[ℓ]) →+ T} {b' : (Fin w' → ℚ_[ℓ]) →+ T}
    (hb : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) (hb' : ∀ v, b' v = 0 ↔ ∀ i, ‖v i‖ ≤ 1)
    (hr : ∀ v, b v ∈ b'.range) :
    ∃ M : (Fin w → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Fin w' → ℚ_[ℓ], ∀ v, b' (M v) = b v := by
  choose f hf using exists_forall_smul hb hb' hr
  have hadd (u v) : f (u + v) = f u + f v :=
    eq_of_forall_smul hb' fun c => by simp only [hf, smul_add, map_add]
  have hsmul (d : ℚ_[ℓ]) (v) : f (d • v) = d • f v :=
    eq_of_forall_smul hb' fun c => by simp only [hf, smul_smul]
  exact ⟨⟨⟨f, hadd⟩, hsmul⟩, fun v => by simpa using hf v 1⟩

theorem exists_equiv_of_torsion (b : (Fin w → ℚ_[ℓ]) →+ T) (b' : (Fin w' → ℚ_[ℓ]) →+ T)
    (hb : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) (hb' : ∀ v, b' v = 0 ↔ ∀ i, ‖v i‖ ≤ 1)
    (hr : ∀ x (n : ℕ), ℓ ^ n • x = 0 → x ∈ b.range)
    (hr' : ∀ x (n : ℕ), ℓ ^ n • x = 0 → x ∈ b'.range) :
    ∃ e : (Fin w → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] Fin w' → ℚ_[ℓ], ∀ v, b' (e v) = b v := by
  obtain ⟨M, hM⟩ := exists_linearMap hb hb' fun v => (exists_pow_smul_eq_zero b hb v).elim (hr' _)
  obtain ⟨N, hN⟩ := exists_linearMap hb' hb fun v => (exists_pow_smul_eq_zero b' hb' v).elim (hr _)
  have hMN : M ∘ₗ N = .id := linearMap_eq_of_torsion b' hb' fun v => (hM _).trans (hN v)
  have hNM : N ∘ₗ M = .id := linearMap_eq_of_torsion b hb fun v => (hN _).trans (hM v)
  exact ⟨⟨M, N, LinearMap.congr_fun hNM, LinearMap.congr_fun hMN⟩, hM⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
