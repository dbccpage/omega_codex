import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.LocalRings.Localisation

set_option autoImplicit false

namespace AbsoluteGrothendieck.HolonomyTower.MeromorphicLocalRing
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section

theorem localRingsAtZero_holds (p : ℕ) [Fact p.Prime] : LocalRingsAtZero p := by
  intro CC _ _ _ _ io h β r b Q hL
  have : CharZero CC := charZero_of_injective_ringHom io.injective
  have hadd := beta_add_of_lin (m := 1) io hL.2.1
  have hβ0 := additiveForm_apply_zero (m := 1) hadd
  have hr : ∀ i, 0 < r i := fun i => (hL.2.2 i).1
  have hr' : ∀ i, 0 ≤ r i := fun i => (hr i).le
  have hP := W71.Fn.fn_padic io hL.1
  obtain ⟨H, hH⟩ : ∃ H : Subring (PS 1 CC), ∀ f, f ∈ H ↔ f ∈ HolomorphicFunctions (m := 1) β r :=
    ⟨holomorphicSubringOfExpAdd (m := 1) β r hr' expSeries_mul_expSeries hadd, fun _ => Iff.rfl⟩
  have hO : ∀ x, x ∈ localisationAtXZero H ↔ x ∈ MeromorphicLocalRing β r := fun x => by
    simp only [mem_localisationAtXZero, hH]; rfl
  have hres : ∀ f ∈ H, res f ∈ H ∧ hasLocalQuotientByX H (f - res f) := fun f hf => holomorphicLocalRing_res_hol hH hP hr hβ0 hf
  have hS : ∀ f ∈ H, res f = 0 → hasLocalQuotientByX H f := fun f hf h0 => by
    have := (hres f hf).2; rwa [h0, sub_zero] at this
  have hE : ∀ x ∈ localisationAtXZero H, EulerDerivationFractionField (m := 1) ![1, -(b : ℤ)] x ∈ localisationAtXZero H := fun x hx =>
    euler_mem_localRing _ (fun f hf => euler_mem_holomorphic hH hr' hβ0 _ hf) hx
  have hinj : Function.Injective (algebraMap Q.k (LeafSeriesFractionField 1 CC)) := (algebraMap Q.k (LeafSeriesFractionField 1 CC)).injective
  refine ⟨⟨H, Set.ext hH⟩, fun f hf => (hH _).1 (hres f ((hH _).2 hf)).1,
    fun c => ⟨_, HLe_C (m := 1) hβ0 c⟩, fun i => ⟨_, HLe_X (m := 1) hβ0 hr' i⟩, ⟨resRingHom, fun _ => rfl⟩,
    res_eq_zero_iff_X_dvd, ⟨localisationAtXZero H, Set.ext hO⟩, ⟨_, coe_localisationAtXZero_top⟩, fun x ⟨f, _, g, _, hx⟩ => ⟨f, g, hx⟩,
    fun a => ?_, fun x hx => ?_, fun x hx y hy e => ?_, fun a y hy e => ?_, fun x hx => ⟨?_, fun a y hy e => ?_⟩,
    formalLocalRing_krull_intersection, exists_eq_sK_zpow_mul_unit, exists_eq_ik_of_sK_pow_mul_eq, fun R f L j hβ => ?_⟩
  · obtain ⟨f, hf, g, hg, -, h2, h0, e⟩ := (Q.mem _).1 ⟨a, rfl⟩
    exact ⟨f, hf, g, hg, by rwa [h2], e⟩
  · obtain ⟨f, hf, g, hg, h0, e⟩ := (hO x).2 hx
    have h0' : (ik (res g) : LeafSeriesFractionField 1 CC) ≠ 0 := toFraction_ne_zero h0
    obtain ⟨a, ha⟩ := (Q.mem (ik (res f) / ik (res g))).2 ⟨res f, (hH _).1 (hres f hf).1, res g,
      (hH _).1 (hres g hg).1, res_res_eq_res f, res_res_eq_res g, h0, div_mul_cancel₀ _ h0'⟩
    have hF : f * res g - res f * g ∈ H := H.sub_mem (H.mul_mem hf (hres g hg).1) (H.mul_mem (hres f hf).1 hg)
    have hF0 : res (f * res g - res f * g) = 0 := by
      rw [← restrictionHom_apply, map_sub, restrictionHom_apply, restrictionHom_apply, res_powerSeries_mul, res_powerSeries_mul, res_res_eq_res, res_res_eq_res, sub_self]
    obtain ⟨y, hy, e'⟩ := exists_eq_sK_mul_of_hasLocalQuotientByX (x := x - ik (res f) / ik (res g)) (hS _ hF hF0) (H.mul_mem hg (hres g hg).1)
      (res_mul_ne h0 (by rwa [res_res_eq_res])) (by
        rw [map_sub, map_mul, map_mul, map_mul, ← e]; field_simp)
    exact ⟨a, y, (hO y).1 hy, by rw [ha, ← e']; ring⟩
  · obtain ⟨f, hf, g, hg, h0, e1⟩ := (hO x).2 hx
    obtain ⟨y', hy', e'⟩ := exists_eq_sK_mul_of_hasLocalQuotientByX (hS f hf (res_num e1 hy e)) hg h0 e1
    rw [mul_left_cancel₀ fractionCoord_ne_zero (e.symm.trans e')]
    exact (hO _).1 hy'
  · obtain ⟨f, -, g, -, h1, -, h0, e1⟩ := (Q.mem _).1 ⟨a, rfl⟩
    have h3 := res_num e1 hy e
    rw [← h1, h3, map_zero] at e1
    exact hinj (by rw [map_zero]; exact (mul_eq_zero.1 e1).resolve_right (toFraction_ne_zero h0))
  · exact (hO _).1 (hE x ((hO x).2 hx))
  · refine ⟨y + EulerDerivationFractionField (m := 1) ![1, -(b : ℤ)] y, (hO _).1 ((localisationAtXZero H).add_mem ((hO y).2 hy) (hE y ((hO y).2 hy))), ?_⟩
    rw [e, fractionEuler_add, fractionEuler_mul, fractionEuler_sK (m := 1) _ rfl, Q.E_eq]; ring
  · subst hβ
    have hu : ∀ i, j.u i ≠ 0 := fun i h0 => by have := j.u_norm i; rw [h0, norm_zero] at this; exact zero_ne_one this
    have hA : Adm (L.β 1) j.γ (j.u 1) := ⟨j.γ_norm, j.u_norm 1, j.q, j.hq 1⟩
    have hn : ∀ x, ‖j.γ.symm x‖ = ‖x‖ := fun x => by rw [← j.γ_norm, RingEquiv.apply_symm_apply]
    refine ⟨hA, fun x => ?_, ?_, fun a => ?_⟩
    · rw [← hO, ← hO]
      refine ⟨fun hx => ?_, holomorphicLocalRing_map_O (j.γ : CC →+* CC) (hu 1)
        (fun f hf => tw_hol hH _ j.γ_norm _ j.u_norm j.q j.hq hf) j.γK j.γK_eq⟩
      have := holomorphicLocalRing_map_O (j.γ.symm : CC →+* CC) (u := fun i => j.γ.symm (j.u i)⁻¹)
        (by simpa using hu 1) (fun f hf => tw_hol hH _ hn _
          (fun i => by rw [hn, norm_inv, j.u_norm, inv_one]) j.q.symm (fun i a => by
            have h1 := j.hq i (j.q.symm a)
            rw [Equiv.apply_symm_apply] at h1
            rw [h1, RingHom.coe_coe, ← map_mul, inv_mul_cancel_left₀ (hu i), RingEquiv.symm_apply_apply]) hf)
        j.γK.symm (fun g => by rw [RingEquiv.symm_apply_eq, j.γK_eq, tw_tw_eq j.γ hu]) hx
      rwa [RingEquiv.symm_apply_apply] at this
    · rw [fractionCoord_eq_algebraMap_X, j.γK_eq, seriesTwist_X, map_mul]
    · obtain ⟨f, hf, g, hg, h1, h2, h0, e⟩ := (Q.mem _).1 ⟨a, rfl⟩
      have key : ∀ f ∈ HolomorphicFunctions (m := 1) L.β r, res f = f → ∃ c : Q.k, algebraMap Q.k (LeafSeriesFractionField 1 CC) c = ik f ∧
          algebraMap Q.k (LeafSeriesFractionField 1 CC) (Q.τ j.γ (j.u 1) c) = j.γK (ik f) := fun f hf h1 => by
        obtain ⟨c, hc⟩ := (Q.mem (ik f)).2 ⟨f, hf, 1, (hH _).1 H.one_mem, h1, res_powerSeries_one, one_ne_zero,
          by rw [map_one, mul_one]⟩
        exact ⟨c, hc, by rw [Q.τ_eq _ _ hA c f hc, j.γK_eq, tw_eq_of_res_eq_self _ j.u h1]⟩
      obtain ⟨cf, hcf, tf⟩ := key f hf h1
      obtain ⟨cg, hcg, tg⟩ := key g hg h2
      have e1 : a * cg = cf := hinj (by rw [map_mul, hcg, hcf, e])
      have hne : j.γK (ik g) ≠ 0 := (map_ne_zero j.γK).2 (toFraction_ne_zero h0)
      refine mul_right_cancel₀ hne ?_
      rw [← map_mul, e, ← tf, ← tg, ← map_mul, ← map_mul, e1]

end
end AbsoluteGrothendieck.HolonomyTower.MeromorphicLocalRing
