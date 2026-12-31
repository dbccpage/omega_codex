import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ComponentComparison.NormTransfer

namespace AbsoluteGrothendieck.DiscClassDeformation.ComponentComparison
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

theorem componentComparison_holds (p : ℕ) [Fact p.Prime] : ComponentComparisonOfParts p := by
  intro hU hN hB CC _ _ _ _ _ h R f β r K δ hR hδ
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  have hr0 := (hR.gen 0).1
  obtain ⟨Bd, hBd⟩ := hR.bdd
  obtain ⟨Λ, l1, lr, lK, lB, lo⟩ : ∃ Λ : ℝ, 1 ≤ Λ ∧ (r 0)⁻¹ ≤ Λ ∧ K ≤ Λ ∧ (|Bd| + 1) * r 0 ≤ Λ ∧ expConvergenceRadius p ≤ Λ :=
    ⟨max (max 1 (r 0)⁻¹) (max K (max ((|Bd| + 1) * r 0) (expConvergenceRadius p))), by simp, by simp, by simp, by simp, by simp⟩
  have hΛ : 0 < Λ := zero_lt_one.trans_le l1
  obtain ⟨θ, t0, t1, t2⟩ : ∃ θ : ℝ, 0 < θ ∧ θ * Λ ^ 6 ≤ 1 / 2 ∧ θ * Λ ^ 21 ≤ δ :=
    ⟨min (1 / 2 / Λ ^ 6) (δ / Λ ^ 21), by positivity, (le_div_iff₀ (by positivity)).1 (min_le_left _ _),
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  have t3 : θ < 1 := by nlinarith [one_le_pow₀ l1 (n := 6)]
  refine ⟨θ, min 1 (θ * expConvergenceRadius p / r 0), t0, by positivity, ?_⟩
  rintro L0 L1 hh0 hh1 U0 U1 rfl d0 d1 hb cT cd cρ
  have one : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim _ _
  have hn : ∀ i a, r i * ‖L1.β i a - L0.β i a‖ ≤ θ * expConvergenceRadius p := fun i a => by
    rw [one i, mul_comm, ← le_div_iff₀ hr0]
    exact (hb 0 a).trans (min_le_right _ _)
  have hn1 : ∀ i a, r i * ‖L1.β i a - L0.β i a‖ < expConvergenceRadius p := fun i a => (hn i a).trans_lt (by nlinarith)
  obtain ⟨Ξ, s0⟩ := (hU CC 0 h L0.β r hR).2.2.1
  have hr : ∀ i, 0 ≤ r i := fun i => (hR.gen i).1.le
  have s1 : Sys L1.β r Ξ := fun i a => by
    obtain ⟨ξ, ⟨a1, a2⟩, a3⟩ := s0 i a
    exact ⟨ξ, ⟨a1, mul_norm_sub_lt_expConvergenceRadius_of_near_form (hr i) (hn1 i) a2⟩, fun ξ' ⟨b1, b2⟩ => a3 ξ' ⟨b1, mul_norm_sub_lt_expConvergenceRadius_of_near_form (hr i)
      (fun a => by rw [norm_sub_rev]; exact hn1 i a) b2⟩⟩
  have T : nearFormsWithConstants L0.β L1.β r Ξ θ Λ := ⟨⟨hU, hN, hR, d1.rg, s0, s1⟩, t0.le, t3, hn,
    fun i a => (hn i a).trans (mul_le_mul_of_nonneg_left lo t0.le), l1, lr, fun i a => by
      rw [one i]
      exact (mul_le_mul_of_nonneg_right (by linarith [hBd 0 a, le_abs_self Bd]) hr0.le).trans lB, fun i a => by
      rw [one i]
      refine (mul_le_mul_of_nonneg_right ?_ hr0.le).trans lB
      have := norm_add_le (L1.β 0 a - L0.β 0 a) (L0.β 0 a)
      rw [sub_add_cancel] at this
      linarith [hBd 0 a, le_abs_self Bd, (hb 0 a).trans (min_le_left _ _)]⟩
  have hε : θ ≤ θ * Λ := le_mul_of_one_le_right t0.le l1
  have hw : L1.w = L0.w := funext fun i => by rw [one i, d0.w0, d1.w0]
  obtain ⟨-, -, a0, -, a01, -, -, aT1, -, -, -, ⟨C0, c0, -, aC⟩, an, -⟩ := hB CC 0 h R f L0 r hh0 U0 d0
  obtain ⟨-, -, b0, -, b01, -, -, bT1, bT0, -, -, ⟨C1, c1, -, bC⟩, bn, -⟩ := hB CC 0 h R f L1 r hh1 U1 d1
  let ι : (Fin R → LeafSeriesFractionField 0 CC) → Fin R → LeafSeriesFractionField 0 CC := fun x i => componentTransferMap L0.β L1.β r Ξ (x i)
  have fix1 : ∀ ψ ∈ L1.W1, nr L1 hh1 (pj L1 U1 (nr L1 hh1 ψ)) = nr L1 hh1 ψ := fun ψ hψ => by
    rw [(bn _).2.2.1 (by simpa using L1.W1.sub_mem hψ (b01 (bn ψ).1))]
    exact (normalRepresentative_eq_of_sub_mem_W0 L1 hh1 b0 (bn ψ).1).symm
  have cx : ∀ ψ ∈ L1.W1, ∀ K', 0 ≤ K' → (∀ i, NLe L1.β r (nr L1 hh1 ψ i) K') → ∀ i, isBoundedWithImageNear L0.β L1.β r Ξ θ
      (nr L1 hh1 ψ i) (nr L0 hh0 (pj L0 U0 (ι (nr L1 hh1 ψ))) i) (Λ ^ 6 * K') := fun ψ hψ K' h1 h2 i => by
    have := isBoundedWithImageNear_normalRepresentative T lK hε (nearForms_pj T lK hε (fun i => nearForms_self T h1 (h2 i)) cρ) cd i
    rw [fix1 ψ hψ] at this
    convert this using 1
    ring
  have os : ∀ ψ, IsCocycleWithLocalizedMinors L1 r ψ → ∃ K', 0 ≤ K' ∧ ∀ i, NLe L1.β r (nr L1 hh1 ψ i) K' := fun ψ ⟨_, K', h2⟩ =>
    ⟨C1 * max K' 0, by positivity, ((bC _ _).1 (classNormLe_mono L1 (hr 0) h2 (le_max_left _ _))).2⟩
  have w1 : ∀ x, nr L0 hh0 (pj L0 U0 x) ∈ L0.W1 := fun x => by
    simpa using L0.W1.sub_mem (an x).2.1 (a01 (an (pj L0 U0 x)).1)
  refine ⟨fun ψ => nr L0 hh0 (pj L0 U0 (ι (nr L1 hh1 ψ))), C0 * (C0 * (C0 * (C0 * C1))), fun ψ hψ => ?_⟩
  have bd : ∀ K', 0 ≤ K' → L1.Bd r ψ K' →
      L0.Bd r (nr L0 hh0 (pj L0 U0 (ι (nr L1 hh1 ψ)))) (C0 * (C0 * (C0 * (C0 * C1))) * K') := fun K' h1 h2 => by
    have h3 := ((bC _ _).1 h2).2
    have h4 : ∀ i, NLe L0.β r (ι (nr L1 hh1 ψ) i) (C1 * K') := fun i =>
      localizedNormLe_of_hasSameComponents T.tocommonRepresentativeSystem (i_spec T.tocommonRepresentativeSystem ⟨_, h3 i⟩) (by positivity) (h3 i)
    convert ((aC _ _).2 ((aC _ _).1 ((aC _ _).2 ((aC _ _).2 h4).2).1).2).1 using 1
    ring
  obtain ⟨K1, k1, k2⟩ := os ψ hψ
  have back : ∀ K3, 0 ≤ K3 → (∀ i, NLe L0.β r (nr L0 hh0 (pj L0 U0 (ι (nr L1 hh1 ψ))) i) K3) →
      ∀ i, NLe L1.β r (nr L1 hh1 ψ i) K3 := fun K3 h3 h4 => localizedNormLe_of_isBoundedWithImageNear T t1 k1 h3 k2 h4 (cx ψ hψ.1)
  have idem : nr L0 hh0 (nr L0 hh0 (pj L0 U0 (ι (nr L1 hh1 ψ)))) = nr L0 hh0 (pj L0 U0 (ι (nr L1 hh1 ψ))) :=
    (normalRepresentative_eq_of_sub_mem_W0 L0 hh0 a0 (an _).1).symm
  refine ⟨⟨w1 _, hψ.2.elim fun K' h2 => ⟨_, bd _ (le_max_right K' 0) (classNormLe_mono L1 (hr 0) h2 (le_max_left _ _))⟩⟩,
    fun ψ' hψ' => ?_, fun g hg => ?_, ⟨fun h1 => ?_, fun h1 => ?_⟩, fun K' h1 => ⟨bd K' h1, fun h2 => ?_⟩⟩
  · obtain ⟨K2, -, k3⟩ := os ψ' hψ'
    beta_reduce
    rw [← normalRepresentative_add, ← pj_add₂, normalRepresentative_add L1]
    exact congrArg (fun z => nr L0 hh0 (pj L0 U0 z)) (funext fun i => componentTransferMap_eq_of_hasSameComponents T.tocommonRepresentativeSystem
      (sameComponents_add hr (i_spec T.tocommonRepresentativeSystem ⟨_, k2 i⟩) (i_spec T.tocommonRepresentativeSystem ⟨_, k3 i⟩)))
  · beta_reduce
    rw [← normalRepresentative_smul, ← pj_smul₂, normalRepresentative_smul L1]
    exact congrArg (fun z => nr L0 hh0 (pj L0 U0 z)) (funext fun i => componentTransferMap_eq_of_hasSameComponents T.tocommonRepresentativeSystem
      (sameComponents_mul_restricted hr (i_spec T.tocommonRepresentativeSystem ⟨_, k2 i⟩) hg))
  · have h2 : nr L1 hh1 ψ = 0 := funext fun i => eq_zero_of_NLe (fun i => (hR.gen i).1) le_rfl (back 0 le_rfl
      (fun i => by
        rw [← idem]
        simpa [nr, (a0 _).1 h1] using NLe_zero) i)
    simpa [h2] using (bn ψ).1
  · have h2 : nr L1 hh1 ψ = 0 := by
      funext j
      simp [nr, (b0 _).1 h1]
    have h3 : ι (nr L1 hh1 ψ) = 0 := funext fun i => eq_zero_of_NLe (fun i => (hR.gen i).1) le_rfl
      (localizedNormLe_of_hasSameComponents T.tocommonRepresentativeSystem (i_spec T.tocommonRepresentativeSystem ⟨_, k2 i⟩) le_rfl (by rw [h2]; exact NLe_zero))
    show nr L0 hh0 (pj L0 U0 (ι (nr L1 hh1 ψ))) ∈ L0.W0
    rw [h3, ← zero_smul (LeafSeriesFractionField 0 CC) (0 : Fin R → LeafSeriesFractionField 0 CC), pj_smul₂, normalRepresentative_smul, zero_smul]
    exact L0.W0.zero_mem
  · have nh := fun i => (isComponentImageWithin_mul_of_near T.tocommonRepresentativeSystem T.h0 T.h1 T.hn lK hε hΛ.le (cd i).2).1
    have nd := fun i => (isComponentImageWithin_mul_of_near T.tocommonRepresentativeSystem T.h0 T.h1 T.hn lK hε hΛ.le (cd i).1).1
    have h3 := back (Λ ^ 2 * K') (by positivity) fun i => by
      rw [← idem]
      refine NLe_mono (hr 0) (NLe_sK_inv_mul hr0 (NLe_sum hr _ _ fun l _ =>
        NLe_mul hr hR.add (nh l) (h2 i l))) ?_
      rw [div_eq_inv_mul, pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_right lr (by positivity)
    have h4 := isBoundedWithImageNear_normalRepresentative T lK hε (nearForms_nabla T lK hε (cx ψ hψ.1 _ (by positivity) h3) d0.w0 hw cT) cd
    have e : nr L1 hh1 (L1.na (nr L1 hh1 ψ)) = nr L1 hh1 (L1.na ψ) := (normalRepresentative_eq_of_sub_mem_W0 L1 hh1 b0 (by
      rw [← nabla_row_sub]; exact nabla_mem_of_theta_stable L1 _ bT0 (bn ψ).1)).symm
    rw [e] at h4
    have h5 := cx _ (nabla_mem_of_theta_stable L1 _ bT1 hψ.1) _ (by positivity) fun i => (h4 i).2.1
    have h6 : ∀ i, NLe L0.β r ((nr L0 hh0 (pj L0 U0 (ι (nr L1 hh1 (L1.na ψ)))) -
        nr L0 hh0 (L0.na (nr L0 hh0 (pj L0 U0 (ι (nr L1 hh1 ψ)))))) i) (θ * (Λ ^ 19 * K')) := fun i => by
      have := NLe_sub hr (nearForms_norm_sub_le T (nearForms_pow_mul_bound T (h4 i) 6)) (nearForms_norm_sub_le T (h5 i))
      rw [max_self, sub_sub_sub_cancel_left] at this
      exact NLe_mono (hr 0) this (le_of_eq (by ring))
    have h7 : L0.Bd r (nr L0 hh0 (pj L0 U0 (ι (nr L1 hh1 (L1.na ψ)))) -
        nr L0 hh0 (L0.na (nr L0 hh0 (pj L0 U0 (ι (nr L1 hh1 ψ)))))) (θ * (Λ ^ 19 * K') * Λ) := fun i j => by
      simpa only [max_self, LeafModule₂.dK] using NLe_sub hr (NLe_mul hr hR.add (h6 i) (nd j)) (NLe_mul hr hR.add (h6 j) (nd i))
    have h8 := Bd_add_W0 L0 hr h7 (L0.W0.neg_mem (an (L0.na (nr L0 hh0 (pj L0 U0 (ι (nr L1 hh1 ψ)))))).1)
    rw [neg_sub, sub_add_sub_cancel] at h8
    refine classNormLe_mono L0 (hr 0) h8 ?_
    have h9 : θ * Λ ^ 20 ≤ δ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (by norm_num)) t0.le).trans t2
    calc θ * (Λ ^ 19 * K') * Λ = θ * Λ ^ 20 * K' := by ring
      _ ≤ δ * K' := mul_le_mul_of_nonneg_right h9 h1

end
end AbsoluteGrothendieck.DiscClassDeformation.ComponentComparison
