import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem padicInt_norm_one_add_prime_pow_mul_sub_one (m u : ℕ) (hpu : ¬ p ∣ u) :
    ‖((1 + p ^ m * u : ℕ) : ℤ_[p]) - 1‖ = (p : ℝ) ^ (-(m : ℤ)) := by
  have hu : ‖(u : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.2 ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hpu)
  have e : ((1 + p ^ m * u : ℕ) : ℤ_[p]) - 1 = (p : ℤ_[p]) ^ m * u := by push_cast; ring
  rw [e, norm_mul, hu, mul_one, PadicInt.norm_p_pow]

theorem isIntegralContinuousCocycle_mono {K : Type} [NormedField K] [MulSemiringAction (baseGaloisGroup p) K] {I : Type}
    {H H1 : Subgroup (baseGaloisGroup p)} {U : baseGaloisGroup p → I → I → K} (h : H1 ≤ H)
    (hc : isIntegralContinuousCocycle p H U) : isIntegralContinuousCocycle p H1 U :=
  ⟨fun σ hσ => hc.1 σ (h hσ), fun σ hσ τ hτ => hc.2.1 σ (h hσ) τ (h hτ),
    hc.2.2.mono_left (nhdsWithin_mono _ h)⟩

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

def approxStabilizer (TD : CyclotomicTiltData p Cb) {n : ℕ} (e : Fin n → Cb) (r : ℝ) (hr : 0 ≤ r) :
    Subgroup (baseGaloisGroup p) where
  carrier := {σ | ∀ i, ‖σ • e i - e i‖ ≤ r}
  mul_mem' := by
    intro a b ha hb i
    have e1 : (a * b) • e i - e i = a • (b • e i - e i) + (a • e i - e i) := by
      rw [mul_smul, smul_sub]; ring
    rw [e1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (ha i))
    rw [TD.isom]; exact hb i
  one_mem' := by intro i; simp [hr]
  inv_mem' := by
    intro a ha i
    have e1 : a⁻¹ • e i - e i = -(a⁻¹ • (a • e i - e i)) := by
      rw [smul_sub, inv_smul_smul]; ring
    rw [e1, norm_neg, TD.isom]; exact ha i

theorem approxStabilizer_open (TD : CyclotomicTiltData p Cb) {n : ℕ} (e : Fin n → Cb) (r : ℝ)
    (hr : 0 < r) : IsOpen ((approxStabilizer TD e r hr.le : Subgroup (baseGaloisGroup p)) : Set (baseGaloisGroup p)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h : ∀ i, ∀ᶠ σ in 𝓝 (1 : baseGaloisGroup p), ‖σ • e i - e i‖ < r := by
    intro i
    have hc : Continuous fun σ : baseGaloisGroup p => ‖σ • e i - e i‖ :=
      ((TD.orbit_cont (e i)).sub continuous_const).norm
    have h1 : ‖(1 : baseGaloisGroup p) • e i - e i‖ < r := by simp [hr]
    exact (hc.tendsto 1).eventually (gt_mem_nhds h1)
  filter_upwards [Filter.eventually_all.2 h] with σ hσ i using (hσ i).le

theorem exists_tilt_invertible_nullCol_base_change (TD : CyclotomicTiltData p Cb)
    (hpick : existsGammaOfLevel p) (hshrink : existsOpenNormalCocycleClose p) (hdi : tiltAlmostEtaleDescent p TD)
    (hbs : tiltAlmostOrthonormalBasis p TD) (hln : tiltDecompletionProductBasis p TD)
    (I : Type) [Nonempty I] (H : Subgroup (baseGaloisGroup p)) (Ub : baseGaloisGroup p → I → I → Cb)
    (hH : IsOpen (H : Set (baseGaloisGroup p))) (hcoc : isIntegralContinuousCocycle p H Ub) :
    ∃ (H' : Subgroup (baseGaloisGroup p)) (γ : baseGaloisGroup p) (m c' : ℕ) (B B' : I → I → Cb),
      IsOpen (H' : Set (baseGaloisGroup p)) ∧ H' ≤ H ∧ γ ∈ H' ∧ 1 ≤ m ∧
      ‖((inertiaCyclotomicChar p γ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ = (p : ℝ) ^ (-(m : ℤ)) ∧
      (∀ σ ∈ H', ‖((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ))) ∧
      isNullColMatrix B ∧ isNullColMatrix B' ∧ tsumMatrixMul B B' = infiniteIdentityMatrix ∧ tsumMatrixMul B' B = infiniteIdentityMatrix ∧
      matrixSupNorm (B - infiniteIdentityMatrix) < 1 ∧ matrixSupNorm (B' - infiniteIdentityMatrix) < 1 ∧
      (∀ σ ∈ H', inertiaCyclotomicChar p σ = 1 → tsumMatrixMul (Ub σ) (fun i j => σ • B i j) = B) ∧
      (∀ k : ℕ, matrixSupNorm (tsumMatrixMul B' (tsumMatrixMul (Ub (γ ^ (p ^ (k + c'))))
        (fun i j => γ ^ (p ^ (k + c')) • B i j)) - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-((p : ℝ) ^ k))) ∧
      (∀ g ∈ cyclotomicCharKer p, ∀ h ∈ H' ⊓ cyclotomicCharKer p, g * h * g⁻¹ ∈ H') ∧
      ∃ (d : ℕ) (Q : Finset (baseGaloisGroup p)) (e' : Fin d → Cb) (ep : ℝ),
        (∀ q ∈ Q, q ∈ cyclotomicCharKer p) ∧ (∀ g ∈ cyclotomicCharKer p, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H') ∧
        Q.card = d ∧ (∀ i, ‖e' i‖ ≤ 1 ∧ isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (e' i)) ∧
        0 ≤ ep ∧ ep < 1 / 8 ∧
        (p : ℝ) ^ (-ep) ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (e' i * e' j)).det‖ ∧
        ∀ (k : ℕ) (i : Fin d), ‖γ ^ (p ^ (k + c')) • e' i - e' i‖ ≤ (p : ℝ) ^ (-((p : ℝ) ^ k)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨H1, hH1o, hH1H, hH1n, hH1U⟩ := hshrink I H Ub hH hcoc ((p : ℝ) ^ (-(4 : ℤ)))
    (by positivity)
  have hcoc1 : isIntegralContinuousCocycle p H1 Ub := isIntegralContinuousCocycle_mono hH1H hcoc
  have h43 : (p : ℝ) * (p : ℝ) ^ (-(4 : ℤ)) = (p : ℝ) ^ (-(3 : ℤ)) := by
    rw [← zpow_one_add₀ hp0.ne']; norm_num
  have h3lt : (p : ℝ) ^ (-(3 : ℤ)) < 1 := zpow_lt_one_of_neg₀ hp1 (by norm_num)
  obtain ⟨B, B', hB, hB', hBB', hB'B, hB1, hBfix⟩ := hdi I H1 Ub ((p : ℝ) ^ (-(4 : ℤ))) hH1o hcoc1
    (by positivity) (by rw [h43]; exact h3lt) hH1U
  rw [h43] at hB1
  have hnorm1 : ∀ g ∈ cyclotomicCharKer p, ∀ h ∈ H1 ⊓ cyclotomicCharKer p, g * h * g⁻¹ ∈ H1 :=
    fun g _ h hh => hH1n.conj_mem h hh.1 g
  obtain ⟨d, Q, e, hQ, hQu, hQc, he0, he, hdet, hspan⟩ := hbs H1 hH1o hnorm1 (1 / 16)
    (by norm_num)
  set S := approxStabilizer TD e ((p : ℝ) ^ (-(3 : ℤ))) (by positivity) with hS
  have hSo : IsOpen (S : Set (baseGaloisGroup p)) := approxStabilizer_open TD e _ (by positivity)
  have hNo : IsOpen ((H1 ⊓ S : Subgroup (baseGaloisGroup p)) : Set (baseGaloisGroup p)) := by
    rw [Subgroup.coe_inf]; exact hH1o.inter hSo
  obtain ⟨m, u, γ, hγN, hm2, hpu, hχ⟩ := hpick (H1 ⊓ S) hNo 2
  obtain ⟨B2, B2', e', hB2, hB2', hBB2, hB2B, hB21, hB2'1, hyp92, hyp90, he', hdet', he'dec⟩ :=
    hln I H1 Ub B B' d e (1 / 16) m u γ hH1o hcoc1 hH1U hB hB' hBB' hB'B hB1 hBfix he0 he
      (by norm_num) (by norm_num) hspan hγN.1 hm2 hpu hχ (fun i => hγN.2 i)
  set H' := cyclotomicLevelSubgroup p H1 m with hH'
  have hmemH' : ∀ σ, σ ∈ H' ↔ σ ∈ H1 ∧ ‖cyclotomicCharPadicInt₂ p σ - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) :=
    fun σ => Iff.rfl
  have hkerH' : ∀ σ, σ ∈ H1 → σ ∈ cyclotomicCharKer p → σ ∈ H' := by
    intro σ h1 h2
    refine (hmemH' σ).2 ⟨h1, ?_⟩
    have : inertiaCyclotomicChar p σ = 1 := (MonoidHom.mem_ker).1 h2
    simp only [cyclotomicCharPadicInt₂, this, Units.val_one, sub_self, norm_zero]
    positivity
  have hγchi : ‖cyclotomicCharPadicInt₂ p γ - 1‖ = (p : ℝ) ^ (-(m : ℤ)) := by
    rw [hχ]; exact padicInt_norm_one_add_prime_pow_mul_sub_one m u hpu
  refine ⟨H', γ, m, 0, B2, B2', ?_, ?_, (hmemH' γ).2 ⟨hγN.1, hγchi.le⟩, by omega, hγchi,
    fun σ hσ => ((hmemH' σ).1 hσ).2, hB2, hB2', hBB2, hB2B, hB21, hB2'1, ?_, ?_, ?_,
    d + 1, Q, e', 1 / 16, hQ, ?_, hQc, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · have hset : (H' : Set (baseGaloisGroup p)) = (H1 : Set (baseGaloisGroup p)) ∩
        (fun σ => cyclotomicCharPadicInt₂ p σ) ⁻¹' Metric.closedBall 1 ((p : ℝ) ^ (-(m : ℤ))) := by
      ext σ
      rw [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
      exact hmemH' σ
    rw [hset]
    exact hH1o.inter ((IsUltrametricDist.isOpen_closedBall _
      (by positivity : (p : ℝ) ^ (-(m : ℤ)) ≠ 0)).preimage inertiaCyclotomicChar_cont)
  · intro σ hσ; exact hH1H ((hmemH' σ).1 hσ).1
  · intro σ hσ h1
    exact hyp92 σ ⟨((hmemH' σ).1 hσ).1, (MonoidHom.mem_ker).2 h1⟩
  · intro k; simpa using hyp90 k
  · intro g hg h hh
    refine hkerH' _ (hH1n.conj_mem h ((hmemH' h).1 hh.1).1 g) ?_
    exact (cyclotomicCharKer p).mul_mem ((cyclotomicCharKer p).mul_mem hg hh.2) ((cyclotomicCharKer p).inv_mem hg)
  · intro g hg
    obtain ⟨q, ⟨hqQ, hq1⟩, hu⟩ := hQu g hg
    have hk : ∀ q ∈ Q, q⁻¹ * g ∈ cyclotomicCharKer p := fun q hq =>
      (cyclotomicCharKer p).mul_mem ((cyclotomicCharKer p).inv_mem (hQ q hq)) hg
    exact ⟨q, ⟨hqQ, hkerH' _ hq1 (hk q hqQ)⟩,
      fun q' hq' => hu q' ⟨hq'.1, ((hmemH' _).1 hq'.2).1⟩⟩
  · intro i
    refine ⟨(he' i).1, fun σ hσ => (he' i).2 σ ⟨((hmemH' σ).1 hσ.1).1, hσ.2⟩⟩
  · rw [hdet' Q hQ]; exact hdet
  · intro k i; simpa using he'dec k i

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
