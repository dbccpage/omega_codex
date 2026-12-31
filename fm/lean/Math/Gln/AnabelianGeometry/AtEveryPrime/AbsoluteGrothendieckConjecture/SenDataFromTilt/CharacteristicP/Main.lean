import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem exists_tilt_invertible_nullCol_base_change_atEveryPrime (TD : CyclotomicTiltData p Cb)
    (hpick : existsGammaOfLevel p) (hshrink : existsOpenNormalCocycleClose p) (hdi : tiltAlmostEtaleDescent p TD)
    (hbs : tiltAlmostOrthonormalBasis p TD) (hln : tiltDecompletionProductBasisAtEveryPrime p TD)
    (I : Type) [Nonempty I] (H : Subgroup (baseGaloisGroup p)) (Ub : baseGaloisGroup p → I → I → Cb)
    (hH : IsOpen (H : Set (baseGaloisGroup p))) (hcoc : isIntegralContinuousCocycle p H Ub) :
    ∃ (H' : Subgroup (baseGaloisGroup p)) (γ : baseGaloisGroup p) (m c' : ℕ) (B B' : I → I → Cb),
      IsOpen (H' : Set (baseGaloisGroup p)) ∧ H' ≤ H ∧ γ ∈ H' ∧ 3 ≤ m ∧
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
  obtain ⟨m, u, γ, hγN, hm2, hpu, hχ⟩ := hpick (H1 ⊓ S) hNo 3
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
