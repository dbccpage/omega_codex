import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Duality.CuspChains

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.EigensectionDuality₂ AbsoluteGrothendieck.W71.Ch PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h g n R : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {δ : Fin R → Fin h → ℤ_[p]}

theorem eigensection_pairing_abstract (hF : ProPSurfaceGroupDuality.FormStatement) (hB : ProPSurfaceGroupDuality.BaseStatement) (hC : ProPSurfaceGroupDuality.CompactSupportCohomologyCone) (hc : holomorphicClosureProperties β)
    (hL3 : ∀ (y : CC) (f : PowerSeries CC), f ≠ 0 → Hol β f → Hol β (es y * f) → Eqv β 0 y)
    (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries CC)ˣ) (A : ProPSurfaceGroupDuality.Gen g n → Fin R → PowerSeries CC)
    (G : Fin R → ProPSurfaceGroupDuality.Gen g n → PowerSeries CC) (hrel : ProPSurfaceGroupDuality.surfaceRelator₄ u = 1)
    (hι : ∀ t, rescale (-1 : CC) (u t : PowerSeries CC) = ((u t)⁻¹ : (PowerSeries CC)ˣ))
    (hK : ∀ k, chainImage A k = 0 → ∃ f : PowerSeries CC, k = f • ProPSurfaceGroupDuality.rho u) (hR : chainImage A (ProPSurfaceGroupDuality.rho u) = 0)
    (hG : ∀ i r, ∑ t, G i t * A t r = if i = r then 1 else 0)
    (hd : ∀ t, (u t : PowerSeries CC) - 1 = ∑ r, A t r * (es (β (δ r)) - 1))
    (hGh : ∀ i t, Hol β (G i t)) (hBh : ∀ a b, Hol β (ProPSurfaceGroupDuality.ChainToCochainMatrix u a b))
    (hode : ∀ (w w' : Fin R → PowerSeries CC) (x x' : CC), ThetaConnection T w = (1 + C x * X : PowerSeries CC) • w →
      ThetaConnection T w' = (1 + C x' * X : PowerSeries CC) • w' → dd β δ w = 0 → dd β δ w' = 0 →
      X * derivative (R := CC) (sectionInducedForm u G w w') = (1 + C (x - x') * X) * sectionInducedForm u G w w')
    {xs : Fin R → CC} {ws : Fin R → Fin R → PowerSeries CC} {i0 : Fin R} (hs : Split p β T xs ws)
    (h0 : dd β δ (ws i0) = X) (h1 : ∀ i, i ≠ i0 → dd β δ (ws i) = 0) :
    (∀ x x', ∀ w ∈ KK β T δ x, ∀ w' ∈ KK β T δ x', (∀ k k', chainImage A k = w → chainImage A k' = w' →
        ProPSurfaceGroupDuality.bf u k ((rescale (-1 : CC)) ∘ k') = C (coeff 1 (sectionInducedForm u G w w')) * X * es (x - x')) ∧
        (¬ Eqv β x x' → coeff 1 (sectionInducedForm u G w w') = 0)) ∧
      ∀ x, (∀ w ∈ KK β T δ x, (∀ w' ∈ KK β T δ x, coeff 1 (sectionInducedForm u G w w') = 0) →
          ∃ c : PowerSeries CC, c ≠ 0 ∧ ∃ k, isCuspChain k ∧ chainImage A k = c • w) ∧
        ∀ w ∈ KK β T δ x, ∀ w' ∈ KK β T δ x, coeff 1 (sectionInducedForm u G w w') = coeff 1 (sectionInducedForm u G w' w) := by
  classical
  have hrι : ProPSurfaceGroupDuality.rho u⁻¹ = (rescale (-1 : CC)) ∘ ProPSurfaceGroupDuality.rho u :=
    (hB.1 _ _ (rescale (-1 : CC)) g n u u⁻¹ hrel hι).1
  have e1 : ∀ x x', ∀ w ∈ KK β T δ x, ∀ w' ∈ KK β T δ x',
      sectionInducedForm u G w w' = C (coeff 1 (sectionInducedForm u G w w')) * X * es (x - x') := fun x x' w hw w' hw' => by
    obtain ⟨a1, a2⟩ := (mem_KK_iff_isEig_and_dd_eq_zero hc T δ x w).mp hw
    obtain ⟨b1, b2⟩ := (mem_KK_iff_isEig_and_dd_eq_zero hc T δ x' w').mp hw'
    obtain ⟨c, e⟩ := eigensectionClass_odeFirst (hode w w' x x' (funext a1.2) (funext b1.2) a2 b2)
    rw [e, coeff_one_C_mul_X_mul_es]
  have e2 : ∀ x x', ∀ w ∈ KK β T δ x, ∀ w' ∈ KK β T δ x', ¬ Eqv β x x' → coeff 1 (sectionInducedForm u G w w') = 0 :=
    fun x x' w hw w' hw' hn => by
      by_contra hne
      have a := F_hol u G hc hGh hBh ((mem_KK_iff_isEig_and_dd_eq_zero hc T δ x w).mp hw).1.1 ((mem_KK_iff_isEig_and_dd_eq_zero hc T δ x' w').mp hw').1.1
      rw [e1 x x' w hw w' hw', mul_comm] at a
      obtain ⟨b, hb⟩ := hL3 _ _ (mul_ne_zero (by simpa using hne) X_ne_zero)
        ((holomorphicSubring hc).mul_mem (hol_C₂ hc.zero _) (hol_X hc.zero)) a
      exact hn (exponentEqv_symm hc ⟨b, by linear_combination hb⟩)
  refine ⟨fun x x' w hw w' hw' => ⟨fun k k' hk hk' => ?_, e2 x x' w hw w' hw'⟩, fun x => ⟨fun w hw hz => ?_,
    fun w hw w' _ => ?_⟩⟩
  · rw [← e1 x x' w hw w' hw']
    exact bf_eq_bf_seriesSectionLift hF u hrel hι hrι hK hG hd hk hk' ((mem_KK_iff_isEig_and_dd_eq_zero hc T δ x w).mp hw).2
      ((mem_KK_iff_isEig_and_dd_eq_zero hc T δ x' w').mp hw').2
  · obtain ⟨-, -, hw0, A1, A2, -, -, hA2⟩ := hs
    have f1 : ∀ i, i ≠ i0 → sectionInducedForm u G w (ws i) = 0 := fun i hi => by
      by_cases he : Eqv β (xs i) x
      · obtain ⟨a, ha⟩ := he
        have m : es (β a) • ws i ∈ KK β T δ x := (mem_KK_iff_isEig_and_dd_eq_zero hc T δ x _).mpr
          ⟨ha ▸ isEig_es_smul hc (hw0 i) a, by rw [dd_series_smul, h1 i hi, mul_zero]⟩
        have q := e1 x x w hw _ m
        rw [hz _ m, map_zero, zero_mul, zero_mul, F_smul2] at q
        exact (mul_eq_zero.mp q).resolve_left (rescale_neg_one_ne_zero (eigensection_es_ne_zero _))
      · have m : ws i ∈ KK β T δ (xs i) := (mem_KK_iff_isEig_and_dd_eq_zero hc T δ _ _).mpr ⟨hw0 i, h1 i hi⟩
        rw [e1 x _ w hw _ m, e2 x _ w hw _ m fun q => he (exponentEqv_symm hc q), map_zero, zero_mul, zero_mul]
    have f2 : ∀ v, dd β δ v = 0 → sectionInducedForm u G w v = 0 := fun v hv => by
      have q : (X : PowerSeries CC) • v = ∑ i, (A2 *ᵥ v) i • ws i := by
        rw [← mulVec_w, mulVec_mulVec, ← hA2, smul_mulVec, one_mulVec]
      have q1 := congrArg (dd β δ) q
      rw [dd_series_smul, hv, mul_zero, dd_finset_sum, Finset.sum_eq_single i0
        (fun i _ hi => by rw [dd_series_smul, h1 i hi, mul_zero]) (by simp), dd_series_smul, h0] at q1
      have q2 : (A2 *ᵥ v) i0 = 0 := (mul_eq_zero.mp q1.symm).resolve_right X_ne_zero
      have q3 := congrArg (sectionInducedForm u G w) q
      rw [F_smul2, F_sum2, Finset.sum_eq_zero fun i _ => by
        by_cases hi : i = i0
        · rw [hi, q2, map_zero, zero_mul]
        · rw [f1 i hi, mul_zero]] at q3
      exact (mul_eq_zero.mp q3).resolve_left (rescale_neg_one_ne_zero X_ne_zero)
    obtain ⟨t0, ht0⟩ : ∃ t, ProPSurfaceGroupDuality.bd u t ≠ 0 := by
      by_contra hn
      push Not at hn
      have q := bd_dotProduct_eq_sum_chainImage u hd (seriesSectionLift G (ws i0))
      rw [projection_lift_eq_self hG, show ProPSurfaceGroupDuality.bd u = 0 from funext hn, zero_dotProduct] at q
      exact X_ne_zero (h0.symm.trans q.symm)
    obtain ⟨lam, hl⟩ := smul_sub_smul_relator_isCuspChain hC (rescale (-1 : CC)) u hrel hι t0 (seriesSectionLift G w) fun k hk => by
      rw [bd_dotProduct_eq_sum_chainImage u hd] at hk
      rw [bf_eq_bf_seriesSectionLift hF u hrel hι hrι hK hG hd (projection_lift_eq_self hG w) rfl ((mem_KK_iff_isEig_and_dd_eq_zero hc T δ x w).mp hw).2 hk]
      exact f2 _ hk
    refine ⟨_, rescale_neg_one_ne_zero ht0, _, hl, ?_⟩
    rw [chainImage_sub, chainImage_smul, chainImage_smul, hR, smul_zero, sub_zero, projection_lift_eq_self hG]
  · have q := hB.2 _ (rescale (-1 : CC)) g n u hrel rescale_neg_one_rescale_neg_one₂ hι (seriesSectionLift G w) (seriesSectionLift G w') (by
      rw [bd_dotProduct_eq_sum_chainImage u hd, projection_lift_eq_self hG]
      exact ((mem_KK_iff_isEig_and_dd_eq_zero hc T δ x w).mp hw).2)
    rw [sectionInducedForm, q, map_neg, coeff_rescale, sectionInducedForm]
    ring

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
