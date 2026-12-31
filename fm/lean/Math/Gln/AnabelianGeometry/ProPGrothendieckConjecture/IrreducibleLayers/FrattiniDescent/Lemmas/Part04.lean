import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.ChainRule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus

noncomputable section
namespace ProPGrothendieck.IR
open MvPowerSeries TrivSqZeroExt
open scoped MvPowerSeries.WithPiTopology
theorem rk_holds : SurfaceRankInPowerSeriesRing := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG O h x χ hO hx G' sub
  classical
  obtain ⟨f1, -, f3, -⟩ := foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ hO hx
  have j := fun k (m : k ∈ HomologyTrivialStabilizer₂ p G' O) => foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ hO hx k ⟨m.1.imp fun _ c => ⟨sub c.1, c.2⟩, m.2⟩
  have key : ∀ k ∈ HomologyTrivialStabilizer₂ p G' O, ∀ J t δ u, IsSurfaceCohomologyMatrix x χ k J t δ → u * δ = t ^ (2 * h - 2) → ∀ ev : SurfacePowerSeriesRing p h →+* DualNumber ℂ_[p], Continuous ev → (∃ y, (ev (χ y)).fst ≠ 1) →
      ∀ γ, IsTracePowerOverDet (ev.toMonoidHom.comp χ) k γ ↔ γ = ev u := by
    rintro k hk J t δ u hJ e ev hev ⟨v, hv⟩ γ
    obtain ⟨⟨B⟩, A, A1, A2, A3⟩ := (j k hk).2 J t δ hJ _ ev _ hev rfl (by
      by_contra! n
      exact hv (kl_one f1 (klF ev) (fun i => by simpa [isUnit_iff_isUnit_fst, kl_F] using n i) v))
    rw [← ((isUnit_of_isSurfaceCohomologyMatrix hJ).map ev).mul_left_inj, ← map_mul, e, map_pow, ← A2, ← A3, ← Fintype.card_fin (2 * h - 2), ← Module.finrank_eq_card_basis B]
    exact ⟨fun ⟨A', s, t⟩ => (induced_cohomology_map_unique s A1 : A' = A) ▸ t, fun t => ⟨A, A1, t⟩⟩
  constructor
  · rintro ⟨ψ, k, γ, h1, h2, ⟨y, h3⟩, h4⟩
    choose ev c e using fun i => f3 (ψ i) (h1 i).1
    obtain rfl := funext e
    choose J t δ hJ using fun i => (j _ (h1 i).2.1).1
    choose u hu using fun i => (isUnit_of_isSurfaceCohomologyMatrix (hJ i)).exists_left_inv
    have e' i : t i ^ (2 * h - 2) * u i * δ i = t i ^ (2 * h - 2) := by rw [mul_assoc, hu, mul_one]
    generalize hw : (fun i => t i ^ (2 * h - 2) * u i) = w
    replace e' i : w i * δ i = t i ^ (2 * h - 2) := hw ▸ e' i
    have q : klF (ev 1) = klF (ev 0) := continuous_eval_mvPowerSeries_ext (continuous_fst_eval (c 1)) (continuous_fst_eval (c 0)) fun i => by
      have : klF (ev 1) (χ (x i)) = klF (ev 0) (χ (x i)) := (h2 (x i)).symm
      rwa [hx.2.2.2, map_add, map_add, map_one, map_one, add_right_inj] at this
    have v i l : γ i l = ev i (w l) := (key _ (h1 l).2.1 _ _ _ _ (hJ l) (e' l) _ (c i) ⟨y, by
      fin_cases i
      exacts [h3, (h2 y).symm.trans_ne h3]⟩ _).1 ((h1 i).2.2 l)
    by_contra! n
    apply h4
    simp only [Matrix.det_fin_two, Matrix.map_apply, v, snd_eval_eq_sum_pderiv _ (c 0) (w _), snd_eval_eq_sum_pderiv _ (c 1) (w _), q, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
    have := congrArg (klF (ev 0)) (n k w ![r, s] fun l => ⟨(h1 l).2.1, _, _, _, hJ l, e' l⟩)
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_mul, map_zero] at this
    linear_combination (ev 0 (X r)).snd * (ev 1 (X s)).snd * this
  · rintro ⟨k, γ, i, h1, h2⟩
    obtain ⟨e, c, ⟨n, hn⟩, z⟩ : ∃ e : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous e ∧ (∃ n : ℕ, ∀ i, (1 + e (X i)) ^ p ^ n = 1) ∧
        e (X (i 0) * (Matrix.of fun a b => pderiv (R := ℤ_[p]) (i a) (γ b)).det) ≠ 0 := by
      by_contra! n
      refine mul_ne_zero (a := X (i 0)) (fun z => by simpa using congrArg (coeff (.single (i 0) 1)) z) h2 (MvPowerSeries.ext fun d => ?_)
      have := seriesVanishingAtTorsionPoints_holds p _ Unit (fun _ => _) (fun _ => 1) (fun e c t => by rw [Fintype.sum_unique, n e c t, mul_zero]) d
      rwa [Fintype.sum_unique, one_mul, ← norm_eq_zero, SenTheoryCharts.norm_zC₂, norm_eq_zero] at this
    rw [map_mul, mul_ne_zero_iff] at z
    choose ev d s using fun r => exists_continuous_eval_dualNumber (fun l => inl (e (X l)) + inr (if l = i r then 1 else 0)) fun l => by
      simpa [-DualNumber.inr_eq_smul_eps] using HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (show ‖(1 + e (X l)) ^ p ^ n - 1‖ < 1 by simp [hn])
    have q r : klF (ev r) = e := continuous_eval_mvPowerSeries_ext (continuous_fst_eval (d r)) c fun l => by simp [kl_F, s, -DualNumber.inr_eq_smul_eps]
    have q' r y : (ev r (χ y)).fst = e (χ y) := by rw [← kl_F, q]
    have y1 r : ∃ y, (ev r (χ y)).fst ≠ 1 := ⟨x (i 0), by rw [q']; simpa [hx.2.2.2] using z.1⟩
    refine ⟨fun r => (ev r).toMonoidHom.comp χ, k, .of fun r l => ev r (γ l), fun r => ⟨(d r).comp hx.2.2.1, (h1 r).1, fun l => ?_⟩, fun y => (q' 0 y).trans (q' 1 y).symm, y1 0, ?_⟩
    · obtain ⟨m, J, t, δ, hJ, u⟩ := h1 l
      exact (key _ m _ _ _ _ hJ u _ (d r) (y1 r) _).2 rfl
    · rw [RingHom.map_det] at z
      convert z.2 using 2
      ext r l
      simp [snd_eval_eq_sum_pderiv _ (d r) (γ l), q, s, -DualNumber.inr_eq_smul_eps, -Fintype.sum_sum_type]
end ProPGrothendieck.IR
