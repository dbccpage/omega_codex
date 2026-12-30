import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FixedWeightOneVectors.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FixedWeightOneVectors.WeightOnePart
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TwistedVectorStatements

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Hi
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.DeterminantFactorization

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem hc_main_atEveryPrime : SurfaceWeightOneVectorAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hG hSs h2 hW V0 hV0
  classical
  obtain ⟨c, hc⟩ := hc_th_atEveryPrime hG hSs h2 hW V0 hV0
  refine ⟨c, fun k V S hV hS hS0 Ω _ _ _ Y h0 hfix C hC l φ hl hφ => ?_⟩
  obtain ⟨hVo, hth⟩ := hc k V hV
  have hn : ∀ x ∈ V0, ∀ v ∈ V, x * v * x⁻¹ ∈ V := fun x hx v hv => by
    have hv0 := ((hV v).1 hv).1
    refine (hV _).2 ⟨V0.mul_mem (V0.mul_mem hx hv0) (V0.inv_mem hx), fun l hl => ?_⟩
    rw [hl.1.2 _ (V0.mul_mem hx hv0) _ (V0.inv_mem hx), hl.1.2 _ hx _ hv0, AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_inv₃ p hl.1 hx,
      add_neg_cancel_comm]
    exact ((hV v).1 hv).2 l hl
  have hC0 : 0 ≤ C := by
    simpa using hC 0 0 ⟨⟨continuousOn_const, fun _ _ _ _ => by simp⟩, fun _ _ => rfl⟩ fun u => by simp [padicIntToComplexPadic]
  have key : ∀ m : ContinuousPadicComplexHoms p V, (∀ v, ‖(m : V → ℂ_[p]) v‖ ≤ 1) → ‖Y m‖ ≤ (p : ℝ) ^ ((k : ℝ) + c) * C := fun m hm => by
    obtain ⟨φ1, h1, h2, h3⟩ := hth m m.2 1 hm
    have sub : ∀ w, Submodule.span ℂ_[p] (HomsOfWeight₂ p ρ V w) ≤ ContinuousPadicComplexHoms p V := fun w =>
      Submodule.span_le.2 fun ψ ⟨_, _, _, h⟩ => h.1
    have z : ∀ ψ (hψ : ψ ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p ρ V 0)), Y ⟨ψ, sub 0 hψ⟩ = 0 := fun ψ hψ => by
      induction hψ using Submodule.span_induction with
      | mem ψ h => exact h0 _ h
      | zero => exact map_zero Y
      | add a b ha hb iha ihb => exact (map_add Y ⟨a, sub 0 ha⟩ ⟨b, sub 0 hb⟩).trans (by rw [iha, ihb, add_zero])
      | smul r a ha ih => exact (map_smul Y r ⟨a, sub 0 ha⟩).trans (by rw [ih, smul_zero])
    have e1 : Y m = Y ⟨φ1, sub 1 h1⟩ := by
      rw [← sub_eq_zero, ← map_sub]
      exact z _ h2
    obtain ⟨r, L, d, hL, hd⟩ := hc_sat hG.2.2.1 hG.2.2.2.1 hVo φ1 h1 _ h3
    let ψ : Fin r → ContinuousPadicComplexHoms p V := fun j => ⟨fun v => padicIntToComplexPadic p (L j v), hc_ioc.comp (hL j).1.1.1.domRestrict,
      fun u v => by simp only [Subgroup.coe_mul, (hL j).1.1.2 _ u.2 _ v.2, padicIntToComplexPadic, map_add]⟩
    have e2 : (⟨φ1, sub 1 h1⟩ : ContinuousPadicComplexHoms p V) = ∑ j, d j • ψ j := by
      refine Subtype.ext (funext fun v => ?_)
      simp [ψ, hd v]
    rw [e1, e2, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
    rw [map_smul, norm_smul]
    exact mul_le_mul (by simpa using (hL j).2) (hC (L j) (ψ j) (hL j).1 fun _ => rfl) (norm_nonneg _) (by positivity)
  obtain ⟨ι, _, s, e, he, he', m, hm, hm1, hsum⟩ := hc_m hG.2.2.1 hG.2.2.2.1 V0 V S hV0 hVo hS hS0 k hn
    (fun x hx y hy => (hV _).2 ⟨V0.mul_mem (V0.inv_mem (V0.mul_mem hx hy)) (V0.mul_mem hy hx), fun l hl => by
      rw [hl.1.2 _ (V0.inv_mem (V0.mul_mem hx hy)) _ (V0.mul_mem hy hx),
        AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_inv₃ p hl.1 (V0.mul_mem hx hy), hl.1.2 _ hx _ hy, hl.1.2 _ hy _ hx, add_comm (l y),
        neg_add_cancel]
      exact dvd_zero _⟩)
    (fun x hx => (hV _).2 ⟨V0.pow_mem hx _, fun l hl => by
      rw [AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_pow₂ p hl.1 hx, Nat.cast_pow]
      exact dvd_mul_right _ _⟩) l hl.1
  let mc : ι → ContinuousPadicComplexHoms p V := fun i =>
    ⟨fun u => m ⟨(s i : F) * u * (s i : F)⁻¹, hn _ (hS0 (s i).2) _ u.2⟩,
      hm.1.comp (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _), fun u v => by
        rw [← hm.2]
        refine congrArg m (Subtype.ext ?_)
        simp only [Subgroup.coe_mul]
        group⟩
  have e3 : ((p : ℂ_[p]) ^ k) • φ = ∑ i, mc i := by
    refine Subtype.ext (funext fun v => ?_)
    simp [mc, hφ v, hsum v]
  have e4 : ∀ i, Y (mc i) = Y ⟨m, hm⟩ := fun i => hfix _ (s i).2 ⟨m, hm⟩ (mc i) fun u u' h =>
    congrArg m (Subtype.ext h.symm)
  have e5 : ((p : ℂ_[p]) ^ k) • Y φ = ((p : ℂ_[p]) ^ e) • Y ⟨m, hm⟩ := by
    rw [← map_smul, e3, map_sum, Finset.sum_congr rfl fun i _ => e4 i, Finset.sum_const, Finset.card_univ, he,
      ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have e6 := congrArg norm e5
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_smul, norm_smul, norm_pow, norm_pow, (rankOneBaseCp p).norm_p, inv_pow, inv_pow,
    inv_mul_eq_iff_eq_mul₀ (pow_pos hp k).ne'] at e6
  have e7 : (p : ℝ) ^ (2 * (k : ℝ) + c) = (p : ℝ) ^ k * (p : ℝ) ^ ((k : ℝ) + c) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hp]
    congr 1
    ring
  rw [e6, e7, he', Nat.cast_pow, div_eq_inv_mul, mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (key ⟨m, hm⟩ hm1) (by positivity)) (by positivity)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Hi
