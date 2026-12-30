import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Preliminaries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.ArithmeticFormsBasic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.Exponential

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

namespace PB
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PB p h)

theorem lp_p_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos

theorem zero_lt_expConvergenceRadius₂ : 0 < expConvergenceRadius p := AbsoluteGrothendieck.SenFunctionGaussPoints.U.tateAlgebras_lemma31 p

theorem r_pos (n : ℕ) : 0 < D.r n := by
  unfold PB.r; have := norm_pos_iff.2 D.planeConstantNeZero; have := lp_p_pos (p := p); positivity

theorem ρ_pos (n : ℕ) : 0 < D.ρ n := by
  unfold PB.ρ; have := lp_p_pos (p := p); positivity

theorem natCast_prime_ne_zero₂ : (p : D.K) ≠ 0 := by
  intro h0; have := D.norm_p; rw [h0, norm_zero] at this
  have := lp_p_pos (p := p); have : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  linarith

theorem r_val (n : ℕ) : ∃ c ∈ D.F, c ≠ 0 ∧ ‖c‖ = D.r n ∧ ∀ a, D.r n * ‖D.β a‖ ≠ expConvergenceRadius p := by
  refine ⟨((p : D.K) ^ n)⁻¹ * D.cr, ?_, ?_, ?_, fun a => D.ne_expConvergenceRadius n a⟩
  · exact D.F.mul_mem (D.F.inv_mem (D.F.pow_mem (natCast_mem D.F p) n)) D.radius_mem_field
  · exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ D.natCast_prime_ne_zero₂)) D.planeConstantNeZero
  · rw [norm_mul, norm_inv, norm_pow, D.norm_p, inv_pow, inv_inv]; rfl

theorem ρ_val (n : ℕ) : ∃ c ∈ D.F, c ≠ 0 ∧ ‖c‖ = D.ρ n := by
  refine ⟨((p : D.K) ^ n)⁻¹, ?_, ?_, ?_⟩
  · exact D.F.inv_mem (D.F.pow_mem (natCast_mem D.F p) n)
  · exact inv_ne_zero (pow_ne_zero _ D.natCast_prime_ne_zero₂)
  · rw [norm_inv, norm_pow, D.norm_p, inv_pow, inv_inv]; rfl

theorem lp_βa (a b : Fin h → ℤ_[p]) : D.β (a + b) = D.β a + D.β b := by
  rw [D.β_lin (a + b), D.β_lin a, D.β_lin b, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, map_add, add_mul]

theorem lp_γa (a b : Fin h → ℤ_[p]) : D.γ (a + b) = D.γ a + D.γ b := by
  rw [D.γ_lin (a + b), D.γ_lin a, D.γ_lin b, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, map_add, add_mul]

theorem β_add (a b : Fin h → ℤ_[p]) : D.β (a + b) = D.β a + D.β b ∧ D.γ (a + b) = D.γ a + D.γ b :=
  ⟨D.lp_βa a b, D.lp_γa a b⟩

theorem β_smul (c : ℤ_[p]) (a : Fin h → ℤ_[p]) :
    D.β (c • a) = D.io (GaussFieldAbelConverse.zc p c) * D.β a ∧ D.γ (c • a) = D.io (GaussFieldAbelConverse.zc p c) * D.γ a := by
  constructor
  · rw [D.β_lin (c • a), D.β_lin a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  · rw [D.γ_lin (c • a), D.γ_lin a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

theorem β_neg (a : Fin h → ℤ_[p]) : D.β (-a) = -D.β a ∧ D.γ (-a) = -D.γ a := by
  constructor
  · rw [D.β_lin (-a), D.β_lin a, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.neg_apply, map_neg, neg_mul]
  · rw [D.γ_lin (-a), D.γ_lin a, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.neg_apply, map_neg, neg_mul]

theorem lp_β0 : D.β 0 = 0 ∧ D.γ 0 = 0 := by
  constructor
  · rw [D.β_lin 0]; simp
  · rw [D.γ_lin 0]; simp

theorem lp_βs (a b : Fin h → ℤ_[p]) : D.β (a - b) = D.β a - D.β b := by
  rw [sub_eq_add_neg, D.lp_βa, (D.β_neg b).1, ← sub_eq_add_neg]

theorem lp_γs (a b : Fin h → ℤ_[p]) : D.γ (a - b) = D.γ a - D.γ b := by
  rw [sub_eq_add_neg, D.lp_γa, (D.β_neg b).2, ← sub_eq_add_neg]

theorem β_inj : Function.Injective D.β := by
  intro a b hab
  obtain ⟨c, hc, hl⟩ := D.β_low
  have h1 := hl (a - b)
  rw [D.lp_βs, hab, sub_self, norm_zero] at h1
  have h2 : ‖a - b‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (a - b)]) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h2)

theorem norm_embedding_padicInt (c : ℤ_[p]) : ‖D.io (GaussFieldAbelConverse.zc p c)‖ = ‖c‖ := by
  rw [D.io_norm, AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂]

theorem norm_ck_eq_one (σ : D.Γ) : ‖D.ck σ‖ = 1 := by
  unfold PB.ck; rw [D.norm_embedding_padicInt]; exact PadicInt.isUnit_iff.1 (Units.isUnit _)

theorem character_mul₃ (σ τ : D.Γ) : D.ck (σ * τ) = D.ck σ * D.ck τ := by
  unfold PB.ck; rw [map_mul, Units.val_mul, map_mul, map_mul]

theorem character_one₂ : D.ck 1 = 1 := by
  unfold PB.ck; rw [map_one, Units.val_one, map_one, map_one]

theorem smul_character (σ τ : D.Γ) : σ • D.ck τ = D.ck τ := D.planePadicIntFixed σ _

theorem a2_mul (σ τ : D.Γ) (f : IteratedPowerSeries D.K) : D.a2 (σ * τ) f = D.a2 σ (D.a2 τ f) := by
  apply co_ext; intro i j
  simp only [PB.a2, planeCoeff_coeffMapRescale, MulSemiringAction.toRingHom_apply, D.character_mul₃, mul_pow, smul_mul', smul_pow',
    mul_smul, D.smul_character]
  ring

theorem a2_one (f : IteratedPowerSeries D.K) : D.a2 1 f = f := by
  apply co_ext; intro i j
  simp [PB.a2, planeCoeff_coeffMapRescale, D.character_one₂]

theorem bracket_add₃ (a b : Fin h → ℤ_[p]) : D.br (a + b) = D.br a * D.br b := by
  unfold PB.br; rw [D.lp_βa, D.lp_γa, ex_add]

theorem bracket_zero₂ : D.br 0 = 1 := by
  unfold PB.br; rw [D.lp_β0.1, D.lp_β0.2, ex_zero]

theorem planeAction_bracket (σ : D.Γ) (a : Fin h → ℤ_[p]) : D.a2 σ (D.br a) = D.br (D.act σ a) := by
  unfold PB.a2 PB.br; rw [coeffMapRescale_planeExp, D.β_act, D.γ_act]; rfl

theorem planeInvolution_bracket (a : Fin h → ℤ_[p]) : io2 (D.br a) = D.br (-a) := by
  unfold PB.br; rw [planeInvolution_planeExp, (D.β_neg a).1, (D.β_neg a).2]

theorem lp_nβ_act (σ : D.Γ) (a : Fin h → ℤ_[p]) : ‖D.β (D.act σ a)‖ = ‖D.β a‖ := by
  rw [D.β_act, norm_mul, D.isom]; change ‖D.ck σ‖ * _ = _; rw [D.norm_ck_eq_one, one_mul]

theorem Tn_zero_add_neg_act (n : ℕ) : D.InLevelSublattice n 0 ∧ (∀ a b, D.InLevelSublattice n a → D.InLevelSublattice n b → D.InLevelSublattice n (a + b)) ∧ (∀ a, D.InLevelSublattice n a → D.InLevelSublattice n (-a)) ∧
    ∀ σ a, D.InLevelSublattice n (D.act σ a) ↔ D.InLevelSublattice n a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold PB.InLevelSublattice; rw [D.lp_β0.1, norm_zero, mul_zero]; exact zero_lt_expConvergenceRadius₂
  · intro a b ha hb; unfold PB.InLevelSublattice at *; rw [D.lp_βa]
    calc D.r n * ‖D.β a + D.β b‖ ≤ D.r n * max ‖D.β a‖ ‖D.β b‖ :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) (D.r_pos n).le
      _ = max (D.r n * ‖D.β a‖) (D.r n * ‖D.β b‖) := mul_max_of_nonneg _ _ (D.r_pos n).le
      _ < expConvergenceRadius p := max_lt ha hb
  · intro a ha; unfold PB.InLevelSublattice at *; rwa [(D.β_neg a).1, norm_neg]
  · intro σ a; unfold PB.InLevelSublattice; rw [D.lp_nβ_act]

end PB
end
end AbsoluteGrothendieck.ConstantClassPlane
