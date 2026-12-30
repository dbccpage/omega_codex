import Gln.ArtinConjecture.GaloisFields.PadicGroups.ColumnAverageIteration.ColumnAverages
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.a5y_x1iter3
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

theorem q_gt : (1 : ℝ) < (Q.x.q : ℝ) := SymplecticTransfer.one_lt_residueCard₇ Q.w

theorem ball_eq (R : ℝ) : {a : Q.x.K | ‖a‖ ≤ R} = Metric.closedBall 0 R := by ext; simp

theorem ball_meas (R : ℝ) : MeasurableSet {a : Q.x.K | ‖a‖ ≤ R} :=
  (isClosed_le continuous_norm continuous_const).measurableSet

def vb (R : ℝ) : ℝ := (Q.Dx.dx {a : Q.x.K | ‖a‖ ≤ R}).toReal

theorem vb_pos_of_pos {R : ℝ} (hR : 0 < R) : 0 < vb Q R := by
  have := Q.Dx.haar
  unfold vb
  have ho : IsOpen {a : Q.x.K | ‖a‖ ≤ R} := by
    rw [ball_eq]; exact IsUltrametricDist.isOpen_closedBall _ hR.ne'
  have hc : IsCompact {a : Q.x.K | ‖a‖ ≤ R} := by
    rw [ball_eq]; exact isCompact_closedBall _ _
  exact ENNReal.toReal_pos (ho.measure_pos _ ⟨0, by simpa using hR.le⟩).ne' hc.measure_lt_top.ne

theorem ft1 (c₀ : ℤ) (hc₀ : ∀ x : Q.x.K, ‖x‖ ≤ (Q.x.q : ℝ) ^ c₀ → Q.Dx.ψ x = 1) (x₀ : Q.x.K)
    (hx₀ : ‖x₀‖ ≤ (Q.x.q : ℝ) ^ (c₀ + 1)) (hψ0 : Q.Dx.ψ x₀ ≠ 1) (d : ℤ) (w : Q.x.K) :
    ∫ a in {a : Q.x.K | ‖a‖ ≤ (Q.x.q : ℝ) ^ (-d)}, (Q.Dx.ψ (-(a * w)) : ℂ) ∂Q.Dx.dx =
      if ‖w‖ ≤ (Q.x.q : ℝ) ^ (c₀ + d) then (vb Q ((Q.x.q : ℝ) ^ (-d)) : ℂ) else 0 := by
  have := Q.Dx.haar
  have hq := q_gt Q
  have hq0 : (0 : ℝ) < Q.x.q := by linarith
  split_ifs with hw
  · rw [setIntegral_congr_fun (ball_meas Q _) (g := fun _ => (1 : ℂ)) fun a ha => ?_]
    · rw [setIntegral_const, Complex.real_smul, mul_one]; rfl
    · have hn : ‖-(a * w)‖ ≤ (Q.x.q : ℝ) ^ c₀ := by
        rw [norm_neg, norm_mul]
        calc ‖a‖ * ‖w‖ ≤ (Q.x.q : ℝ) ^ (-d) * (Q.x.q : ℝ) ^ (c₀ + d) :=
              mul_le_mul ha hw (norm_nonneg _) (zpow_pos hq0 _).le
          _ = (Q.x.q : ℝ) ^ c₀ := by rw [← zpow_add₀ hq0.ne']; congr 1; ring
      simp only [hc₀ _ hn, Circle.coe_one]
  · have hw0 : w ≠ 0 := by rintro rfl; exact hw (by simpa using (zpow_pos hq0 _).le)
    obtain ⟨kk, hk⟩ := SymplecticTransfer.exists_norm_zpow (x := w) hw0
    have hkk : c₀ + d < kk := by
      by_contra hc
      exact hw (hk ▸ zpow_le_zpow_right₀ hq.le (by omega))
    set χ : AddChar Q.x.K Circle := Q.Dx.ψ.compAddMonoidHom (AddMonoidHom.mulRight (-w))
    have hχ : ∀ a, (Q.Dx.ψ (-(a * w)) : ℂ) = (χ a : ℂ) := fun a => by
      simp [χ, AddChar.compAddMonoidHom_apply, mul_neg]
    simp only [hχ]
    refine SymplecticTransfer.integral_char_ball _ χ (y := x₀ * (-w)⁻¹) ?_ ?_
    · rw [norm_mul, norm_inv, norm_neg, hk, ← div_eq_mul_inv]
      change ‖x₀‖ / (Q.x.q : ℝ) ^ kk ≤ (Q.x.q : ℝ) ^ (-d)
      rw [div_le_iff₀ (zpow_pos hq0 _)]
      calc ‖x₀‖ ≤ (Q.x.q : ℝ) ^ (c₀ + 1) := hx₀
        _ ≤ (Q.x.q : ℝ) ^ (-d + kk) := zpow_le_zpow_right₀ hq.le (by omega)
        _ = (Q.x.q : ℝ) ^ (-d) * (Q.x.q : ℝ) ^ kk := zpow_add₀ hq0.ne' _ _
    · have : x₀ * (-w)⁻¹ * (-w) = x₀ := by field_simp
      change Q.Dx.ψ (x₀ * (-w)⁻¹ * -w) ≠ 1
      rw [this]; exact hψ0

theorem psi_sum {K : Type} [AddCommGroup K] (ψ : AddChar K Circle) {ι : Type} (s : Finset ι) (f : ι → K) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, ih, Finset.prod_insert ha]

def eta (r : ℕ) (d : ℤ) (x : Fin r → Q.x.K) : ℂ :=
  ∏ c, ((vb Q ((Q.x.q : ℝ) ^ (-d)) : ℂ)⁻¹ * (if ‖x c‖ ≤ (Q.x.q : ℝ) ^ (-d) then 1 else 0))

theorem ft (c₀ : ℤ) (hc₀ : ∀ x : Q.x.K, ‖x‖ ≤ (Q.x.q : ℝ) ^ c₀ → Q.Dx.ψ x = 1) (x₀ : Q.x.K)
    (hx₀ : ‖x₀‖ ≤ (Q.x.q : ℝ) ^ (c₀ + 1)) (hψ0 : Q.Dx.ψ x₀ ≠ 1) (r : ℕ) (d : ℤ) (z : Fin r → Q.x.K) :
    ∫ x, eta Q r d x * (Q.Dx.ψ (-(∑ i, x i * z i)) : ℂ) ∂Measure.pi (fun _ => Q.Dx.dx) =
      if ∀ i, ‖z i‖ ≤ (Q.x.q : ℝ) ^ (c₀ + d) then 1 else 0 := by
  have := Q.Dx.haar
  have hV : (vb Q ((Q.x.q : ℝ) ^ (-d)) : ℂ) ≠ 0 := by
    have := vb_pos_of_pos Q (zpow_pos (by linarith [q_gt Q] : (0 : ℝ) < Q.x.q) (-d)); exact_mod_cast this.ne'
  have e : ∀ x : Fin r → Q.x.K, eta Q r d x * (Q.Dx.ψ (-(∑ i, x i * z i)) : ℂ) =
      ∏ i, ((vb Q ((Q.x.q : ℝ) ^ (-d)) : ℂ)⁻¹ * (if ‖x i‖ ≤ (Q.x.q : ℝ) ^ (-d) then 1 else 0) *
        (Q.Dx.ψ (-(x i * z i)) : ℂ)) := by
    intro x
    rw [eta, ← Finset.sum_neg_distrib, psi_sum]
    have hc : ((∏ i, Q.Dx.ψ (-(x i * z i)) : Circle) : ℂ) = ∏ i, (Q.Dx.ψ (-(x i * z i)) : ℂ) :=
      map_prod Circle.coeHom _ _
    rw [hc, ← Finset.prod_mul_distrib]
  simp only [e]
  rw [integral_fintype_prod_eq_prod (f := fun i (a : Q.x.K) => (vb Q ((Q.x.q : ℝ) ^ (-d)) : ℂ)⁻¹ *
    (if ‖a‖ ≤ (Q.x.q : ℝ) ^ (-d) then 1 else 0) * (Q.Dx.ψ (-(a * z i)) : ℂ))]
  have e1 : ∀ i, ∫ a, (vb Q ((Q.x.q : ℝ) ^ (-d)) : ℂ)⁻¹ * (if ‖a‖ ≤ (Q.x.q : ℝ) ^ (-d) then 1 else 0) *
      (Q.Dx.ψ (-(a * z i)) : ℂ) ∂Q.Dx.dx = if ‖z i‖ ≤ (Q.x.q : ℝ) ^ (c₀ + d) then 1 else 0 := by
    intro i
    have : (fun a : Q.x.K => (vb Q ((Q.x.q : ℝ) ^ (-d)) : ℂ)⁻¹ * (if ‖a‖ ≤ (Q.x.q : ℝ) ^ (-d) then 1 else 0) *
        (Q.Dx.ψ (-(a * z i)) : ℂ)) = fun a => (vb Q ((Q.x.q : ℝ) ^ (-d)) : ℂ)⁻¹ *
        Set.indicator {a : Q.x.K | ‖a‖ ≤ (Q.x.q : ℝ) ^ (-d)} (fun a => (Q.Dx.ψ (-(a * z i)) : ℂ)) a := by
      funext a
      simp only [Set.indicator, Set.mem_ofPred_eq]
      split_ifs <;> ring
    rw [this, integral_const_mul, integral_indicator (ball_meas Q _), ft1 Q c₀ hc₀ x₀ hx₀ hψ0 d (z i)]
    split_ifs
    · exact inv_mul_cancel₀ hV
    · exact mul_zero _
  simp only [e1]
  convert Fintype.prod_boole

theorem eta_zero (r : ℕ) (d : ℤ) (x : Fin r → Q.x.K) (hx : ¬ ∀ c, ‖x c‖ ≤ (Q.x.q : ℝ) ^ (-d)) :
    eta Q r d x = 0 := by
  push Not at hx
  obtain ⟨c, hc⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ c) (by rw [if_neg (not_le.2 hc), mul_zero])

theorem eta_int (c₀ : ℤ) (hc₀ : ∀ x : Q.x.K, ‖x‖ ≤ (Q.x.q : ℝ) ^ c₀ → Q.Dx.ψ x = 1) (x₀ : Q.x.K)
    (hx₀ : ‖x₀‖ ≤ (Q.x.q : ℝ) ^ (c₀ + 1)) (hψ0 : Q.Dx.ψ x₀ ≠ 1) (r : ℕ) (d : ℤ) :
    ∫ x, eta Q r d x ∂Measure.pi (fun _ => Q.Dx.dx) = 1 := by
  have := ft Q c₀ hc₀ x₀ hx₀ hψ0 r d 0
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero, AddChar.map_zero_eq_one, Circle.coe_one,
    mul_one, norm_zero] at this
  rw [this, if_pos fun _ => (zpow_pos (by linarith [q_gt Q]) _).le]

theorem eta_box (r : ℕ) (d : ℤ) (x : Fin r → Q.x.K) :
    eta Q r d x = ((vb Q ((Q.x.q : ℝ) ^ (-d)) : ℂ)⁻¹) ^ r *
      (if ∀ c, ‖x c‖ ≤ (Q.x.q : ℝ) ^ (-d) then 1 else 0) := by
  rw [eta, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  convert Fintype.prod_boole

theorem eta_lc (r : ℕ) (d : ℤ) : IsLocallyConstant (eta Q r d) := by
  have hb : IsOpen {x : Fin r → Q.x.K | ∀ c, ‖x c‖ ≤ (Q.x.q : ℝ) ^ (-d)} := by
    have : {x : Fin r → Q.x.K | ∀ c, ‖x c‖ ≤ (Q.x.q : ℝ) ^ (-d)} = ⋂ c, (fun x => x c) ⁻¹' {a | ‖a‖ ≤ (Q.x.q : ℝ) ^ (-d)} := by
      ext; simp
    rw [this]
    refine isOpen_iInter_of_finite fun c => (continuous_apply c).isOpen_preimage _ ?_
    rw [ball_eq]; exact IsUltrametricDist.isOpen_closedBall _ (zpow_pos (by linarith [q_gt Q]) _).ne'
  have hc : IsClosed {x : Fin r → Q.x.K | ∀ c, ‖x c‖ ≤ (Q.x.q : ℝ) ^ (-d)} := by
    have : {x : Fin r → Q.x.K | ∀ c, ‖x c‖ ≤ (Q.x.q : ℝ) ^ (-d)} = ⋂ c, (fun x => x c) ⁻¹' {a | ‖a‖ ≤ (Q.x.q : ℝ) ^ (-d)} := by
      ext; simp
    rw [this]
    exact isClosed_iInter fun c => (isClosed_le continuous_norm continuous_const).preimage (continuous_apply c)
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  by_cases hx : ∀ c, ‖x c‖ ≤ (Q.x.q : ℝ) ^ (-d)
  · refine ⟨_, hb, hx, fun x' hx' => ?_⟩
    have hx'' : ∀ c, ‖x' c‖ ≤ (Q.x.q : ℝ) ^ (-d) := hx'
    rw [eta_box, eta_box, if_pos hx, if_pos hx'']
  · refine ⟨_, hc.isOpen_compl, hx, fun x' hx' => ?_⟩
    have hx'' : ¬ ∀ c, ‖x' c‖ ≤ (Q.x.q : ℝ) ^ (-d) := hx'
    rw [eta_box, eta_box, if_neg hx, if_neg hx'']

theorem eta_cs (r : ℕ) (d : ℤ) : HasCompactSupport (eta Q r d) :=
  HasCompactSupport.intro (ArtinGaloisProofs.TestFunctionAverage.box_cpt r ((Q.x.q : ℝ) ^ (-d))) fun x hx => eta_zero Q r d x hx

end ArtinGaloisProofs.a5y_x1iter3
