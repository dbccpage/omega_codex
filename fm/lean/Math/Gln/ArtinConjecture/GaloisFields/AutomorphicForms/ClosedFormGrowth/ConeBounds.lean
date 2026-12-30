import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedFormGrowth.PolynomialBounds
set_option autoImplicit false
open NumberField Matrix Complex ArtinGalois.Z
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6eta
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem hmin {ι : Type} [Fintype ι] (c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    0 < (∑ i, (c i)⁻¹ + 1)⁻¹ ∧ ∀ i, (∑ i, (c i)⁻¹ + 1)⁻¹ ≤ c i := by
  have hs : 0 ≤ ∑ i, (c i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hc i)).le
  refine ⟨inv_pos.2 (by linarith), fun i => ?_⟩
  rw [inv_le_comm₀ (by linarith) (hc i)]
  have := Finset.single_le_sum (f := fun i => (c i)⁻¹) (fun i _ => (inv_pos.2 (hc i)).le) (Finset.mem_univ i)
  linarith

theorem low_C {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ C, ∀ σ : X.Φ, ∀ v : Fin N → ℂ, c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ hm (x σ) *ᵥ v).re := by
  have h : ∀ σ : X.Φ, ∃ c : ℝ, 0 < c ∧ ∀ y ∈ (fun x : X.H => x σ) '' C, ∀ v : Fin N → ℂ,
      c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ hm y *ᵥ v).re :=
    fun σ => ArtinGaloisProofs.StabilizerFiniteness.lower (hC.image (continuous_apply σ)) (by rintro _ ⟨x, hx, rfl⟩; exact hCc hx σ)
  choose c hc hcb using h
  obtain ⟨h0, hle⟩ := hmin c hc
  refine ⟨_, h0, fun x hx σ v => ?_⟩
  exact (mul_le_mul_of_nonneg_right (hle σ) (by positivity)).trans (hcb σ _ ⟨x, hx, rfl⟩ v)

theorem ent_C {C : Set X.H} (hC : IsCompact C) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ x ∈ C, ∀ σ : X.Φ, ∀ i j, ‖hm (x σ) i j‖ ≤ T := by
  have hc : Continuous fun x : X.H => fun σ : X.Φ => fun i j => hm (x σ) i j :=
    continuous_pi fun σ => continuous_pi fun i => continuous_pi fun j =>
      (ArtinGaloisProofs.StabilizerFiniteness.hm_continuous₂.comp (continuous_apply σ)).matrix_elem i j
  obtain ⟨T, hT⟩ := hC.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max T 0, le_max_right _ _, fun x hx σ i j => ?_⟩
  exact ((norm_le_pi_norm (fun j => hm (x σ) i j) j).trans ((norm_le_pi_norm (fun i j => hm (x σ) i j) i).trans
    ((norm_le_pi_norm (fun σ i j => hm (x σ) i j) σ).trans (hT x hx)))).trans (le_max_left _ _)

theorem low_inv {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ C, ∀ σ : X.Φ, ∀ v : Fin N → ℂ, c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ (hm (x σ))⁻¹ *ᵥ v).re := by
  obtain ⟨c, c0, hc⟩ := low_C X hC hCc
  obtain ⟨T, T0, hT⟩ := ent_C X hC
  refine ⟨c / (N * T + 1) ^ 2, by positivity, fun x hx σ v => ?_⟩
  have hM : (hm (x σ)).PosDef := hCc hx σ
  have hu : IsUnit (hm (x σ)).det := isUnit_iff_ne_zero.2 hM.det_pos.ne'
  obtain ⟨w, hw⟩ : ∃ w, w = (hm (x σ))⁻¹ *ᵥ v := ⟨_, rfl⟩
  have hv : v = hm (x σ) *ᵥ w := by rw [hw, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have e : star v ⬝ᵥ (hm (x σ))⁻¹ *ᵥ v = star w ⬝ᵥ hm (x σ) *ᵥ w := by
    rw [← hw]
    conv_lhs => rw [hv]
    rw [star_mulVec, ← dotProduct_mulVec, hM.1.eq]
  have hn : ‖v‖ ≤ (N * T + 1) * ‖w‖ := by
    have h1 : ‖v‖ ≤ ‖mv (hm (x σ))‖ * ‖w‖ := by rw [hv, ← mv_apply]; exact (mv (hm (x σ))).le_opNorm w
    have h2 := mv_norm (hm (x σ)) T0 (hT x hx σ)
    simp only [Fintype.card_fin] at h2
    nlinarith [norm_nonneg w]
  have hq : 0 < N * T + 1 := by positivity
  calc c / (N * T + 1) ^ 2 * ‖v‖ ^ 2 ≤ c / (N * T + 1) ^ 2 * ((N * T + 1) * ‖w‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (by positivity)
    _ = c * ‖w‖ ^ 2 := by field_simp
    _ ≤ _ := by rw [e]; exact hc x hx σ w

theorem hermitianMatrix_smul_act (g : GL (Fin N) K) (r : ℝ) (x₀ : X.H) (σ : X.Φ) :
    hm ((r • X.act g x₀) σ) = (r : ℂ) • (g.val.map σ.1 * hm (x₀ σ) * (g.val.map σ.1)ᴴ) := by
  rw [Pi.smul_apply, ArtinGaloisProofs.z6quo.hermitianMatrix_smul₅, ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_act_eq₂]

theorem F1 {x₀ : X.H} {σ : X.Φ} {c : ℝ} (c0 : 0 ≤ c) (hc : ∀ v : Fin N → ℂ, c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ hm (x₀ σ) *ᵥ v).re)
    (g : GL (Fin N) K) {r : ℝ} (hr : 0 < r) (i j : Fin N) :
    r * c * ‖σ.1 (g.val i j)‖ ^ 2 ≤ ‖r • X.act g x₀‖ := by
  set G := g.val.map σ.1
  have h1 : (hm ((r • X.act g x₀) σ) i i).re = (r • X.act g x₀) σ i i := by simp [hm]
  rw [hermitianMatrix_smul_act, Matrix.smul_apply, ArtinGaloisProofs.StabilizerFiniteness.diag_entry, smul_eq_mul, re_ofReal_mul] at h1
  have h2 : (r • X.act g x₀) σ i i ≤ ‖r • X.act g x₀‖ :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ ((norm_le_pi_norm _ i).trans
      ((norm_le_pi_norm _ i).trans (norm_le_pi_norm _ σ))))
  have h3 := hc (star (G i))
  rw [norm_star] at h3
  have h4 : ‖σ.1 (g.val i j)‖ ≤ ‖G i‖ := norm_le_pi_norm (G i) j
  have h5 : r * c * ‖σ.1 (g.val i j)‖ ^ 2 ≤ r * (c * ‖G i‖ ^ 2) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h4 2) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h3 hr.le]


theorem hm_smul_act_inv {x₀ : X.H} {σ : X.Φ} (hx₀ : (hm (x₀ σ)).PosDef) (g : GL (Fin N) K) {r : ℝ} (hr : 0 < r) :
    (hm ((r • X.act g x₀) σ))⁻¹ =
      ((r⁻¹ : ℝ) : ℂ) • (((g⁻¹).val.map σ.1)ᴴ * (hm (x₀ σ))⁻¹ * ((g⁻¹).val.map σ.1)) := by
  rw [hermitianMatrix_smul_act]
  have hGi : (g⁻¹).val.map σ.1 * g.val.map σ.1 = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have hGi' : g.val.map σ.1 * (g⁻¹).val.map σ.1 = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have hP : (hm (x₀ σ))⁻¹ * hm (x₀ σ) = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hx₀.det_pos.ne')
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e : ((g⁻¹).val.map σ.1)ᴴ * (hm (x₀ σ))⁻¹ * ((g⁻¹).val.map σ.1) *
      (g.val.map σ.1 * hm (x₀ σ) * (g.val.map σ.1)ᴴ) = 1 := by
    calc _ = ((g⁻¹).val.map σ.1)ᴴ * ((hm (x₀ σ))⁻¹ * (((g⁻¹).val.map σ.1 * g.val.map σ.1) * hm (x₀ σ))) *
          (g.val.map σ.1)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hGi, Matrix.one_mul, hP, Matrix.mul_one, ← conjTranspose_mul, hGi', conjTranspose_one]
  rw [e, ← ofReal_mul, inv_mul_cancel₀ hr.ne', ofReal_one, one_smul]

theorem F2 {x₀ : X.H} {σ : X.Φ} (hx₀ : (hm (x₀ σ)).PosDef) {c : ℝ} (c0 : 0 ≤ c)
    (hc : ∀ v : Fin N → ℂ, c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ (hm (x₀ σ))⁻¹ *ᵥ v).re)
    (g : GL (Fin N) K) {r : ℝ} (hr : 0 < r) (i j : Fin N) :
    c * ‖σ.1 ((g⁻¹).val i j)‖ ^ 2 ≤ r * ‖(hm ((r • X.act g x₀) σ))⁻¹ j j‖ := by
  rw [hm_smul_act_inv X hx₀ g hr]
  have e : ((g⁻¹).val.map σ.1)ᴴ * (hm (x₀ σ))⁻¹ * ((g⁻¹).val.map σ.1) =
      ((g⁻¹).val.map σ.1)ᴴ * (hm (x₀ σ))⁻¹ * ((g⁻¹).val.map σ.1)ᴴᴴ := by rw [conjTranspose_conjTranspose]
  rw [e, Matrix.smul_apply, ArtinGaloisProofs.StabilizerFiniteness.diag_entry, smul_eq_mul]
  have h3 := hc (star (((g⁻¹).val.map σ.1)ᴴ j))
  rw [norm_star] at h3
  have h4 : ‖σ.1 ((g⁻¹).val i j)‖ ≤ ‖((g⁻¹).val.map σ.1)ᴴ j‖ := by
    have := norm_le_pi_norm (((g⁻¹).val.map σ.1)ᴴ j) i
    rwa [show ((g⁻¹).val.map σ.1)ᴴ j i = star (σ.1 ((g⁻¹).val i j)) from rfl, norm_star] at this
  have h5 := Complex.re_le_norm (star (star (((g⁻¹).val.map σ.1)ᴴ j)) ⬝ᵥ (hm (x₀ σ))⁻¹ *ᵥ
    star (((g⁻¹).val.map σ.1)ᴴ j))
  rw [norm_mul, norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr.le), ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  calc c * ‖σ.1 ((g⁻¹).val i j)‖ ^ 2 ≤ c * ‖((g⁻¹).val.map σ.1)ᴴ j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h4 2) c0
    _ ≤ _ := h3.trans h5

theorem norm_hermitianMatrix_entry_le (y : Fin N → Fin N → ℝ) (c d : Fin N) : ‖hm y c d‖ ≤ 2 * ‖y‖ := by
  have h1 : |y c d| ≤ ‖y‖ := by
    have := (norm_le_pi_norm (y c) d).trans (norm_le_pi_norm y c); rwa [Real.norm_eq_abs] at this
  have h2 : |y d c| ≤ ‖y‖ := by
    have := (norm_le_pi_norm (y d) c).trans (norm_le_pi_norm y d); rwa [Real.norm_eq_abs] at this
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  have b1 : |(y c d + y d c) / 2| ≤ ‖y‖ := abs_le.2 ⟨by linarith, by linarith⟩
  have b2 : |(y c d - y d c) / 2| ≤ ‖y‖ := abs_le.2 ⟨by linarith, by linarith⟩
  simp only [hm, Matrix.of_apply]
  calc _ ≤ ‖((((y c d + y d c) / 2 : ℝ)) : ℂ)‖ + ‖I * (((y c d - y d c) / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = |(y c d + y d c) / 2| + |(y c d - y d c) / 2| := by
        rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ _ := by linarith

theorem act_norm (h : GL (Fin N) K) {b : ℝ} (b0 : 0 ≤ b) (hb : ∀ σ : X.Φ, ∀ i j, ‖σ.1 (h.val i j)‖ ^ 2 ≤ b)
    (y : X.H) : ‖X.act h y‖ ≤ 4 * N ^ 2 * b * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun e => ?_
  have hE : ‖(h.val.map σ.1 * hm (y σ) * (h.val.map σ.1)ᴴ) a e‖ ≤ 2 * N ^ 2 * b * ‖y‖ := by
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    calc _ ≤ ∑ d, ∑ c, ‖h.val.map σ.1 a c * hm (y σ) c d * star (h.val.map σ.1 e d)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => norm_sum_le _ _)
      _ ≤ ∑ _d : Fin N, ∑ _c : Fin N, b * (2 * ‖y‖) := Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun c _ => by
          rw [norm_mul, norm_mul, norm_star]
          have hy := norm_hermitianMatrix_entry_le (y σ) c d
          have hyy : ‖y σ‖ ≤ ‖y‖ := norm_le_pi_norm y σ
          have p1 : ‖h.val.map σ.1 a c‖ ^ 2 ≤ b := hb σ a c
          have p2 : ‖h.val.map σ.1 e d‖ ^ 2 ≤ b := hb σ e d
          have hp : ‖h.val.map σ.1 a c‖ * ‖h.val.map σ.1 e d‖ ≤ b := by
            nlinarith [sq_nonneg (‖h.val.map σ.1 a c‖ - ‖h.val.map σ.1 e d‖)]
          calc ‖h.val.map σ.1 a c‖ * ‖hm (y σ) c d‖ * ‖h.val.map σ.1 e d‖ =
              (‖h.val.map σ.1 a c‖ * ‖h.val.map σ.1 e d‖) * ‖hm (y σ) c d‖ := by ring
            _ ≤ b * (2 * ‖y‖) := mul_le_mul hp (hy.trans (by linarith)) (norm_nonneg _) b0
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hr : X.act h y σ a e = ((h.val.map σ.1 * hm (y σ) * (h.val.map σ.1)ᴴ) a e).re +
      ((h.val.map σ.1 * hm (y σ) * (h.val.map σ.1)ᴴ) a e).im := rfl
  rw [hr, Real.norm_eq_abs]
  have q1 := abs_re_le_norm ((h.val.map σ.1 * hm (y σ) * (h.val.map σ.1)ᴴ) a e)
  have q2 := abs_im_le_norm ((h.val.map σ.1 * hm (y σ) * (h.val.map σ.1)ᴴ) a e)
  have q3 := abs_add_le ((h.val.map σ.1 * hm (y σ) * (h.val.map σ.1)ᴴ) a e).re
    ((h.val.map σ.1 * hm (y σ) * (h.val.map σ.1)ᴴ) a e).im
  linarith

theorem act_smul (h : GL (Fin N) K) (r : ℝ) (y : X.H) : X.act h (r • y) = r • X.act h y :=
  (ArtinGaloisProofs.z6quo.coneActionLinear₂ X h).map_smul r y

def ScaledInverseActionEquiv (g : GL (Fin N) K) (r : ℝ) (hr : 0 < r) : X.H ≃L[ℝ] X.H :=
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofLinear (r⁻¹ • ArtinGaloisProofs.z6quo.coneActionLinear₂ X g⁻¹) (r • ArtinGaloisProofs.z6quo.coneActionLinear₂ X g)
    (LinearMap.ext fun y => by
      show r⁻¹ • X.act g⁻¹ (r • X.act g y) = y
      rw [act_smul, ← ArtinGaloisProofs.z6quo.act_mul, inv_mul_cancel, ArtinGaloisProofs.z6quo.act_one, smul_smul, inv_mul_cancel₀ hr.ne',
        one_smul])
    (LinearMap.ext fun y => by
      show r • X.act g (r⁻¹ • X.act g⁻¹ y) = y
      rw [act_smul, ← ArtinGaloisProofs.z6quo.act_mul, mul_inv_cancel, ArtinGaloisProofs.z6quo.act_one, smul_smul, mul_inv_cancel₀ hr.ne',
        one_smul]))

theorem Lq_apply (g : GL (Fin N) K) (r : ℝ) (hr : 0 < r) (y : X.H) : ScaledInverseActionEquiv X g r hr y = r⁻¹ • X.act g⁻¹ y := rfl

theorem Lq_norm (g : GL (Fin N) K) {r : ℝ} (hr : 0 < r) {b : ℝ} (b0 : 0 ≤ b)
    (hb : ∀ σ : X.Φ, ∀ i j, ‖σ.1 ((g⁻¹).val i j)‖ ^ 2 ≤ b) :
    ‖((ScaledInverseActionEquiv X g r hr : X.H ≃L[ℝ] X.H) : X.H →L[ℝ] X.H)‖ ≤ 4 * N ^ 2 * (b / r) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [ContinuousLinearEquiv.coe_coe, Lq_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  have := act_norm X g⁻¹ b0 hb y
  calc r⁻¹ * ‖X.act g⁻¹ y‖ ≤ r⁻¹ * (4 * N ^ 2 * b * ‖y‖) := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hr.le)
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem sz_inv (x : X.H) (σ : X.Φ) (i j : Fin N) : ‖(hm (x σ))⁻¹ i j‖ ≤ X.sz x := by
  unfold Setup.sz
  have h1 := Finset.single_le_sum (f := fun j => ‖(hm (x σ))⁻¹ i j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ j)
  have h2 := Finset.single_le_sum (f := fun i => ∑ j, ‖(hm (x σ))⁻¹ i j‖)
    (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have h3 := Finset.single_le_sum (f := fun σ => ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖)
    (fun σ _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ σ)
  have := norm_nonneg x
  beta_reduce at h1 h2 h3
  linarith

theorem sz_ge (x : X.H) : 1 ≤ X.sz x ∧ ‖x‖ ≤ X.sz x := by
  unfold Setup.sz
  have h : 0 ≤ ∑ σ, ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖ :=
    Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have := norm_nonneg x
  constructor <;> linarith

theorem sz_cont {x : X.H} (hx : x ∈ X.cone) : ContinuousAt X.sz x := by
  have hinv : ∀ σ : X.Φ, ContinuousAt (fun y : X.H => (hm (y σ))⁻¹) x := fun σ => by
    have hd : (hm (x σ)).det ≠ 0 := (hx σ).det_pos.ne'
    have h1 : ContinuousAt Ring.inverse (hm (x σ)).det := NormedRing.inverse_continuousAt (Units.mk0 _ hd)
    exact ContinuousAt.comp (f := fun y : X.H => hm (y σ)) (continuousAt_matrix_inv _ h1) (ArtinGaloisProofs.StabilizerFiniteness.hm_continuous₂.comp (continuous_apply σ : Continuous fun y : X.H => y σ)).continuousAt
  unfold Setup.sz
  refine (continuousAt_const.add continuous_norm.continuousAt).add ?_
  refine tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact (((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp (hinv σ))).norm :)

end ArtinGaloisProofs.z6eta
