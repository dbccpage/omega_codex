import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Voronoi.GaussSumLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.FinitePlaceBound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.AdelicHeights
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalEulerFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.FunctionalEquationQuadraticForms

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Gauss
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Matrix Filter Topology Grand.Cusp GeneralLinearForms.Arcs GeneralLinearForms.Arcs.FinitePlaceFourierBounds
open MeasureTheory hiding integral
open Grand.Edge (Mat)
open scoped Classical ENNReal ComplexConjugate Pointwise
variable {E : Type} [Field E] [NumberField E] {r : ℕ} {v : Place E} {α : Place E → Fin r → ℂ} {β : Multiset ℂ} {g : ℂ → ℂ}

theorem g_le (L : IsLocal v α β g) {X X' : ℂ} {u : ℝ} (hu : 2 ≤ u) (hX : ‖X‖ = (pnorm v : ℝ) ^ u) (hX' : ‖X'‖ = (pnorm v : ℝ) ^ u) :
    ‖g X‖ ≤ Real.exp (3 * r) * ‖g X'‖ := by
  have q := two_le v
  have q0 := pnorm_pos v
  have p0 : 0 < ‖X‖ := by rw [hX]; positivity
  have p1 : 0 < ‖X'‖ := by rw [hX']; positivity
  obtain ⟨c, δ, hc, hg⟩ := L.shape
  have t1 : ((pnorm v : ℝ) ^ 2)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos (by nlinarith)
  have low := le_pol _ _ _ le_rfl fun z hz => (small L.roots.2 hu hX' z hz).trans t1
  have up := pol_le _ _ _ fun z hz => (small L.roots.2 hu hX z hz).trans t1
  have cd : (β.card : ℝ) ≤ r := by exact_mod_cast L.roots.1
  have c0 : (0 : ℝ) ≤ β.card := by positivity
  rw [Multiset.card_map] at low up
  rw [hg _ (norm_pos_iff.1 p0), hg _ (norm_pos_iff.1 p1), norm_mul, norm_mul, norm_mul, norm_mul, norm_zpow, norm_zpow, hX, hX', mul_left_comm (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ Real.exp (β.card * (1 / 2)) * 1 := by rw [mul_one]; exact up
    _ ≤ Real.exp (β.card * (1 / 2)) * _ := mul_le_mul_of_nonneg_left low (by positivity)
    _ ≤ _ := by rw [← mul_assoc, ← Real.exp_add]; gcongr; linarith

theorem yl_eq_pol_smul_zl (L : IsLocal v α β g) {Ψ : Mv r v → ℂ} (hΨ : IsStep Ψ) {f} (hf : InClass α f) {X : ℂ} (h0 : X ≠ 0) (h1 : ‖X‖ ≤ (pnorm v : ℝ) ^ (-(r : ℝ))) :
    yl β Ψ X f = pol β X • zl 1 Ψ X f := by
  have q0 := pnorm_pos v
  have hY : IsLocalZetaExpansion β Ψ f (Classical.epsilon (IsLocalZetaExpansion β Ψ f)) := Classical.epsilon_spec ((L.poly _ f hΨ hf).imp fun _ h => h.1)
  refine (hY X h0 ?_).symm
  rw [Real.rpow_neg q0.le, Real.rpow_natCast] at h1
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))

theorem pol_near (L : IsLocal v α β g) {X : ℂ} (h1 : ‖X‖ ≤ (pnorm v : ℝ) ^ (-(r : ℝ))) : ‖pol β X‖ ≤ Real.exp (β.card * pnorm v) := by
  have q := two_le v
  refine pol_le _ _ _ fun z hz => ?_
  have h2 : ‖z‖ ≤ pnorm v := by have := L.roots.2 z hz; nlinarith [norm_nonneg z]
  have h3 : ‖X‖ ≤ 1 := h1.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simp))
  rw [norm_mul]; nlinarith [norm_nonneg z, norm_nonneg X]

theorem exists_yl_eq_polynomial_sum (hr : 1 ≤ r) (L : IsLocal v α β g) (ξ : Mat r r E) : ∃ (s : Finset ℤ) (Y : ℤ → GL (Fin r) (Loc v) → ℂ), (∀ e, IsStep (Y e)) ∧
    ∀ f X x₀, InClass α f → yl β (truncatedLocalMatrixCharacter v ξ) X f x₀ = ∑ e ∈ s, X ^ e.toNat * intAt fun x => Y e x * f (x₀ * matrixAt v x) := by
  obtain ⟨Y, h1, h2⟩ := L.kernel _ (isStep_localMatrixCharacter ξ)
  refine ⟨Y.support, Y, h1, fun f X x₀ hf => ?_⟩
  have q0 := pnorm_pos v
  obtain ⟨A, hA⟩ := hf.1.choose_spec.bounded
  have := neg_coeff Y.support (fun e => intAt fun x => Y e x * f (x₀ * matrixAt v x)) ((pnorm v : ℝ) ^ (-(r : ℝ))) (Real.exp (β.card * pnorm v) * (2 ^ r * A))
    (by positivity) fun X h0 h1 => by
      have e := h2 f X x₀ hf
      rw [Finsupp.sum] at e
      rw [← e, yl_eq_pol_smul_zl L (isStep_localMatrixCharacter ξ) hf h0 h1, Pi.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul (pol_near L h1) (near s_ht s_haar hr ξ X f A hA h1 x₀) (norm_nonneg _) (by positivity)
  rw [h2 f X x₀ hf, Finsupp.sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rcases lt_or_ge e 0 with h | h
  · rw [this e he h, mul_zero, mul_zero]
  · rw [← zpow_natCast, Int.toNat_of_nonneg h]

def dk (Φ : Mv r v → ℂ) (X : ℂ) (x : GL (Fin r) (Loc v)) : ℂ := Φ (of.symm x.1) * X ^ ordAt x.1.det * (‖x.1.det‖ ^ (((r : ℝ) - 1) / 2) : ℝ)

theorem localZeta_neg_one_eq (Φ : Mv r v → ℂ) (X : ℂ) (f : GA r E → ℂ) : zl (-1) Φ X f = fun x₀ => intAt fun x => dk Φ X x⁻¹ * f (x₀ * matrixAt v x) := by
  funext x₀
  rw [zl, LocalHaarMeasure.int, LocalHaarMeasure.int, ← integral_inv_eq_self]
  simp only [dk, _root_.zpow_neg_one, inv_inv]

theorem norm_detKernel (Φ : Mv r v → ℂ) (X : ℂ) (x) : (‖dk Φ X x‖ : ℂ) = dk (fun x => ‖Φ x‖) ‖X‖ x := by
  rw [dk, dk, norm_mul, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  push_cast; rfl

theorem far_norm {X : ℂ} {u : ℝ} (hX : ‖X‖ = (pnorm v : ℝ) ^ u) : ‖(pnorm v * X)⁻¹‖ = (pnorm v : ℝ) ^ (-(u + 1)) := by
  have q0 := pnorm_pos v
  rw [norm_inv, norm_mul, Complex.norm_natCast, hX, Real.rpow_neg q0.le (u + 1), Real.rpow_add q0, Real.rpow_one, mul_comm]

theorem far_le {X : ℂ} {u : ℝ} (hu : r ≤ u) (hX : ‖X‖ = (pnorm v : ℝ) ^ u) : (pnorm v : ℝ) ^ r ≤ ‖X‖ := by
  rw [hX, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (one_lt_pnorm' v).le hu

theorem integrable_detKernel_fourier [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties E] (hr : 1 ≤ r) {Ψ : Mv r v → ℂ} (hΨ : IsStep Ψ) {X : ℂ} {w : ℝ} (hw : r ≤ w) (hX : ‖X‖ = (pnorm v : ℝ) ^ (-w)) :
    Integrable (dk (ft Ψ) X) (muAt r v) := by
  have q0 := pnorm_pos v
  refine LocalZetaIntegralTheory.int_zeta s_haar hr (LocalZetaIntegralTheory.isStep_fourier_and_biinvariant hΨ).1 (norm_pos_iff.1 (by rw [hX]; positivity)) ?_
  rw [hX, ← Real.rpow_natCast, ← Real.rpow_add q0]
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_lt_pnorm' v).le (by linarith)

def rk (b y : Fin r → Loc v) : Mat r r E := of fun i j => adeleAt v (y i * b j)

theorem localMatrixCharacter_rk_eq_ite (b y : Fin r → Loc v) (x : GL (Fin r) (Loc v)) :
    truncatedLocalMatrixCharacter v (rk b y) (of.symm x.1) = if ∀ i j, ‖x.1 i j‖ ≤ 1 then localAdditiveCharacter₂ 1 v (b ᵥ* x.1 ⬝ᵥ y) else 0 := by
  refine if_congr LocalHaarMeasure.norm_iff ?_ rfl
  rw [psi_eq]
  congr 1
  simp only [trace, Matrix.diag, mul_apply, rk, map_apply, of_apply, ev_adeleAt, dotProduct, vecMul, Finset.sum_mul, Equiv.apply_symm_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem mass_le (sd : SelfDual (localAdditiveCharacter₂ (1 : E) v)) {b y : Fin r → Loc v} {T w : ℝ} (hT : 1 ≤ T) (hb : ‖b‖ ≤ 1) (hy : ‖y‖ ≤ T) {X : ℂ} (hw : r + 1 ≤ w)
    (hX : ‖X‖ = (pnorm v : ℝ) ^ (-w)) : ∫ x, ‖dk (ft (truncatedLocalMatrixCharacter v (rk b y))) X x‖ ∂muAt r v ≤ 2 ^ r * T ^ (w - (r + 1) / 2) := by
  have r0 : (0 : ℝ) ≤ r := by positivity
  have := zl_le_mul_volume_closedBall s_haar 1 (fun x => ‖ft (truncatedLocalMatrixCharacter v (rk b y)) x‖) ‖X‖ 1 1 0 (T ^ (w - (r + 1) / 2)) 1 (fun i j => y i * b j) (fun _ => by simp) le_rfl (by positivity)
    (fun x => by simpa using norm_fourier_localMatrixCharacter_le_one _ x) (fun x hx => .inr <| by
      have s (i j) : ‖x.1 i j - y i * b j‖ ≤ 1 := by
        have := (sd _).1 fun u hu => waveAt_eq_one_of_fourier_ne_zero _ _ (by simpa using hx) i j u hu
        simpa [rk, norm_sub_rev] using this
      refine ⟨LocalHaarMeasure.norm_iff.2 s, ?_⟩
      have p := norm_pos_iff.2 (det_ne x)
      have d := det_le (x.1 - vecMulVec y b) y b hT s hy hb
      rw [sub_add_cancel] at d
      rw [norm_zpow_ord (det_ne x) (w := w) (by simpa using hX), ← Real.rpow_add p, show w + ((r : ℝ) - 1) / 2 = w - (r + 1) / 2 + r by ring,
        Real.rpow_add p, Real.rpow_natCast]
      gcongr
      linarith) 1
  have e : zl 1 (fun x => (‖ft (truncatedLocalMatrixCharacter v (rk b y)) x‖ : ℂ)) ‖X‖ (1 : GA r E → ℂ) 1 = (∫ x, ‖dk (ft (truncatedLocalMatrixCharacter v (rk b y))) X x‖ ∂muAt r v : ℝ) := by
    rw [zl, LocalHaarMeasure.int, ← integral_complex_ofReal]
    simp only [norm_detKernel, Pi.one_apply, mul_one]
    rfl
  rw [e, Complex.norm_real, Measure.real, vol_ball] at this
  simpa using (le_abs_self _).trans this

theorem low [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties E] (hr : 1 ≤ r) {U : Set (GL (Fin r) (Loc v))} (uc : IsCompact U) (uo : IsOpen U) (uk : U ⊆ maximalCompact r v) (u1 : 1 ∈ U) {u : ℝ}
    (hu : r + 2 ≤ u) : ∃ c > (0 : ℝ), ∀ (α : Place E → Fin r → ℂ) β g (X : ℂ) f, IsLocal v α β g → InClass α f → f ≠ 0 → (∀ k ∈ U, ∀ x, f (x * matrixAt v k) = f x) →
      ‖X‖ = (pnorm v : ℝ) ^ u → c ≤ ‖g X‖ := by
  have q := two_le v
  have q0 := pnorm_pos v
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  let j := fun x : GL (Fin r) (Loc v) => (of.symm x.1 : Mv r v)
  have hj : IsOpenEmbedding j := LocalHaarMeasure.openEmb
  let Ψ : Mv r v → ℂ := (j '' U).indicator 1
  have ic := uc.image hj.continuous
  have hΨ : IsStep Ψ := ⟨(LocallyConstant.charFn ℂ ⟨ic.isClosed, hj.isOpenMap _ uo⟩).isLocallyConstant,
    .intro ic fun x hx => Set.indicator_of_notMem hx _⟩
  have m0 : 0 < (muAt r v).real U := ENNReal.toReal_pos (uo.measure_ne_zero _ ⟨1, u1⟩) uc.measure_lt_top.ne
  let X₀ : ℂ := ((pnorm v : ℝ) ^ (-(u + 1)) : ℝ)
  have n0 : ‖X₀‖ = (pnorm v : ℝ) ^ (-(u + 1)) := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  let C : ℝ := ∫ x, ‖dk (ft Ψ) X₀ x‖ ∂muAt r v
  have C0 : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  refine ⟨(muAt r v).real U / (Real.exp r * Real.exp (3 * r) * (C + 1)), by positivity, fun α β g X f L hf f0 fx hX => ?_⟩
  obtain ⟨A', hA'⟩ := hf.1.choose_spec.bounded
  have bd : BddAbove (Set.range fun x => ‖f x‖) := ⟨A', Set.forall_mem_range.2 hA'⟩
  have hA (x) : ‖f x‖ ≤ ⨆ x, ‖f x‖ := le_ciSup bd x
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 f0
  have A0 := (norm_pos_iff.2 hx₁).trans_le (hA x₁)
  have z (Z : ℂ) (x₀) : zl 1 Ψ Z f x₀ = (muAt r v).real U * f x₀ := by
    rw [zl, LocalHaarMeasure.int, ← Complex.real_smul, ← integral_indicator_const _ uo.measurableSet]
    congr 1; funext x
    by_cases h : x ∈ U
    · have hd := (LocalHaarMeasure.mem_K.1 (uk h)).2
      rw [Set.indicator_of_mem h, show Ψ (of.symm x.1) = 1 from Set.indicator_of_mem (Set.mem_image_of_mem j h) _, MatrixEulerProduct.ord_unit hd, hd, zpow_one, fx x h]
      simp
    · rw [Set.indicator_of_notMem h, show Ψ (of.symm x.1) = 0 from Set.indicator_of_notMem (mt hj.injective.mem_set_image.1 h) _]
      simp
  have key (x₀) : (muAt r v).real U * ‖f x₀‖ ≤ Real.exp r * (Real.exp (3 * r) * ‖g X‖ * (C * ⨆ x, ‖f x‖)) := by
    have ey : ∀ Z, yl β Ψ Z f x₀ = ∑ e ∈ (Classical.epsilon (IsLocalZetaExpansion β Ψ f)).support, Z ^ e * Classical.epsilon (IsLocalZetaExpansion β Ψ f) e x₀ := fun Z => by simp [yl, Finsupp.sum]
    have nr (Z : ℂ) (h0 : Z ≠ 0) (h1 : ‖Z‖ ≤ (pnorm v : ℝ) ^ (-(r : ℝ))) : ‖yl β Ψ Z f x₀‖ = ‖pol β Z‖ * ((muAt r v).real U * ‖f x₀‖) := by
      rw [yl_eq_pol_smul_zl L hΨ hf h0 h1, Pi.smul_apply, smul_eq_mul, z, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg m0.le]
    have l1 : ‖X₀‖ ≤ (pnorm v : ℝ) ^ (-(r : ℝ)) := n0 ▸ Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have := max_laurent _ _ ((pnorm v : ℝ) ^ (-(r : ℝ))) (Real.exp (β.card * pnorm v) * ((muAt r v).real U * ‖f x₀‖)) ((pnorm v : ℝ) ^ u)
      (Real.exp (3 * r) * ‖g X‖ * (C * ⨆ x, ‖f x‖)) (by positivity) (by positivity)
      (fun Z h0 h1 => by rw [← ey, nr Z h0 h1]; exact mul_le_mul_of_nonneg_right (pol_near L h1) (by positivity))
      (fun Z h1 => by
        rw [← ey, L.equation _ f Z hΨ hf (far_le (by linarith) h1), Pi.smul_apply, smul_eq_mul, norm_mul, zl, LocalHaarMeasure.int]
        refine mul_le_mul (g_le L (by linarith) h1 hX) ?_ (norm_nonneg _) (by positivity)
        rw [← integral_mul_const]
        refine norm_integral_le_of_norm_le ((integrable_detKernel_fourier hr hΨ (by linarith) n0).norm.mul_const _) (.of_forall fun x => ?_)
        rw [norm_mul]
        refine mul_le_mul (le_of_eq ?_) (hA _) (norm_nonneg _) (norm_nonneg _)
        simp only [dk, norm_mul, norm_zpow, far_norm h1, n0])
      X₀ (l1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))
    rw [← ey, nr X₀ (norm_pos_iff.1 (by rw [n0]; positivity)) l1] at this
    have lo := le_pol β X₀ (1 / 2) le_rfl fun z hz => by
      have h2 : ‖z‖ ≤ pnorm v := by have := L.roots.2 z hz; nlinarith [norm_nonneg z]
      have h3 : ‖X₀‖ ≤ ((pnorm v : ℝ) ^ 2)⁻¹ := by
        rw [n0, ← Real.rpow_natCast, ← Real.rpow_neg q0.le]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      rw [norm_mul]
      calc _ ≤ (pnorm v : ℝ) * ((pnorm v : ℝ) ^ 2)⁻¹ := by gcongr
        _ = 1 / pnorm v := by field_simp
        _ ≤ _ := by gcongr
    have cd : (β.card : ℝ) ≤ r := by exact_mod_cast L.roots.1
    calc _ ≤ Real.exp (β.card * (2 * (1 / 2))) * ‖pol β X₀‖ * ((muAt r v).real U * ‖f x₀‖) := le_mul_of_one_le_left (by positivity) lo
      _ ≤ _ := by rw [mul_assoc]; gcongr; linarith
  have k2 : ⨆ x, ‖f x‖ ≤ _ := ciSup_le fun x => (le_div_iff₀' m0).2 (key x)
  rw [le_div_iff₀' m0] at k2
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right (k2.trans ?_) A0
  calc _ = ‖g X‖ * (Real.exp r * Real.exp (3 * r) * C) * ⨆ x, ‖f x‖ := by ring
    _ ≤ _ := by gcongr; linarith

theorem card_reps {Γ : Type} [Fintype Γ] {p : Γ → Fin r → Loc v} {t : Loc v} (ht : 1 ≤ ‖t‖) (le : ∀ a, ‖p a‖ ≤ 1) (sep : ∀ a b, ‖p a - p b‖ ≤ ‖t‖⁻¹ → a = b) :
    (Fintype.card Γ : ℝ) ≤ ‖t‖ ^ r := by
  have tp : 0 < ‖t‖ := by linarith
  have h := card_le (volume : Measure (Fin r → Loc v)) (inv_le_one_of_one_le₀ ht) le sep
  have e := volume_mul t⁻¹ (Metric.closedBall (0 : Loc v) 1)
  rw [volume_ball, mul_one, smul_closedBall' (inv_ne_zero (norm_pos_iff.1 tp)), smul_zero, mul_one, ← ofReal_norm, norm_inv] at e
  simp only [closedBall_pi _ zero_le_one, closedBall_pi _ (inv_pos.2 tp).le, volume_pi_pi, Pi.zero_apply, volume_ball, e, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, one_pow] at h
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one, inv_pow] at h
  exact (mul_inv_le_iff₀ (by positivity)).1 h |>.trans_eq (one_mul _)

theorem exists_norm (v : Place E) (e : ℕ) : ∃ t : Loc v, ‖t‖ = (pnorm v : ℝ) ^ e :=
  ⟨(algebraMap E _ (uniformiser v))⁻¹ ^ e, by rw [norm_pow, norm_inv, norm_uniformiser, inv_inv]⟩

theorem infinite_qpow_image_halfPlane (v : Place E) (σ : ℝ) : (placeNormNegPow v '' {s | σ ≤ s.re}).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => placeNormNegPow v (σ + n)) (fun m n h => ?_) fun n => ⟨_, by simp, rfl⟩
  have := congrArg norm h
  simp only [MatrixEulerProduct.norm_placeNormNegPow_eq_rpow] at this
  simpa using (Real.rpow_right_inj (pnorm_pos v) (one_lt_pnorm' v).ne').1 this

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Gauss
