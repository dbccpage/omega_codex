import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Kuznetsov.WhittakerNonvanishing

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear Fix IsLocalWhittakerFunction Eq1At cv)
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.Arcs (Bump zInf intAt muAt FarRight)
open Grand.Jacquet (RealMat realMat)
namespace MainTerm
variable {n r : ℕ}

theorem act_map {H H' : Type} [Group H'] (j : H → H') (μ : H →₀ ℂ) (f : H' → ℂ) (g : H') :
    act (μ.mapDomain j) f g = μ.sum fun y c => c * f (g * j y) :=
  Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
theorem comm_jFin {v : Pl ℚ} {g : G ℚ n} (h : IsTrivialOff ∅ g) (x : AdicGeneralLinear v n) : Commute g (finitePlaceEmbedding v x) := by
  have C := adelicAnalysis_aux_three_holds ℚ n
  refine C.ext _ _ (by rw [map_mul, map_mul, (C.jF v x).1, mul_one, one_mul]) fun u => ?_
  rw [map_mul, map_mul, h u (Set.notMem_empty u), mul_one, one_mul]
theorem op_smul {Ω L} {T : Fn n → Fn n} (h : OperatorProperties Ω L T) (c : ℂ) {f : Fn n} (hf : Bc f) : T (c • f) = c • T f := by
  simpa using h.sum Unit {()} (fun _ => c) (fun _ => f) fun _ _ => hf
theorem loc_actAt (H : HilbertSpaceProperties n) {v : Pl ℚ} (μ : AdicGeneralLinear v n →₀ ℂ) {f : Fn n} (hf : Bc f) (g : G ℚ n) : loc v (actAt v μ f) g = act μ (loc v f g) := by
  funext x
  show whittakerFunction (act (μ.mapDomain (finitePlaceEmbedding v)) f) (g * finitePlaceEmbedding v x) = μ.sum fun y c => c * whittakerFunction f (g * finitePlaceEmbedding v (x * y))
  rw [(H.op _ _ _ (H.opAct _)).whittakerFunctionComm f hf, act_map]
  simp only [map_mul, mul_assoc]
theorem op_actAt (H : HilbertSpaceProperties n) {L} {T : Fn n → Fn n} (h : OperatorProperties {g | IsTrivialOff ∅ g} L T) {v : Pl ℚ} (μ : AdicGeneralLinear v n →₀ ℂ) {f : Fn n} (hf : Bc f) :
    T (actAt v μ f) = actAt v μ (T f) := by
  refine h.comm _ _ _ (H.opAct (μ.mapDomain (finitePlaceEmbedding v))) (fun x hx y hy => ?_) f hf
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finset.mem_coe.1 hy))
  exact comm_jFin hx z
theorem op_sph {L} {T : Fn n → Fn n} (h : OperatorProperties {g | IsTrivialOff ∅ g} L T) {v : Pl ℚ} {f : Fn n} (hf : Sph v f) : Sph v (T f) := fun x hx g => by
  rw [h.right _ (fun y hy => comm_jFin hy x) f g]
  congr 1
  exact funext (hf x hx)
theorem zetaIntegral_smul_of_isBoundedContinuous (S : Finset (Pl ℚ)) (K : Cut r) (c : Coef) {f : Fn (r + 1)} (hf : Bc f) (a s : ℂ) : zI S K c (a • f) s = a * zI S K c f s := by
  unfold zI zeta
  rw [whittakerFunction_smul_of_isBoundedContinuous hf, ← integral_const_mul]
  congr 1; funext h
  simp only [Pi.smul_apply, smul_eq_mul]; ring
theorem whittakerFunction_zero₂ : whittakerFunction (0 : Fn n) = 0 := by
  simpa using whittakerFunction_smul_of_isBoundedContinuous (f := (0 : Fn n)) ⟨continuous_zero, 0, fun _ => by simp⟩ 0
theorem differentiable_residueCardNegPow (v : Pl ℚ) : Differentiable ℂ (qs v) := by
  have : (q v : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith [(numberFieldPlaces_residueCard_holds ℚ).1 v])
  exact differentiable_id.neg.const_cpow (Or.inl this)
theorem low {Z : ℂ → ℂ} (hZ : Continuous Z) (h1 : Z 1 ≠ 0) : ∀ᶠ j : ℕ in atTop, ∀ s ∈ Set.Ioc (1 : ℝ) (1 + Real.exp (-j)), Real.exp (-j) ≤ ‖Z s‖ := by
  have p : 0 < ‖Z 1‖ / 2 := half_pos (norm_pos_iff.2 h1)
  have c : Continuous fun s : ℝ => ‖Z s‖ := (hZ.comp continuous_ofReal).norm
  have e : ∀ᶠ s : ℝ in 𝓝 1, ‖Z 1‖ / 2 ≤ ‖Z s‖ := c.continuousAt.eventually_const_le (by simp only [ofReal_one]; linarith)
  obtain ⟨δ, d, hδ⟩ := Metric.eventually_nhds_iff.1 e
  have t : Tendsto (fun j : ℕ => Real.exp (-j)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually_lt_const d, t.eventually_lt_const p] with j a b s hs
  refine b.le.trans (hδ ?_)
  rw [Real.dist_eq, abs_of_pos (by linarith [hs.1])]
  linarith [hs.2]
theorem vol_low (hl : St_local) (v : Pl ℚ) (n : ℕ) : ∃ C : ℕ, ∀ j : ℕ, Real.exp (-(C * j)) ≤ vol (lastColumnCongruence v n (2 * j)) := by
  obtain ⟨C, hC⟩ := exists_nat_ge (q v ^ (n * n * 2))
  refine ⟨C, fun j => ?_⟩
  have h := (hl.grp v n (2 * j) (lastColumnCongruence v n (2 * j)) (by simp)).2.2.2
  have q0 : 0 ≤ q v := by linarith [(numberFieldPlaces_residueCard_holds ℚ).1 v]
  have v0 : 0 ≤ vol (lastColumnCongruence v n (2 * j)) := measureReal_nonneg
  have e : q v ^ (n * n * (2 * j)) ≤ Real.exp (C * j) := by
    rw [← mul_assoc, pow_mul, mul_comm (C : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (pow_nonneg q0 _) (by linarith [Real.add_one_le_exp (C : ℝ)]) j
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_left e v0)
end MainTerm
open MainTerm

theorem s_main (hl : St_local) (hh : HilbertPeterssonConvolutionStatement) (hc : St_class) (ho : St_only) (hk : St_hecke) (hp : St_component) (hz : St_nonzero) : St_main := by
  intro r hr S c P f π circ seed sees w hw ne ε hε
  have H := hh (r + 1) (by omega)
  have A := (hc (r + 1) (by omega)).1 π
  have card : (π.sat w).card = r + 1 := by
    obtain ⟨φ, h1, h2, h3⟩ := sees
    refine (π.sph w φ ?_ h1 (h2 w hw)).1
    rintro rfl
    simp [whittakerFunction_zero₂] at h3
  obtain ⟨ν, C, nor, hT⟩ := hk r hr w (π.sat w) c card (A.unit w).1 (fun i => circ i w hw) ne
  obtain ⟨β₀, φ₀, n₀, z₀, has₀, sph₀, hm⟩ := hp r hr S P f π seed sees w hw ν nor ε hε
  obtain ⟨β, bump, nar, op, lim⟩ := H.existsApproximateIdentity
  have b₀ : Bc φ₀ := has₀.toBc
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 z₀
  obtain ⟨i, n₁, hi⟩ := ((nar ε hε).and ((lim φ₀ b₀.cont g₀).eventually_ne hg₀)).exists
  have O := H.op _ _ _ (op i)
  set ψ := sm (β i) φ₀ with hψ
  have z₁ : ψ ≠ 0 := Function.ne_iff.2 ⟨g₀, hi⟩
  have has₁ : π.Has ψ := (A.keep φ₀ has₀).2.2.1 _ _ (bump i)
  have b₁ : Bc ψ := has₁.toBc
  have sph₁ : SphOff S ψ := fun v hv => op_sph O (sph₀ v hv)
  obtain ⟨K, hK⟩ := hz r hr S π ψ z₁ has₁ sph₁
  have dZ := (ho r hr S K ψ has₁.toAu).1
  obtain ⟨C₂, hv⟩ := vol_low hl w (r + 1)
  obtain ⟨m₀, hm⟩ := eventually_atTop.1 hm
  obtain ⟨V, hV⟩ := A.sub
  have kA : ∀ (μ : AdicGeneralLinear w r →₀ ℂ) φ, π.Has φ → π.Has (blockAction w μ φ) := fun μ φ h => (A.keep φ h).2.1 _
  have kS : ∀ (a : ℂ) φ, π.Has φ → π.Has (a • φ) := fun a φ h => (hV _).1 (V.smul_mem a ((hV _).2 h))
  refine ⟨β₀, β i, K, C + C₂ + 1, n₀, n₁, ?_⟩
  filter_upwards [hT, low dZ.continuous hK, eventually_ge_atTop m₀] with j ⟨T, Q, sh, ms, co, lo⟩ lz hj
  have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have c1 : (0 : ℝ) ≤ C * j := by positivity
  have c2 : (0 : ℝ) ≤ C₂ * j := by positivity
  have ec : ((C + C₂ + 1 : ℕ) : ℝ) * j = C * j + C₂ * j + j := by push_cast; ring
  refine ⟨T, sh, ms.trans (Real.exp_le_exp.2 (by rw [ec]; linarith)), fun φ dec => ?_⟩
  set a : ℝ := vol (lastColumnCongruence w (r + 1) (2 * j)) with ha
  have h1 := kA ν φ₀ has₀
  have e : sm (β i) (blockAction w T (φ π)) = (a : ℂ) • blockAction w T (blockAction w ν ψ) := by
    rw [hm (2 * j) (by omega) φ dec]
    have e1 : sm (β i) (blockAction w ν φ₀) = blockAction w ν ψ := op_actAt H O _ b₀
    have e2 : sm (β i) (blockAction w T ((a : ℂ) • blockAction w ν φ₀)) = blockAction w T (sm (β i) ((a : ℂ) • blockAction w ν φ₀)) := op_actAt H O _ (kS _ _ h1).toBc
    rw [e2, op_smul O _ h1.toBc, e1]
    exact op_smul (H.op _ _ _ (H.opAct _)) _ (kA ν ψ has₁).toBc
  have hX := kA T _ (kA ν ψ has₁)
  have sum := (ho r hr S K _ hX.toAu).2 c (fun i v hv => (circ i v hv).le) w hw (fun e => Q.coeff e • ψ) fun e =>
    ⟨(kS _ _ has₁).toAu, fun x hx g => congrArg (Q.coeff e * ·) (sph₁ w hw _ (blockEmbedding_mem_maximalCompact₄ hx) g), fun g hg => by
      have e1 : loc w (blockAction w T (blockAction w ν ψ)) g = actUp T (loc w (blockAction w ν ψ) g) := loc_actAt H _ (kA ν ψ has₁).toBc g
      have e2 : loc w (blockAction w ν ψ) g = actUp ν (loc w ψ g) := loc_actAt H _ b₁ g
      rw [e1, e2, co _ ((hl.wh w r ψ g has₁.toAu hg).2 _ (π.sph w ψ z₁ has₁ (sph₁ w hw))), whittakerFunction_smul_of_isBoundedContinuous b₁]
      simp [loc]⟩
  refine ⟨fun s => a * (Q.eval (qs w s) * zI S K 0 ψ s), ⟨?_, r + 2, fun s hs => ?_⟩, fun s hs => ?_⟩
  · exact (((Q.differentiable.comp (differentiable_residueCardNegPow w)).mul dZ).const_mul _).differentiableOn
  · show (a : ℂ) * (Q.eval (qs w s) * zI S K 0 ψ s) = zI S K (only w c) (sm (β i) (blockAction w T (φ π))) s
    have s1 : HasSum (fun b : ℕ => qs w s ^ b * zI S K 0 (Q.coeff b • ψ) s) (zI S K (only w c) (blockAction w T (blockAction w ν ψ)) s) := sum s hs.le
    have s2 : HasSum (fun b : ℕ => qs w s ^ b * zI S K 0 (Q.coeff b • ψ) s) (∑ b ∈ Q.support, qs w s ^ b * zI S K 0 (Q.coeff b • ψ) s) :=
      hasSum_sum_of_ne_finset_zero fun b hb => by rw [zetaIntegral_smul_of_isBoundedContinuous _ _ _ b₁, Polynomial.notMem_support_iff.1 hb, zero_mul, mul_zero]
    rw [e, zetaIntegral_smul_of_isBoundedContinuous _ _ _ hX.toBc, s1.unique s2, Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_mul]
    refine congrArg ((a : ℂ) * ·) (Finset.sum_congr rfl fun b _ => ?_)
    rw [zetaIntegral_smul_of_isBoundedContinuous _ _ _ b₁]
    ring
  · rw [ec] at hs ⊢
    have l1 := lo s ⟨hs.1, hs.2.trans (by linarith [Real.exp_le_exp.2 (show -(C * j + C₂ * j + j : ℝ) ≤ -(C * j) by linarith)])⟩
    have l2 := lz s ⟨hs.1, hs.2.trans (by linarith [Real.exp_le_exp.2 (show -(C * j + C₂ * j + j : ℝ) ≤ -j by linarith)])⟩
    have l3 : Real.exp (-(C₂ * j)) ≤ ‖(a : ℂ)‖ := (hv j).trans (by rw [norm_real]; exact le_abs_self _)
    rw [show -(C * j + C₂ * j + j : ℝ) = -(C₂ * j) + (-(C * j) + -j) by ring, Real.exp_add, Real.exp_add]
    show _ ≤ ‖(a : ℂ) * (Q.eval (qs w s) * zI S K 0 ψ s)‖
    rw [norm_mul, norm_mul]
    gcongr

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
