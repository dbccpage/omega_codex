import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Mirabolic.HorosphereAdelicRows

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
namespace Horo
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top
variable {n r : ℕ}

theorem central_right {η : (Ad ℚ)ˣ →* ℂ} {F : Fn n} (h : Central η F) (z : (Ad ℚ)ˣ) (g w : G ℚ n) :
    F (g * (blockScalarDiagonal n z * w)) = η z * F (g * w) := by
  rw [← mul_assoc g, mul_scalarMatrix_comm₇ z g, mul_assoc, h.2]
theorem mean_central (H : HilbertSpaceProperties n) {η : (Ad ℚ)ˣ →* ℂ} {F : Fn n} (hF : Fa F) (h : Central η F) (z : (Ad ℚ)ˣ) :
    η z * ∫ g, F g ∂slabMeasure n = ∫ g, F g ∂slabMeasure n := by
  refine (integral_const_mul _ _).symm.trans (Eq.trans ?_ (H.right F hF (blockScalarDiagonal n z)))
  congr 1; funext g
  rw [mul_scalarMatrix_comm₇ z g, h.2]
theorem near_le {F : Fn n} {S : Finset (Pl ℚ)} {D : ℝ} {M : (Ad ℚ)ˣ} (hT : Tame S D F) (hlev : Lev Set.univ M F) {k : G ℚ n}
    (hk : Near Set.univ 0 M k) (a a' : GL (Fin n) (EE ℚ)) (g : G ℚ n) :
    ‖F (g * (jE a * jE a' * k)) - F g‖ ≤ D * (‖a.val - 1‖ + ‖a'.val - 1‖) := by
  have h1 := hT.lip (g * jE a) a'
  have h2 := hT.lip g a
  have h3 := norm_sub_le_norm_sub_add_norm_sub (F (g * jE a * jE a')) (F (g * jE a)) (F g)
  rw [← mul_assoc g, hlev k _ hk, ← mul_assoc g, mul_add]
  linarith
theorem one_le {M : (Ad ℚ)ˣ} (hM : IsModulus₂ Set.univ M) : 1 ≤ Real.exp (-ln M) := by
  have := hl.le M 1 ⟨by rw [hM.1]; exact norm_one_le, hM.2.1⟩
  rw [Real.log_one, mul_zero] at this
  exact Real.one_le_exp (neg_nonneg.2 this)

abbrev CoprimeIntegralIdeleOrders (M : (Ad ℚ)ˣ) : Type := {m : Pl ℚ →₀ ℤ // m ≠ 0 ∧ (∀ v, 0 ≤ m v) ∧ ∀ v, ‖pv v M.val‖ < 1 → m v = 0}
theorem IdelesOfOrders.small {d : (Pl ℚ →₀ ℤ) → (Ad ℚ)ˣ} (hd : IdelesOfOrders d) {σ : ℝ} (hσ : 1 < σ) : ∃ M, IsModulus₂ Set.univ M ∧
    Summable (fun j : CoprimeIntegralIdeleOrders M => Real.exp (σ * ln (d j.1))) ∧ ∑' j : CoprimeIntegralIdeleOrders M, Real.exp (σ * ln (d j.1)) ≤ 1 / 4 := by
  obtain ⟨f, hf, e⟩ : ∃ f : (Pl ℚ →₀ ℤ) → ℝ, Summable f ∧ ∀ m : Pl ℚ →₀ ℤ, (∀ v, 0 ≤ m v) → f m = Real.exp (σ * ln (d m)) := by
    refine ⟨_, finite_places_euler_sum_converges ℚ σ hσ 0, fun m h => (ite_eq_left h).trans ?_⟩
    rw [hd.logNorm_eq_neg_sum, mul_neg, neg_mul]
  obtain ⟨S, hS⟩ := tail f hf
  obtain ⟨M, h1, h2⟩ := hd.modulus S
  refine ⟨M, h1, (hf.comp_injective Subtype.val_injective).congr fun j => e j.1 j.2.2.1, ?_⟩
  refine (tsum_congr fun j : CoprimeIntegralIdeleOrders M => (e j.1 j.2.2.1).symm).trans_le ?_
  exact hS {m | m ≠ 0 ∧ (∀ v, 0 ≤ m v) ∧ ∀ v, ‖pv v M.val‖ < 1 → m v = 0} fun m hm => ⟨hm.1, fun v hv => hm.2.2 v (h2 v hv)⟩

theorem horo (hil : HilbertPeterssonConvolutionStatement) (mira : MirabolicUnfolding₂) (pois : St_poisson) : St_horo := by
  intro r hr S
  obtain ⟨hae, κ, hκ, hm⟩ := mira r hr
  obtain ⟨C, hC, hp⟩ := pois (r + 1) (by omega)
  have H := hil r hr
  have H' := hil (r + 1) (by omega)
  obtain ⟨δ, hδ, hδ', hexp⟩ := exps hC
  obtain ⟨d, hd⟩ := exists_ords
  have hσ : 1 < ((r + 1 : ℕ) : ℝ) * (1 - δ) := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    push_cast
    nlinarith
  obtain ⟨M₀, hM₀, hs, hs'⟩ := hd.small hσ
  have hV : 0 ≤ (slabMeasure r).real Set.univ := measureReal_nonneg
  have hV' : 0 ≤ (slabMeasure (r + 1)).real Set.univ := measureReal_nonneg
  have hκ' : 0 < κ⁻¹ := inv_pos.2 hκ
  obtain ⟨C', hC', hfin⟩ := final C hδ (K := (slabMeasure r).real Set.univ + κ⁻¹ * (slabMeasure (r + 1)).real Set.univ)
    (A := κ⁻¹ * (C * (2 * Real.exp (-ln M₀)) ^ C)) (A' := 3 * (r + 1) / 2 * (slabMeasure r).real Set.univ) (by positivity) (by positivity) (by positivity)
  refine ⟨κ⁻¹, hκ', C', hC', fun F η D hF hη hT T hT0 => ?_⟩
  obtain ⟨M, hM, hlev, hMD⟩ := hT.lvl
  have hM' : IsModulus₂ Set.univ M := ⟨hM.1, hM.2.1, fun v hv => absurd trivial hv⟩
  have hD : 1 ≤ D := (one_le hM').trans hMD
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  refine (exp_decay_of_contraction (fun u => ‖hor F u - ((κ⁻¹ : ℝ) : ℂ) * ∫ g, F g ∂slabMeasure (r + 1)‖) hδ.le (by positivity) (fun _ => norm_nonneg _)
    (fun u => ?_) (fun t ht B hB0 hB => ?_) T).trans (hfin D T hD hT0)
  · have := H'.fin
    have h1 : ‖∫ g, F g ∂slabMeasure (r + 1)‖ ≤ D * (slabMeasure (r + 1)).real Set.univ := norm_integral_le_of_norm_le_const (.of_forall hT.le)
    have h2 := norm_horosphereIntegral_le H hT.le u
    have h3 := mul_le_mul_of_nonneg_left h1 hκ'.le
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ'.le]
    linarith
  have he0 : 0 < Real.exp (-(δ * t)) := Real.exp_pos _
  have he1 : Real.exp (-(δ * t)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hδ.le ht))
  have hMM := ideleCondition_univ_mul hM' hM₀
  obtain ⟨b, b0, bs, bc, bk, b1, bt⟩ := hp (M * M₀) hMM (Real.exp (-(δ * t)) / 2) ⟨by linarith, by linarith⟩
  obtain ⟨bi, bl⟩ := bt t ht
  obtain ⟨m, mm, my, mi⟩ := hm F t hF.toAu
  have hΨ : Integrable (rowBump (M * M₀) b) (muP ℚ (Fin (r + 1))) := by
    by_contra h
    rw [integral_undef h] at b1
    exact zero_ne_one b1
  have p0 := bump_nonneg (M * M₀) b0
  have hx : Real.exp (-ln (M * M₀)) ≤ D * Real.exp (-ln M₀) := by
    rw [hl.mul, neg_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hMD (Real.exp_pos _).le
  have hP := div_le hκ (mi _ bc bk p0)
    ((eis_near H' hF hT.le bi).trans (mul_le_mul_of_nonneg_left (bl.trans (hexp _ _ t (Real.exp_pos _).le hx ht)) hD0))
  have hK : ∀ᵐ x ∂muP ℚ (Fin (r + 1)), ‖m x‖ ≤ D * (slabMeasure r).real Set.univ := by
    filter_upwards [hae] with x hx
    obtain ⟨g, rfl⟩ := hx
    rw [my]
    exact norm_horosphereIntegral_le H (fun _ => hT.le _) _
  refine le_trans (one_step (muP ℚ (Fin (r + 1))) (h := hor F t) (L := D * (3 * (r + 1) * (Real.exp (-(δ * t)) / 2)) * (slabMeasure r).real Set.univ)
    (B := B * Real.exp (-(δ * t))) (fun (j : CoprimeIntegralIdeleOrders M₀) x => rowBump (M * M₀) b (((d j.1)⁻¹).val • x))
    (fun j => Real.exp (-(δ * (((r + 1 : ℕ) : ℝ) * ln (d j.1))))) _ hΨ p0 b1 mm hK hP (by positivity) (mul_nonneg hB0 he0.le)
    (fun j => (scal _ _ hΨ).1) (fun j x => p0 (((d j.1)⁻¹).val • x)) (fun j => (Real.exp_pos _).le) (fun j => ?_) hs hs' ?_) (le_of_eq (by ring))
  · rw [(scal _ _ hΨ).2, b1, mul_one, ← Real.exp_add, logNorm_inv]
    congr 1; ring
  filter_upwards [hae] with x hx hne
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨o, o0, o1, o2, a, a', k, hk, ha, hl0, hrow⟩ := hd.dec hr hMM.2.1 (by linarith) bs g hne
  have e1 : m (lastRow₄ g) = η (d o) * hor (fun g' => F (g' * (jE a * jE a' * k))) (t + ((r + 1 : ℕ) : ℝ) * ln (d o)) := by
    rw [← hrow, my, logDet_scalar_mul, hl0, add_zero, ← horosphereIntegral_const_mul]
    congr 1; funext g'
    exact central_right hη _ _ _
  have e2 : ∀ u, ‖hor (fun g' => F (g' * (jE a * jE a' * k))) u - hor F u‖ ≤
      D * (3 * (r + 1) * (Real.exp (-(δ * t)) / 2)) * (slabMeasure r).real Set.univ := fun u => by
    rw [← horosphere_sub H (Bc.right hF.toAu.toBc _) hF.toAu.toBc]
    exact norm_horosphereIntegral_le H (fun g' => (near_le hT hlev (near_mono hM₀.2.1 hk) a a' g').trans (mul_le_mul_of_nonneg_left ha hD0)) u
  by_cases ho : o = 0
  · left
    rw [e1, ho, hd.zero, map_one, one_mul, logNorm_map_one, mul_zero, add_zero]
    exact e2 t
  · right
    have h1 : ∀ v, ‖pv v M₀.val‖ < 1 → o v = 0 := fun v hv => o1 v (by
      rw [Units.val_mul, map_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hM.2.1 v)).trans_lt hv)
    have h2 : ((r + 1 : ℕ) : ℝ) * ln (d o) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hd.logNorm_nonpos_of_orders_nonneg o0)
    have h3 : η (d o) * (((κ⁻¹ : ℝ) : ℂ) * ∫ g, F g ∂slabMeasure (r + 1)) = ((κ⁻¹ : ℝ) : ℂ) * ∫ g, F g ∂slabMeasure (r + 1) := by
      rw [mul_left_comm, mean_central H' hF hη]
    refine ⟨⟨o, ho, o0, h1⟩, o2, ?_⟩
    rw [e1]
    exact (twist_le (hη.1.abs _) h3 (e2 _) (hB _ (by linarith)) (hB t le_rfl)).trans (add_le_add le_rfl (two_le hB0 hδ.le h2))

theorem fourierCoeff_right_translate (c : ℚ) (φ : Fn n) (y : G ℚ n) (j : ℕ) (g : G ℚ n) : coF c (fun x => φ (x * y)) j g = coF c φ j (g * y) := by
  induction j generalizing g with
  | zero => rfl
  | succ j ih => simp only [coF, RankinSelbergDefinitions.step, ih, mul_assoc]
theorem whittaker_right_translate (φ : Fn n) (y g : G ℚ n) : whittakerFunction (fun x => φ (x * y)) g = whittakerFunction φ (g * y) := fourierCoeff_right_translate _ _ _ _ _
theorem isBoundedAutomorphic_right_translate {φ : Fn n} (h : Au φ) (y : G ℚ n) : Au fun g => φ (g * y) :=
  ⟨Bc.right h.toBc y, fun γ g hγ => (congrArg φ (mul_assoc _ g _)).trans (h.inv γ _ hγ)⟩
theorem Cu_right_translate {φ : Fn n} (h : IsCuspidalFunction₂ φ) (y : G ℚ n) : IsCuspidalFunction₂ fun g => φ (g * y) :=
  ⟨fun γ g hγ => (congrArg φ (mul_assoc _ _ _)).trans (h.1 γ _ hγ), fun i h1 h2 g => by
    have := h.2 i h1 h2 (g * y)
    simpa only [mul_assoc] using this⟩
theorem isFlatAutomorphic_mul_star {φ φ' : Fn n} (h : Fa φ) (h' : Fa φ') : Fa fun g => φ g * conj (φ' g) := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  refine ⟨⟨⟨h.cont.mul (continuous_conj.comp h'.cont), C * C', fun g => ?_⟩, fun γ g hγ => ?_⟩, fun x g => ?_⟩
  · rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hC g) (hC' g) (norm_nonneg _) ((norm_nonneg _).trans (hC g))
  · beta_reduce
    rw [h.inv γ g hγ, h'.inv γ g hγ]
  · beta_reduce
    rw [h.flat x g, h'.flat x g]

theorem horosphere_translate_mul_conj_eq_zero (pars : ParsevalFormula) (hr : 1 ≤ r) {v : Pl ℚ} {φ φ' : Fn (r + 1)} (a1 : Au φ) (c1 : IsCuspidalFunction₂ φ) (a2 : Au φ') (c2 : IsCuspidalFunction₂ φ')
    (hz : ∀ g g' (x : Steinberg.AdicGeneralLinear v r), gv v g = 1 → gv v g' = 1 → loc v φ g (up r.le_succ x) * loc v φ' g' (up r.le_succ x) = 0)
    {w : G ℚ (r + 1)} (hw : gv v w = 1) (u : ℝ) : hor (fun g => φ (g * w) * conj (φ' (g * w))) u = 0 := by
  refine (pars r hr _ _ u (isBoundedAutomorphic_right_translate a1 w) (Cu_right_translate c1 w) (isBoundedAutomorphic_right_translate a2 w) (Cu_right_translate c2 w)).2.trans ?_
  refine integral_eq_zero_of_ae (.of_forall fun h => ?_)
  have e0 : gv v (up r.le_succ h) = up r.le_succ (gv v h) := Proofs₂.BandIdentityComparison.map_up _ _ h
  have e : gv v (up r.le_succ h * w * (finitePlaceEmbedding v (up r.le_succ (gv v h)))⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, hw, mul_one, ((hc _).jF v _).2.1, e0, mul_inv_cancel]
  have e1 : whittakerFunction φ (up r.le_succ h * w * (finitePlaceEmbedding v (up r.le_succ (gv v h)))⁻¹ * finitePlaceEmbedding v (up r.le_succ (gv v h))) *
      whittakerFunction φ' (up r.le_succ h * w * (finitePlaceEmbedding v (up r.le_succ (gv v h)))⁻¹ * finitePlaceEmbedding v (up r.le_succ (gv v h))) = 0 := hz _ _ (gv v h) e e
  rw [inv_mul_cancel_right] at e1
  show whittakerFunction (fun g => φ (g * w)) (up r.le_succ h) * conj (whittakerFunction (fun g => φ' (g * w)) (up r.le_succ h)) = 0
  rw [whittaker_right_translate, whittaker_right_translate]
  rcases mul_eq_zero.1 e1 with e1 | e1
  · rw [e1, zero_mul]
  · rw [e1, map_zero, mul_zero]

theorem apart (hil : HilbertPeterssonConvolutionStatement) (mira : MirabolicUnfolding₂) (pois : St_poisson) (pars : ParsevalFormula) : St_apart := by
  intro r hr v η φ φ' h hz
  obtain ⟨f1, c1, ⟨M, m1, l1⟩, z1⟩ := h φ (by simp)
  obtain ⟨f2, c2, ⟨M', m2, l2⟩, z2⟩ := h φ' (by simp)
  obtain ⟨hae, κ, -, hm⟩ := mira r hr
  obtain ⟨C, hC, hp⟩ := pois (r + 1) (by omega)
  have H' := hil (r + 1) (by omega)
  obtain ⟨d, hd⟩ := exists_ords
  have hF := isFlatAutomorphic_mul_star f1 f2
  obtain ⟨D, hD⟩ := hF.bdd
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 1)
  have hMM := ideleCondition_univ_mul m1 m2
  obtain ⟨b, b0, bs, bc, bk, -, bt⟩ := hp (M * M') hMM (1 / 2) ⟨by norm_num, by norm_num⟩
  refine eq_zero hC (D := D) (A := C * (Real.exp (-ln (M * M')) / (1 / 2)) ^ C) fun t ht => ?_
  obtain ⟨bi, bl⟩ := bt t ht
  obtain ⟨m, -, my, mi⟩ := hm _ t hF.toAu
  have e : ∫ x, (rowBump (M * M') b x : ℂ) * m x ∂muP ℚ (Fin (r + 1)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with x hx
    obtain ⟨g, rfl⟩ := hx
    show (rowBump (M * M') b (lastRow₄ g) : ℂ) * m (lastRow₄ g) = 0
    by_cases hne : rowBump (M * M') b (lastRow₄ g) = 0
    · rw [hne, Complex.ofReal_zero, zero_mul]
    obtain ⟨o, -, -, -, a, a', k, hk, -, -, hrow⟩ := hd.dec hr hMM.2.1 le_rfl bs g hne
    have k1 := near_mono m2.2.1 hk
    have k2 : Near Set.univ 0 M' k := near_mono m1.2.1 (by rwa [mul_comm M M'] at hk)
    have hw : gv v (jE a * jE a' : G ℚ (r + 1)) = 1 := by rw [map_mul, ((hc _).jE a).2, ((hc _).jE a').2, mul_one]
    have e1 : m (lastRow₄ g) = η (d o) * conj (η (d o)) * hor (fun g' => φ (g' * (jE a * jE a')) * conj (φ' (g' * (jE a * jE a'))))
        (t + lnd (blockScalarDiagonal (r + 1) (d o) * (jE a * jE a' * k))) := by
      rw [← hrow, my, ← horosphereIntegral_const_mul]
      congr 1; funext g'
      beta_reduce
      rw [central_right z1, central_right z2, ← mul_assoc g' _ k, l1 k _ k1, l2 k _ k2, map_mul (starRingEnd ℂ)]
      ring
    rw [e1, horosphere_translate_mul_conj_eq_zero pars hr f1.toAu c1 f2.toAu c2 hz hw, mul_zero, mul_zero]
  have e2 := mi _ bc bk (bump_nonneg _ b0)
  rw [e, mul_zero] at e2
  have e3 := (eis_near H' hF hD bi).trans (mul_le_mul_of_nonneg_left bl hD0)
  have e4 : ∀ x y : ℂ, x = 0 → ‖y‖ = ‖x - y‖ := fun x y h => by rw [h, zero_sub, norm_neg]
  exact (e4 _ _ e2).trans_le e3

end Horo

theorem s_horo (hil : HilbertPeterssonConvolutionStatement) (mira : MirabolicUnfolding₂) (pois : St_poisson) : St_horo := Horo.horo hil mira pois
theorem s_apart (hil : HilbertPeterssonConvolutionStatement) (mira : MirabolicUnfolding₂) (pois : St_poisson) (pars : ParsevalFormula) : St_apart := Horo.apart hil mira pois pars

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
