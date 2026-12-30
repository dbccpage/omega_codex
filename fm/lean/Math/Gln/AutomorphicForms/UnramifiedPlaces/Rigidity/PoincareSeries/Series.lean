import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.PoincareSeries.KernelsUnfolding
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Basic
import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.FundamentalDomain

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator Pointwise

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear cv)
open GeneralLinearForms.Steinberg.Base
open RamanujanBound.Change.Series (rationals)
namespace PoincareLemmaSymmetricSpace
variable {n r : ℕ}

theorem cont_col {l : ℕ} : Continuous (RankinSelbergDefinitions.col l : (Fin l → Ad ℚ) → G ℚ n) := by
  have : Continuous (blk : (Blk n l → Ad ℚ) → _) := continuous_matrix fun a b => by
    simp only [blk, of_apply]; split_ifs <;> fun_prop
  have u : Continuous (uni : (Blk n l → Ad ℚ) → G ℚ n) := Units.continuous_iff.2 ⟨continuous_const.add this, continuous_const.sub this⟩
  exact u.comp (continuous_pi fun p => by split_ifs <;> fun_prop)

theorem fourierCoeff_eq_integral_mul_conj_character (n j : ℕ) : ∃ ν : Measure (G ℚ n × Ad ℚ), IsProbabilityMeasure ν ∧ (∃ C, IsCompact C ∧ ∀ᵐ p ∂ν, p.1 ∈ C) ∧
    ∀ (c : ℚ) (φ : Fn n), Continuous φ → ∀ g, coF c φ j g = ∫ p, φ (p.1 * g) * conj (psi (algebraMap ℚ _ c * p.2)) ∂ν := by
  obtain ⟨add, abs, cont, triv, -⟩ := adelic_analysis_additive_character ℚ
  induction j with
  | zero =>
    have : psi (0 : Ad ℚ) = 1 := by simpa using triv 0
    exact ⟨.dirac (1, 0), inferInstance, ⟨{1}, isCompact_singleton, by simp⟩, fun c φ _ g => by simp [coF, this]⟩
  | succ j ih =>
    obtain ⟨ν, hν, ⟨C, hC, hae⟩, h⟩ := ih
    generalize hl : n - 1 - j = l
    have A := adelicAnalysis_average_holds ℚ (Fin l)
    have := A.prob
    have cc : Continuous (RankinSelbergDefinitions.col l : (Fin l → Ad ℚ) → G ℚ n) := cont_col
    have cl : Continuous (lastEntry : (Fin l → Ad ℚ) → Ad ℚ) := continuous_finsetSum _ fun a _ => by split_ifs <;> fun_prop
    let e (p : (Fin l → Ad ℚ) × G ℚ n × Ad ℚ) : G ℚ n × Ad ℚ := (p.2.1 * RankinSelbergDefinitions.col l p.1, p.2.2 + lastEntry p.1)
    have ce : Continuous e := by fun_prop
    obtain ⟨R, hR⟩ := (adelic_analysis_strong_approximation ℚ).2.2.1
    have hD : MeasurableSet (Set.univ.pi fun _ : Fin l => D0 ℚ) := .univ_pi fun _ => (adelic_analysis_strong_approximation ℚ).2.1
    have hK : IsCompact (C * RankinSelbergDefinitions.col l '' Set.univ.pi fun _ : Fin l => box R) := hC.mul ((isCompact_univ_pi fun _ => adelic_analysis_box_statement ℚ R).image cc)
    have ae : ∀ᵐ p ∂((muP ℚ (Fin l)).restrict (Set.univ.pi fun _ => D0 ℚ)).prod ν, (e p).1 ∈ C * RankinSelbergDefinitions.col l '' Set.univ.pi fun _ : Fin l => box R := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hD), Measure.quasiMeasurePreserving_snd.ae hae] with p a b
      exact ⟨_, b, _, ⟨_, fun i hi => hR (a i hi), rfl⟩, rfl⟩
    refine ⟨(((muP ℚ (Fin l)).restrict (Set.univ.pi fun _ => D0 ℚ)).prod ν).map e, inferInstance,
      ⟨_, hK, (ae_map_iff ce.measurable.aemeasurable (measurable_fst hK.measurableSet)).2 ae⟩, fun c φ hφ g => ?_⟩
    have cF : Continuous fun p : G ℚ n × Ad ℚ => φ (p.1 * g) * conj (psi (algebraMap ℚ _ c * p.2)) :=
      (hφ.comp (continuous_fst.mul continuous_const)).mul (continuous_conj.comp (cont.comp (continuous_const.mul continuous_snd)))
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun y => φ (y * g)) (hφ.comp (continuous_mul_const g)).continuousOn
    have int : Integrable (fun p => φ ((e p).1 * g) * conj (psi (algebraMap ℚ _ c * (e p).2)))
        (((muP ℚ (Fin l)).restrict (Set.univ.pi fun _ => D0 ℚ)).prod ν) :=
      .of_bound (cF.comp ce).aestronglyMeasurable B (ae.mono fun p hp => by rw [norm_mul, Complex.norm_conj, abs, mul_one]; exact hB _ hp)
    rw [integral_map ce.measurable.aemeasurable cF.aestronglyMeasurable, integral_prod _ int]
    show RankinSelbergDefinitions.step c (n - 1 - j) (coF c φ j) g = _
    rw [hl]
    simp only [RankinSelbergDefinitions.step, avg, h c φ hφ, ← integral_mul_const, e, mul_add, add, map_mul, mul_assoc]

theorem dat (hn : 0 < n) : Dat (rat : GL (Fin n) ℚ →* G ℚ n) (fun t => blockScalarDiagonal n (zr ℚ t)) lnd n := by
  have L := adelic_analysis_logarithm_statement ℚ
  refine ⟨continuous_scalarMatrix₃.comp L.zr'.1, fun s t => by rw [L.zr'.2, scalarMatrix_mul₅], fun t g => scalarMatrix_commute₃ _ g, L.cont.comp GeneralLinearGroup.continuous_det,
    fun a b => by rw [lnd, map_mul, L.mul, lnd, lnd], fun γ => neg_eq_zero.1 ((detPos_eq _).symm.trans (RamanujanBound.Change.detPos_global γ)), fun t => by rw [Proofs₂.InvariantPairingConstruction.logNormDet_scalarMatrix₃ adelic_analysis_logarithm_statement, (L.zr t).1], by exact_mod_cast hn,
    fun K hK => RamanujanBound.Change.finite_global hK⟩

instance instCountableGeneralLinearGroupFinRat : Countable (GL (Fin n) ℚ) :=
  have : Countable (Matrix (Fin n) (Fin n) ℚ) := (inferInstance : Countable (Fin n → Fin n → ℚ))
  Units.val_injective.countable
abbrev mz (n : ℕ) : Measure (G ℚ n) := ms (rat : GL (Fin n) ℚ →* G ℚ n) fun t => blockScalarDiagonal n (zr ℚ t)
theorem gd : Good (mz (r + 1)) := good (dat r.succ_pos)
theorem qs (γ : GL (Fin n) ℚ) : IsUnipotentFromRow n γ := fun a _ h => absurd a.2 (not_lt.2 h)

theorem lintegral_haar_eq_lintegral_tsum (F : G ℚ n → ℝ≥0∞) (hF : Measurable F) : ∫⁻ g, F g ∂Measure.haar = ∫⁻ g, ∑' γ : GL (Fin n) ℚ, F (rat γ * g) ∂qm ℚ n n := by
  have e : (Subgroup.closure {γ : GL (Fin n) ℚ | IsUnipotentFromRow n γ}).map rat = rationals n ℚ := by
    rw [Set.eq_univ_of_forall (s := {γ : GL (Fin n) ℚ | IsUnipotentFromRow n γ}) PoincareLemmaSymmetricSpace.qs, Subgroup.closure_univ, ← MonoidHom.range_eq_map]; rfl
  have ex : ∃ D : Set (G ℚ n), MeasurableSet D ∧ ∀ g, ∃! γ : rationals n ℚ, γ.1 * g ∈ D :=
    ⟨_, RamanujanBound.Change.measurableSet_region, fun g =>
      (MonoidHom.ofInjective RamanujanBound.Change.global_injective).bijective.existsUnique_iff.2 (RamanujanBound.Change.existsUnique_region g)⟩
  have d : IsFundamentalDomain (rationals n ℚ) ex.choose (Measure.haar : Measure (G ℚ n)) := .mk' ex.choose_spec.1.nullMeasurableSet ex.choose_spec.2
  rw [qm, e, fd, dite_eq_left ex, lintegral_tsum fun γ : GL (Fin n) ℚ => (hF.fun_comp (measurable_const_mul (rat γ))).aemeasurable, d.lintegral_eq_tsum'' F,
    ← (MonoidHom.ofInjective RamanujanBound.Change.global_injective).tsum_eq]
  rfl

theorem cont_mid {f : Fn n} (hf : Continuous f) (a b : G ℚ n) : Continuous fun y => f (a * y * b) := hf.comp ((continuous_const_mul a).mul continuous_const)

theorem theta_eq {f : Fn (r + 1)} (hf : IsContinuousCompactSupport₆ f) : theta f = th (mz (r + 1)) f := by
  funext x g
  rw [th, integral_orbitMeasure (dat r.succ_pos) (cont_mid hf.1 x⁻¹ g) (th_int gd hf.1 hf.2 x g)]
  simp only [theta, mul_assoc]

theorem mean (r : ℕ) : ∃ (ν : Measure (G ℚ (r + 1) × Ad ℚ)) (χ u : _), Mean ν χ u ∧ (∀ f, IsContinuousCompactSupport₆ f → poincareSeries₃ f = po ν χ u (mz (r + 1)) f) ∧
    ∀ φ : Fn (r + 1), Continuous φ → ∀ g, whittakerFunction φ (cyc r * g) = ∫ p, φ (u p * g) * conj (χ p) ∂ν := by
  obtain ⟨add, abs, cont, triv, -⟩ := adelic_analysis_additive_character ℚ
  obtain ⟨ν, hν, ⟨C, hC, hae⟩, h⟩ := fourierCoeff_eq_integral_mul_conj_character (r + 1) (r + 1 - 1 - 0)
  have neg (x : Ad ℚ) : conj (psi (-x)) = psi x := by
    have e : psi x * psi (-x) = 1 := by rw [← add]; simpa using triv 0
    have e' : conj (psi (-x)) * psi (-x) = 1 := by rw [Complex.conj_mul', abs]; simp
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one e) (e'.trans e.symm)
  refine ⟨ν, fun p => psi p.2, fun p => p.1 * cyc r, ⟨hν, cont.measurable.comp measurable_snd, fun p => (abs _).le, measurable_fst.mul_const _,
    _, hC.image (continuous_mul_const (cyc r)), hae.mono fun p hp => ⟨_, hp, rfl⟩⟩, fun f hf => funext fun g => ?_, fun φ hφ g => ?_⟩
  · have c : Continuous fun x => th (mz (r + 1)) f x g := Continuous.uncurry_right (f := th (mz (r + 1)) f) g (th_cont gd hf.1 hf.2)
    rw [poincareSeries₃, theta_eq hf, co, h _ _ c]
    simp [po, neg]
  · rw [whittakerFunction, co, h _ _ hφ]
    simp [mul_assoc]

theorem poincareSeries_mul_right (f : Fn (r + 1)) (y g : G ℚ (r + 1)) : poincareSeries₃ f (g * y) = poincareSeries₃ (fun h => f (h * y)) g := by
  simp only [poincareSeries₃, theta, mul_assoc]

theorem poincareSeries_mul_eq_of_equivariant {f : Fn (r + 1)} (hf : IsContinuousCompactSupport₆ f) {y : G ℚ (r + 1)} {c : ℂ} (h : ∀ g, f (g * y) = c * f g) (g) : poincareSeries₃ f (g * y) = c * poincareSeries₃ f g := by
  obtain ⟨ν, χ, u, -, e, -⟩ := mean r
  simp only [e f hf, po, th, ← mul_assoc _ g y, h, integral_const_mul, mul_assoc c]

theorem Fa_poincareSeries {f : Fn (r + 1)} (hf : IsContinuousCompactSupport₆ f) : Fa (poincareSeries₃ f) := by
  obtain ⟨ν, χ, u, E, e, -⟩ := mean r
  have D := dat r.succ_pos
  have inv γ t g : poincareSeries₃ f (rat γ * blockScalarDiagonal (r + 1) (zr ℚ t) * g) = poincareSeries₃ f g := by
    simp only [poincareSeries₃, theta_eq hf, th]
    congr 2
    funext x
    conv_rhs => rw [mz, ← map_mul_right_orbitMeasure D γ t, integral_map (measurable_mul_const _).aemeasurable (cont_mid hf.1 x⁻¹ g).aestronglyMeasurable]
    simp only [mul_assoc]
  have z0 : (blockScalarDiagonal (r + 1) (zr ℚ 0) : G ℚ (r + 1)) = 1 := by simpa using D.add 0 0
  obtain ⟨L, hL⟩ := exists_norm_po_le gd E hf.1 hf.2
  exact ⟨⟨⟨e f hf ▸ continuous_po gd E hf.1 hf.2, L, e f hf ▸ hL f fun _ => le_rfl⟩, fun γ g _ => by simpa [z0] using inv γ 0 g⟩, fun t g => by simpa using inv 1 t g⟩

theorem exists_norm_poincareSeries_le {f : Fn (r + 1)} (hf : IsContinuousCompactSupport₆ f) : ∃ L, ∀ f', IsContinuousCompactSupport₆ f' → (∀ g, ‖f' g‖ ≤ ‖f g‖) → ∀ g, ‖poincareSeries₃ f' g‖ ≤ L := by
  obtain ⟨ν, χ, u, E, e, -⟩ := mean r
  obtain ⟨L, hL⟩ := exists_norm_po_le gd E hf.1 hf.2
  exact ⟨L, fun f' h h' => e f' h ▸ hL f' h'⟩

theorem lastColumnCongruence_open_subgroup (H : St_local) (w : Pl ℚ) (n m : ℕ) : IsOpen (lastColumnCongruence w n m) ∧ (∃ K : Subgroup (AdicGeneralLinear w n), ↑K = lastColumnCongruence w n m) ∧ vol (lastColumnCongruence w n m) ≠ 0 := by
  obtain ⟨-, a, b, c⟩ := H.grp w n m (lastColumnCongruence w n m) (by simp)
  exact ⟨a, b, fun e => by rw [e, zero_mul] at c; linarith⟩

theorem cut_cc (H : St_local) (w : Pl ℚ) (m : ℕ) {f : Fn n} (hf : IsContinuousCompactSupport₆ f) : IsContinuousCompactSupport₆ fun g => if gv w g ∈ lastColumnCongruence w n m then f g else 0 := by
  obtain ⟨a, ⟨K, hK⟩, -⟩ := lastColumnCongruence_open_subgroup H w n m
  have cl : IsClopen (lastColumnCongruence w n m) := ⟨hK ▸ K.isClosed_of_isOpen (hK ▸ a), a⟩
  refine ⟨(cl.preimage ((adelicAnalysis_aux_three_holds ℚ n).cont.2.2 w)).continuous_indicator hf.1, hf.2.mono fun g hg e => hg ?_⟩
  simp [e]

theorem one_le_q (v : Pl ℚ) : 1 ≤ q v := Nat.one_le_cast.2 (Nat.cast_pos.1 (q_pos v))
theorem princ_mono (v : Pl ℚ) {m m' : ℕ} (h : m ≤ m') : princ v n m' ⊆ princ v n m := fun _ hx => ⟨hx.1, fun i j =>
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_q v) h) (norm_nonneg _)).trans (hx.2 i j)⟩
theorem lastColumnCongruence_antitone (v : Pl ℚ) {m m' : ℕ} (h : m ≤ m') : lastColumnCongruence v n m' ⊆ lastColumnCongruence v n m := fun _ hx => ⟨hx.1, fun i j e =>
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_q v) h) (norm_nonneg _)).trans (hx.2 i j e)⟩
end PoincareLemmaSymmetricSpace
open PoincareLemmaSymmetricSpace

theorem poincareSeriesProperty_of_hilbert (Hh : HilbertPeterssonConvolutionStatement) : PoincareSeriesProperty := by
  intro r _
  have A := Hh (r + 1) r.succ_pos
  have D := dat r.succ_pos
  obtain ⟨ν, χ, u, E, e, ew⟩ := mean r
  refine ⟨_, inv_pos.2 D.pos, fun f hf => ⟨Fa_poincareSeries hf, theta_eq hf ▸ th_cont gd hf.1 hf.2, fun Ω hΩ => ?_, fun Ω L T hΩ hT => ?_, fun φ hφ => ?_⟩⟩
  · obtain ⟨L, -, h⟩ := bound gd hf.1 hf.2 hΩ
    refine ⟨L, fun x hx g => le_trans (le_of_eq ?_) (h x hx g)⟩
    rw [lintegral_orbitMeasure D (cont_mid hf.1 x⁻¹ g).measurable.enorm]
    simp only [mul_assoc]
  · have O := A.op Ω L T hT
    have c : IsContinuousCompactSupport₆ (T f) := ⟨((O.keep f).1 ⟨hf.1, hf.1.bounded_above_of_compact_support hf.2⟩).cont, .intro (hf.2.mul hΩ.inv) fun g hg => ?_⟩
    · obtain ⟨X, _, τ, κ, j, _, hκ, hj, -, -, rfl⟩ := hT
      refine ⟨c, funext fun g => ?_⟩
      rw [e _ c, e f hf]
      exact po_integral_translate_comm gd E hf.1 hf.2 hκ hj g
    · simpa using O.le f g 0 le_rfl fun x hx => (norm_eq_zero.2 (image_eq_zero_of_notMem_tsupport fun c => hg ⟨_, c, _, Set.inv_mem_inv.2 hx, by simp⟩)).le
  · have := A.fin
    have : SFinite (qm ℚ (r + 1) (r + 1)) := inferInstanceAs (SFinite (Measure.restrict ..))
    obtain ⟨B, hB⟩ := hφ.bdd
    have hc := hφ.cont
    have U := unfold D (σ := qm ℚ (r + 1) (r + 1)) (μ := .haar) lintegral_haar_eq_lintegral_tsum
    have hi g : ∀ᵐ y ∂mz (r + 1), φ (y * g) = φ g :=
      ms_eq_zero_of_forall_notMem D (S := {y | φ (y * g) ≠ φ g}) (isOpen_ne_fun (hc.comp (continuous_mul_const g)) continuous_const).measurableSet fun γ t c =>
        c (by rw [mul_assoc, hφ.inv _ _ (PoincareLemmaSymmetricSpace.qs γ), hφ.flat])
    rw [ip, e f hf, integral_mul_conj_po_unfolding gd E hf.1 hf.2 (σ := slabMeasure (r + 1)) (inv_pos.2 D.pos).le U hc hB hi]
    simp only [ew φ hc]

theorem s_series (H : St_local) : St_series := by
  intro r _ S P f hf
  obtain ⟨L, hL⟩ := exists_norm_poincareSeries_le hf.cc
  obtain ⟨sp, m₀, hm⟩ := hf.lvl
  refine ⟨m₀, L, fun w hw m => ?_⟩
  have c := cut_cc H w m hf.cc
  have J := (adelicAnalysis_aux_three_holds ℚ (r + 1)).jF
  have fa : Fa (series w m f) := Fa_poincareSeries c
  have off v U (hv : v ≠ w) (h : IsFixedByLocalSet v U f) : IsFixedByLocalSet v U (series w m f) := fun x hx g =>
    (poincareSeries_mul_eq_of_equivariant c (c := 1) (fun g => by simp only [map_mul, (J v x).2.2 w hv.symm, mul_one, h x hx, one_mul]) g).trans (one_mul _)
  have fw : IsFixedByLocalSet w (lastColumnCongruence w (r + 1) m) (series w m f) := fun x hx g => by
    obtain ⟨-, ⟨K, hK⟩, -⟩ := lastColumnCongruence_open_subgroup H w (r + 1) m
    refine (poincareSeries_mul_eq_of_equivariant c (c := 1) (fun g => ?_) g).trans (one_mul _)
    have : gv w g * x ∈ lastColumnCongruence w (r + 1) m ↔ gv w g ∈ lastColumnCongruence w (r + 1) m := by
      rw [← hK] at hx ⊢; exact K.mul_mem_cancel_right hx
    simp only [map_mul, (J w x).2.1, this, sp w hw x hx.1, one_mul]
  have lv : Level S m₀ w m (series w m f) := ⟨fun v hv => off v _ (fun e => hw (e ▸ hv)) (hm v hv), fun x hx => fw x ⟨hx.1, fun i j _ => hx.2 i j⟩,
    fun v hv => off v _ (fun e => hv (by simp [e])) (sp v fun e => hv (by simp [e]))⟩
  refine ⟨fa, ?_, (H.lvl _ _ fa.cont).2 ⟨insert w S, max m₀ m, lv.2.2, fun v hv x hx => ?_⟩, lv, fw, hL _ c fun g => by split_ifs <;> simp⟩
  · obtain ⟨v, hv, δ, ϖ, x, h1, h2, h3⟩ := hf.cusp
    have hvw : w ≠ v := fun e => hw (e ▸ hv)
    have cu := converseParameterLists_cu_holds ℚ (r + 1) v δ ϖ (fun g => series w m f (g * finitePlaceEmbedding v x)) h1 h2 (fa.cont.comp (continuous_mul_const _))
      (fun γ g h => by simp only [mul_assoc, fa.inv γ _ h]) fun u y g hy => by
        have := poincareSeries_mul_eq_of_equivariant c (y := (finitePlaceEmbedding v x)⁻¹ * finitePlaceEmbedding v y * finitePlaceEmbedding v x) (c := ConverseTheoremPreliminaries.chi v δ ϖ u y) (fun g => by
          have := h3 u y (g * (finitePlaceEmbedding v x)⁻¹) hy
          simp only [mul_assoc, inv_mul_cancel, mul_one] at this
          simp only [map_mul, map_inv, (J v _).2.2 w hvw, mul_one, inv_one, mul_assoc, this, mul_ite, mul_zero]) (g * finitePlaceEmbedding v x)
        simp only [mul_assoc, mul_inv_cancel_left] at this ⊢
        exact this
    exact ⟨fa.inv, fun i a b g => by simpa only [mul_assoc, inv_mul_cancel, mul_one] using cu.2 i a b (g * (finitePlaceEmbedding v x)⁻¹)⟩
  · rcases Finset.mem_insert.1 hv with rfl | hv
    exacts [lv.2.1 x (princ_mono _ le_sup_right hx), lv.1 v hv x (princ_mono _ le_sup_left hx)]

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
