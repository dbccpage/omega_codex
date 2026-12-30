import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.MajorArcs.SingularSeries
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.WhittakerBounds.AdelicCubeMeans

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.MajorArcGeometricSide
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top
variable {n r : ℕ}

section
variable {R : Type} [CommRing R]
theorem systemOfFunctions_eq_last {α : Type} [AddCommMonoid α] {e : Fin n} (he : e.val + 1 = n) (x : Fin n → α) : lastEntry x = x e := by
  rw [lastEntry, Finset.sum_eq_single e (fun a _ ha => ite_eq_right fun h => ha (Fin.ext (by omega))) (by simp), ite_eq_left he]
theorem lastRow_unipotent_mul₁₁ {i : ℕ} (hi : i < n) (x : Blk n i → R) (g : GL (Fin n) R) : lastRow₄ (uni x * g) = lastRow₄ g := by
  have he : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by simp only; omega
  rw [lastRow₄, lastRow₄, systemOfFunctions_eq_last he, systemOfFunctions_eq_last he]
  funext b
  show ((1 + blk x) * g.val) _ b = _
  rw [add_mul, one_mul, Matrix.add_apply, mul_apply, Finset.sum_eq_zero fun c _ => ?_, add_zero]
  rw [blk, of_apply, dite_eq_right (fun h => by have := h.1; simp only at this; omega), zero_mul]
theorem det_uni {i : ℕ} (x : Blk n i → R) : GeneralLinearGroup.det (uni x : GL (Fin n) R) = 1 := by
  refine Units.ext ?_
  show (1 + blk x).det = 1
  have z (a b : Fin n) (h : b ≤ a) : blk x a b = 0 := dite_eq_right fun c => by have := c.1; have := c.2; have : b.val ≤ a.val := h; omega
  rw [det_of_isUpperTriangular (M := 1 + blk x) fun a b h => by rw [Matrix.add_apply, z a b (le_of_lt h), one_apply_ne (show a ≠ b from (ne_of_lt h).symm), add_zero]]
  exact Finset.prod_eq_one fun a _ => by rw [Matrix.add_apply, z a a le_rfl, one_apply_eq, add_zero]
theorem inc_apply (M : Matrix (Fin r) (Fin r) R) (a b : Fin n) :
    (inc R n r * M * (inc R n r)ᵀ) a b = if h : a.val < r ∧ b.val < r then M ⟨a, h.1⟩ ⟨b, h.2⟩ else 0 := by
  simp only [mul_apply, transpose_apply, inc, of_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨b, h.2⟩ (fun c _ hc => ite_eq_right fun e => hc (Fin.ext e.symm)) (by simp), ite_eq_left rfl,
      Finset.sum_eq_single ⟨a, h.1⟩ (fun c _ hc => ite_eq_right fun e => hc (Fin.ext e.symm)) (by simp), ite_eq_left rfl]
  · refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs with e
    · exact Finset.sum_eq_zero fun d _ => ite_eq_right fun e' => h ⟨by have := d.2; omega, by have := c.2; omega⟩
    · rfl
theorem up_col (h : r ≤ n) {p : ℕ} (hp : p < r) (x : Fin p → R) : up h (RankinSelbergDefinitions.col p x) = RankinSelbergDefinitions.col p x := by
  refine Units.ext ?_
  have e (m : ℕ) (a b : Fin m) : ((RankinSelbergDefinitions.col p x : GL (Fin m) R).val - 1) a b = if h : a.val < p ∧ p ≤ b.val then if b.val = p then x ⟨a, h.1⟩ else 0 else 0 :=
    congrFun (congrFun (add_sub_cancel_left (1 : Matrix (Fin m) (Fin m) R) _) a) b
  show (1 + inc R n r * ((RankinSelbergDefinitions.col p x : GL (Fin r) R).val - 1) * (inc R n r)ᵀ : Matrix (Fin n) (Fin n) R) = _
  refine (sub_eq_iff_eq_add'.1 ?_).symm
  ext a b
  rw [inc_apply]
  simp only [e]
  split_ifs <;> first | rfl | omega
end

theorem logDet_mul₅ (g h : G ℚ n) : lnd (g * h) = lnd g + lnd h := by rw [lnd, map_mul, hl.mul]; rfl
theorem logNorm_one₅ : ln (1 : (Ad ℚ)ˣ) = 0 := by have := hl.mul 1 1; rw [mul_one] at this; linarith
theorem logDet_unipotent_mul {i : ℕ} (x : Blk n i → Ad ℚ) (g : G ℚ n) : lnd (uni x * g) = lnd g := by rw [lnd, map_mul, det_uni, one_mul, lnd]
theorem continuous_logDet₄ : Continuous (lnd : G ℚ n → ℝ) := hl.cont.comp GeneralLinearGroup.continuous_det
theorem logDet_rat_mul (γ : GL (Fin n) ℚ) (g : G ℚ n) : lnd (rat γ * g) = lnd g := by
  have e : GeneralLinearGroup.det (rat γ : G ℚ n) = Units.map (algebraMap ℚ (Ad ℚ)).toMonoidHom (GeneralLinearGroup.det γ) :=
    Units.ext (RingHom.map_det (algebraMap ℚ (Ad ℚ)) γ.val).symm
  rw [logDet_mul₅, lnd, e, hl.rat, zero_add]
theorem lnd_dia_zr_mul_eq (hn : 1 ≤ n) (t : ℝ) (g : G ℚ n) : lnd (blockScalarDiagonal n (zr ℚ ((t - lnd g) / n)) * g) = t := by
  have e (z : (Ad ℚ)ˣ) : GeneralLinearGroup.det (blockScalarDiagonal n z : G ℚ n) = z ^ n := Units.ext (by simp [blockScalarDiagonal])
  have p (z : (Ad ℚ)ˣ) (m : ℕ) : ln (z ^ m) = m * ln z := by
    induction m with
    | zero => simp [logNorm_one₅]
    | succ m ih => rw [pow_succ, hl.mul, ih]; push_cast; ring
  have : (n : ℝ) ≠ 0 := by positivity
  rw [logDet_mul₅, lnd, e, p, (hl.zr _).1]
  field_simp
  ring
theorem cont_col {l : ℕ} : Continuous (RankinSelbergDefinitions.col l : (Fin l → Ad ℚ) → G ℚ n) := by
  have b : Continuous (blk : (Blk n l → Ad ℚ) → _) := continuous_matrix fun a b => by
    simp only [blk, of_apply]; split_ifs <;> fun_prop
  have u : Continuous (uni : (Blk n l → Ad ℚ) → G ℚ n) := Units.continuous_iff.2 ⟨continuous_const.add b, continuous_const.sub b⟩
  exact u.comp (continuous_pi fun p => by split_ifs <;> fun_prop)
theorem cont_up (h : r ≤ n) : Continuous (up h : G ℚ r → G ℚ n) := Continuous.units_map _ (by
  show Continuous fun g : Matrix (Fin r) (Fin r) (Ad ℚ) => (1 + inc (Ad ℚ) n r * (g - 1) * (inc (Ad ℚ) n r)ᵀ : Matrix (Fin n) (Fin n) (Ad ℚ))
  fun_prop)
theorem continuous_lastRow₉ : Continuous (lastRow₄ : G ℚ n → Fin n → Ad ℚ) := by
  unfold lastRow₄ lastEntry
  have cv : Continuous fun g : G ℚ n => g.val := Units.continuous_val
  refine continuous_finsetSum _ fun a _ => ?_
  split_ifs
  · exact continuous_pi fun b => cv.matrix_elem a b
  · exact continuous_const
theorem continuous_systemOfFunctions : Continuous (lastEntry : (Fin n → Ad ℚ) → Ad ℚ) := by
  unfold lastEntry
  exact continuous_finsetSum _ fun a _ => by split_ifs <;> fun_prop

theorem psi_norm (x : Ad ℚ) : ‖psi x‖ = 1 := (adelic_analysis_additive_character ℚ).2.1 x
theorem psi_cont : Continuous (psi : Ad ℚ → ℂ) := (adelic_analysis_additive_character ℚ).2.2.1
theorem psi_neg (x : Ad ℚ) : psi (-x) = conj (psi x) := by
  have h := (adelic_analysis_additive_character ℚ).1 x (-x)
  have z := (adelic_analysis_additive_character ℚ).2.2.2.1 0
  rw [map_zero] at z
  rw [add_neg_cancel, z] at h
  rw [← inv_eq_of_mul_eq_one_right h.symm, inv_eq_conj (psi_norm x)]

theorem isBoundedContinuous_step_one (p : ℕ) {f : Fn n} (h : Bc f) : Bc (RankinSelbergDefinitions.step 1 p f) := by
  have A := adelicAnalysis_average_holds ℚ (Fin p)
  refine ⟨A.cont _ _ ((h.cont.comp ((cont_col.comp continuous_snd).mul continuous_fst)).mul
    (continuous_conj.comp (psi_cont.comp (continuous_const.mul (continuous_systemOfFunctions.comp continuous_snd))))), h.bdd.imp fun C hC g => A.le _ _ fun x => ?_⟩
  rw [norm_mul, RCLike.norm_conj, psi_norm, mul_one]
  exact hC _
theorem boundedContinuous_coF {f : Fn n} (h : Bc f) : ∀ j, Bc (coF 1 f j)
  | 0 => h
  | j + 1 => isBoundedContinuous_step_one _ (boundedContinuous_coF h j)

def firstStep (Φ : Fn (r + 1)) : Fn r := fun h => RankinSelbergDefinitions.step 1 r Φ (up r.le_succ h)
theorem boundedContinuous_firstStep {Φ : Fn (r + 1)} (h : Bc Φ) : Bc (firstStep Φ) := ⟨(isBoundedContinuous_step_one r h).cont.comp (cont_up _), (isBoundedContinuous_step_one r h).bdd.imp fun _ e _ => e _⟩
theorem whittakerFunction_up_eq_firstStep (hr : 1 ≤ r) (Φ : Fn (r + 1)) : ∀ j h, coF 1 Φ (j + 1) (up r.le_succ h) = coF 1 (firstStep Φ) j h
  | 0, _ => rfl
  | j + 1, h => by
    show RankinSelbergDefinitions.step 1 (r + 1 - 1 - (j + 1)) (coF 1 Φ (j + 1)) _ = RankinSelbergDefinitions.step 1 (r - 1 - j) (coF 1 (firstStep Φ) j) h
    rw [show r + 1 - 1 - (j + 1) = r - 1 - j by omega, RankinSelbergDefinitions.step, RankinSelbergDefinitions.step]
    congr 1
    funext x
    rw [← whittakerFunction_up_eq_firstStep hr Φ j, map_mul, up_col _ (by omega)]
theorem whittaker_up_eq_whittaker_firstStep (hr : 1 ≤ r) (Φ : Fn (r + 1)) (h : G ℚ r) : whittakerFunction Φ (up r.le_succ h) = whittakerFunction (firstStep Φ) h := by
  rw [whittakerFunction, whittakerFunction, co, co, ← whittakerFunction_up_eq_firstStep hr, show r + 1 - 1 - 0 = r - 1 - 0 + 1 by omega]

def Good (y : G ℚ n) : Prop := ∀ g, lnd (y * g) = lnd g ∧ lastRow₄ (y * g) = lastRow₄ g
theorem exists_compact_bound_fourierCoeff (hn : 1 ≤ n) (j : ℕ) : ∃ Ω : Set (G ℚ n), IsCompact Ω ∧ (∀ y ∈ Ω, Good y) ∧ ∀ (f : Fn n) (M : ℝ) g, (∀ y ∈ Ω, ‖f (y * g)‖ ≤ M) → ‖coF (1 : ℚ) f j g‖ ≤ M := by
  induction j with
  | zero =>
    refine ⟨{1}, isCompact_singleton, fun y hy g => by rw [hy, one_mul]; exact ⟨rfl, rfl⟩, fun f M g e => ?_⟩
    have := e 1 rfl
    rwa [one_mul] at this
  | succ j ih =>
    obtain ⟨-, mD, ⟨R, hR⟩, -⟩ := adelic_analysis_strong_approximation ℚ
    obtain ⟨Ω, c, o, h⟩ := ih
    have cf : Continuous fun p : G ℚ n × (Fin (n - 1 - j) → Ad ℚ) => p.1 * (RankinSelbergDefinitions.col (n - 1 - j) p.2 : G ℚ n) := continuous_fst.mul (cont_col.comp continuous_snd)
    refine ⟨_, (c.prod (isCompact_univ_pi fun _ => adelic_analysis_box_statement ℚ R)).image cf, ?_, fun f M g e => ?_⟩
    · rintro _ ⟨⟨y, x⟩, ⟨hy, -⟩, rfl⟩ g
      simp only [mul_assoc]
      exact ⟨(o y hy _).1.trans (logDet_unipotent_mul _ g), (o y hy _).2.trans (lastRow_unipotent_mul₁₁ (by omega) _ g)⟩
    · have := (adelicAnalysis_average_holds ℚ (Fin (n - 1 - j))).prob
      refine (norm_integral_le_of_norm_le_const (C := M) ?_).trans (by rw [probReal_univ, mul_one])
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => mD)] with x hx
      rw [norm_mul, RCLike.norm_conj, psi_norm, mul_one]
      refine h f M _ fun y hy => ?_
      rw [← mul_assoc]
      exact e _ ⟨(y, x), ⟨hy, fun i hi => hR (hx i hi)⟩, rfl⟩

theorem unfold {f : (Fin r → Ad ℚ) → ℂ} (c : Continuous f) (i : Integrable f (muP ℚ (Fin r))) :
    avg (fun x => ∑' ξ : Fin r → ℚ, f (x + ra ξ)) = ∫ z, f z ∂muP ℚ (Fin r) := by
  set ν := (muP ℚ (Fin r)).restrict (Set.univ.pi fun _ => D0 ℚ) with hν
  have m (ξ : Fin r → ℚ) : Measurable fun z : Fin r → Ad ℚ => -ra ξ + z := measurable_const_add _
  have l (F : (Fin r → Ad ℚ) → ℝ≥0∞) (hF : Measurable F) : ∑' ξ : Fin r → ℚ, ∫⁻ z, F (-ra ξ + z) ∂ν = ∫⁻ z, F z ∂muP ℚ (Fin r) :=
    (lintegral_tsum (f := fun (ξ : Fin r → ℚ) z => F (-ra ξ + z)) fun ξ => (hF.comp (m ξ)).aemeasurable).symm.trans (Growth.RootExchange₄.unfold hF)
  have e : muP ℚ (Fin r) = Measure.sum fun ξ : Fin r → ℚ => ν.map (-ra ξ + ·) := Measure.ext_of_lintegral _ fun F hF => by
    rw [lintegral_sum_measure, ← l F hF]
    exact tsum_congr fun ξ => (lintegral_map hF (m ξ)).symm
  have e2 (x : Fin r → Ad ℚ) : ∑' ξ : Fin r → ℚ, f (x + ra ξ) = ∑' ξ : Fin r → ℚ, f (-ra ξ + x) := by
    rw [← (Equiv.neg (Fin r → ℚ)).tsum_eq]
    refine tsum_congr fun ξ => congrArg f (funext fun a => ?_)
    simp [ra, add_comm]
  have e3 := integral_sum_measure (f := f) (μ := fun ξ : Fin r → ℚ => ν.map (-ra ξ + ·)) (by rw [← e]; exact i)
  rw [← e] at e3
  simp only [avg, e2]
  rw [e3, integral_tsum (f := fun (ξ : Fin r → ℚ) x => f (-ra ξ + x)) (fun ξ => (c.comp (continuous_const_add _)).aestronglyMeasurable) ((l _ c.enorm.measurable).trans_ne i.2.ne)]
  exact tsum_congr fun ξ => (integral_map (m ξ).aemeasurable c.aestronglyMeasurable).symm

theorem subst (h : G ℚ r) {f : (Fin r → Ad ℚ) → ℂ} (c : Continuous f) (i : Integrable (fun y => f (h.val *ᵥ y)) (muP ℚ (Fin r))) :
    Integrable f (muP ℚ (Fin r)) ∧ ∫ z, f z ∂muP ℚ (Fin r) = Real.exp (lnd h) * ∫ y, f (h.val *ᵥ y) ∂muP ℚ (Fin r) := by
  have m : Measurable fun z : Fin r → Ad ℚ => h.val *ᵥ z := (by fun_prop : Continuous fun z : Fin r → Ad ℚ => h.val *ᵥ z).measurable
  have e : muP ℚ (Fin r) = ENNReal.ofReal (Real.exp (lnd h)) • (muP ℚ (Fin r)).map (h.val *ᵥ ·) := Measure.ext_of_lintegral _ fun F hF => by
    rw [lintegral_smul_measure, lintegral_map hF m]
    exact Growth.RootExchange₄.subst hF h
  constructor
  · rw [e]
    exact ((integrable_map_measure c.aestronglyMeasurable m.aemeasurable).2 i).smul_measure ENNReal.ofReal_ne_top
  · conv_lhs => rw [e]
    rw [integral_smul_measure, integral_map m.aemeasurable c.aestronglyMeasurable, ENNReal.toReal_ofReal (Real.exp_pos _).le, real_smul]

theorem first_eq (hr : 1 ≤ r) {Φ : Fn (r + 1)} {h : G ℚ r} {a : (Fin r → Ad ℚ) → ℂ} (c : Continuous a) (i : Integrable a (muP ℚ (Fin r)))
    (e : ∀ y, Φ (RankinSelbergDefinitions.col r y * up r.le_succ h) = ∑' ξ : Fin r → ℚ, a (h.inv *ᵥ (y + ra ξ))) :
    firstStep Φ h = Real.exp (lnd h) * ∫ y, psi (lastRow₄ h ⬝ᵥ (-y)) * a y ∂muP ℚ (Fin r) := by
  have he : (⟨r - 1, by omega⟩ : Fin r).val + 1 = r := by simp only; omega
  set f : (Fin r → Ad ℚ) → ℂ := fun z => a (h.inv *ᵥ z) * conj (psi (lastEntry z)) with hf
  have cf : Continuous f := (c.comp (by fun_prop)).mul (continuous_conj.comp (psi_cont.comp continuous_systemOfFunctions))
  have e1 : (fun y => f (h.val *ᵥ y)) = fun y => psi (lastRow₄ h ⬝ᵥ (-y)) * a y := funext fun y => by
    simp only [hf]
    rw [mulVec_mulVec, h.inv_val, one_mulVec, dotProduct_neg, psi_neg, mul_comm, lastRow₄, systemOfFunctions_eq_last he, systemOfFunctions_eq_last he]; rfl
  obtain ⟨i1, i2⟩ := subst h cf (by rw [e1]; exact i.bdd_mul (c := 1) (psi_cont.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun y => (psi_norm _).le))
  rw [← e1, ← i2, ← unfold cf i1, firstStep, RankinSelbergDefinitions.step]
  congr 1
  funext x
  rw [e, ← tsum_mul_right]
  refine tsum_congr fun ξ => ?_
  simp only [hf, systemOfFunctions_eq_last he, map_one, one_mul, Pi.add_apply, ra, (adelic_analysis_additive_character ℚ).1, (adelic_analysis_additive_character ℚ).2.2.2.1, mul_one]

theorem test_mul (hr : 1 ≤ r) {𝒯 : Set (Class r)} {f : Fn r} (h : Test 𝒯 f) {ρ : ℝ → ℂ} (c : Continuous ρ) {M : ℝ} (b : ∀ g, ‖ρ (lnd g) * f g‖ ≤ M) :
    Test 𝒯 fun g => ρ (lnd g) * f g := by
  have i : IsInvariantRationalUnipotentFromRow r fun g => ρ (lnd g) * f g := fun γ g e => by simp only [logDet_rat_mul, h.1.inv γ g e]
  refine ⟨⟨⟨(c.comp continuous_logDet₄).mul h.1.cont, M, b⟩, i⟩, ⟨i, fun j a a' g => ?_⟩, fun t τ hτ φ hφ => ?_⟩
  · have := h.2.1.2 j a a' g
    simp only [avg, logDet_unipotent_mul, integral_const_mul] at this ⊢
    rw [this, mul_zero]
  · have := h.2.2 t τ hτ φ hφ
    simp only [ip, slice, lnd_dia_zr_mul_eq hr, mul_assoc, integral_const_mul] at this ⊢
    rw [this, mul_zero]

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.MajorArcGeometricSide
