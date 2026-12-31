import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.SplitObjects
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedVector
open LocalCorrespondence LocalCorrespondence.LF

variable {x : LocalCorrespondence.LF}

theorem q1 (x : LocalCorrespondence.LF) : 1 < (x.q : ℝ) := SymplecticTransfer.one_lt_residueCard₇ (v := x.v)

theorem npi (D : Ms x) : ‖D.ϖ.val‖ = (x.q : ℝ)⁻¹ := by
  have := SymplecticTransfer.norm_of_val x.v D.unif
  rw [_root_.zpow_neg_one] at this
  exact this

theorem nzp (D : Ms x) (k : ℤ) : ‖((D.ϖ ^ k : x.Kˣ) : x.K)‖ = (x.q : ℝ) ^ (-k) := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, npi, _root_.inv_zpow']

theorem exists_norm_eq_zpow₂ {a : x.K} (h : a ≠ 0) : ∃ k : ℤ, ‖a‖ = (x.q : ℝ) ^ k := SymplecticTransfer.exists_norm_zpow h

def IsUnramifiedAddChar (ψ : AddChar x.K Circle) : Prop :=
  (∀ a : x.K, ‖a‖ ≤ 1 → ψ a = 1) ∧ ∃ a : x.K, ‖a‖ ≤ x.q ∧ ψ a ≠ 1

theorem measurableSet_norm_le (r : ℝ) : MeasurableSet {a : x.K | ‖a‖ ≤ r} := by
  have : BorelSpace x.K := ⟨rfl⟩
  exact (isClosed_le continuous_norm continuous_const).measurableSet

open SymplecticTransfer AdelicSymplecticBasics in
theorem hstep {F : Type} [Field F] [NumberField F] {v : Pl F} (μ : Measure (Fv F v)) [μ.IsAddHaarMeasure] :
    μ {a | ‖a‖ ≤ 1} = ENNReal.ofReal (qv v) * μ {a | ‖a‖ ≤ (qv v)⁻¹} := by
  have mb : ∀ r : ℝ, MeasurableSet {a : Fv F v | ‖a‖ ≤ r} := fun r =>
    (isClosed_le continuous_norm continuous_const).measurableSet
  obtain ⟨R, hc, h1, h2, h3⟩ := exists_reps v
  have e : {a : Fv F v | ‖a‖ ≤ 1} = ⋃ r ∈ R, (fun a => -r + a) ⁻¹' {a | ‖a‖ ≤ (qv v)⁻¹} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, ← norm_lt_one_iff, neg_add_eq_sub]
    exact ⟨fun h => let ⟨r, p, p'⟩ := h3 a h; ⟨r, p, p'⟩, fun ⟨r, p, p'⟩ => by
      simpa using norm_add_le_of_le_local p'.le (h1 r p)⟩
  rw [e, measure_biUnion_finset]
  · simp only [measure_preimage_add, Finset.sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, hc]
  · intro r hr r' hr' hne
    refine Set.disjoint_left.2 fun a p p' => hne (h2 r hr r' hr' ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, ← norm_lt_one_iff, neg_add_eq_sub] at p p'
    rw [norm_sub_rev] at p
    simpa using norm_add_lt_of_lt_local p p'
  · exact fun r _ => (mb _).preimage (measurable_const_add _)

open SymplecticTransfer AdelicSymplecticBasics in
theorem hball {F : Type} [Field F] [NumberField F] {v : Pl F} (μ : Measure (Fv F v)) [μ.IsAddHaarMeasure] (k : ℤ) :
    μ {a | ‖a‖ ≤ qv v ^ k} = ENNReal.ofReal (qv v ^ k) * μ {a | ‖a‖ ≤ 1} := by
  have q := residueCard_pos₃ v
  have mb : ∀ r : ℝ, MeasurableSet {a : Fv F v | ‖a‖ ≤ r} := fun r =>
    (isClosed_le continuous_norm continuous_const).measurableSet
  have step : ∀ k : ℤ, μ {a | ‖a‖ ≤ qv v ^ k} =
      ENNReal.ofReal (qv v) * μ {a | ‖a‖ ≤ qv v ^ (k - 1)} := fun k => by
    let e := DistribMulAction.toAddEquiv (Fv F v) (unif v ^ k)
    have he : Continuous e := continuous_const_smul (unif v ^ k)
    have := e.isAddHaarMeasure_map μ he (continuous_const_smul (unif v ^ k)⁻¹)
    have h := hstep (μ.map e)
    rw [Measure.map_apply he.measurable (mb _), Measure.map_apply he.measurable (mb _)] at h
    have hn : ∀ a, ‖e a‖ = ‖a‖ / qv v ^ k := fun a => by
      change ‖(unif v ^ k).val * a‖ = _
      rw [norm_mul, norm_unif_zpow, _root_.zpow_neg, inv_mul_eq_div]
    convert h using 2
    · ext a; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hn, div_le_one (zpow_pos q k)]
    · congr 1; ext a; simp [hn, div_le_iff₀ (zpow_pos q k), zpow_sub_one₀ q.ne', mul_comm]
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [step, add_sub_cancel_right, ih, ← mul_assoc, ← ENNReal.ofReal_mul q.le, zpow_add_one₀ q.ne',
      mul_comm (qv v)]
  | pred k ih =>
    rw [step] at ih
    rw [← ENNReal.mul_right_inj (a := ENNReal.ofReal (qv v)) (by simpa) (by simp), ih, ← mul_assoc,
      ← ENNReal.ofReal_mul q.le, zpow_sub_one₀ q.ne']
    congr 2; field_simp

theorem dx_unit_ball_eq_one (D : Ms x) (h : IsUnramifiedAddChar D.ψ) : D.dx {a | ‖a‖ ≤ 1} = 1 := by
  have dual : {b : x.K | ∀ a, ‖a‖ ≤ 1 → D.ψ (a * b) = 1} = {b | ‖b‖ ≤ 1} := by
    ext b
    refine ⟨fun hb => ?_, fun hb a ha => h.1 _ (by rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb)⟩
    by_contra l
    change ¬ ‖b‖ ≤ 1 at l
    have b0 : b ≠ 0 := fun e => l (by simp [e])
    obtain ⟨k, hk⟩ := exists_norm_eq_zpow₂ b0
    have hk1 : 1 ≤ k := by
      by_contra hk1
      exact l (hk ▸ zpow_le_one_of_nonpos₀ (q1 x).le (by omega))
    obtain ⟨a0, ha0, hn⟩ := h.2
    refine hn ?_
    have := hb (a0 / b) (by
      rw [norm_div, div_le_one (norm_pos_iff.2 b0), hk]
      exact ha0.trans (by simpa using zpow_le_zpow_right₀ (q1 x).le hk1))
    rwa [div_mul_cancel₀ _ b0] at this
  have s := D.self
  rw [dual] at s
  rcases lt_trichotomy (D.dx {a | ‖a‖ ≤ 1}) 1 with l | e | l
  · exact absurd s (ne_of_lt (by simpa using ENNReal.mul_lt_mul l l))
  · exact e
  · exact absurd s (ne_of_gt (by simpa using ENNReal.mul_lt_mul l l))

theorem dx_ball_zpow_eq (D : Ms x) (h : IsUnramifiedAddChar D.ψ) (k : ℤ) :
    D.dx {a | ‖a‖ ≤ (x.q : ℝ) ^ k} = ENNReal.ofReal ((x.q : ℝ) ^ k) := by
  have : D.dx.IsAddHaarMeasure := D.haar
  rw [show {a : x.K | ‖a‖ ≤ (x.q : ℝ) ^ k} = {a : x.K | ‖a‖ ≤ SymplecticTransfer.qv x.v ^ k} from rfl, hball, dx_unit_ball_eq_one D h, mul_one]
  rfl

theorem sfin (D : Ms x) : SigmaFinite D.dx := by
  have : D.dx.IsAddHaarMeasure := D.haar
  have : BorelSpace x.K := ⟨rfl⟩
  infer_instance

theorem one_int (D : Ms x) (h : IsUnramifiedAddChar D.ψ) (k : ℤ) :
    ∫ a, (if ‖a‖ ≤ (x.q : ℝ) ^ k then (1 : ℂ) else 0) ∂D.dx = ((x.q : ℂ) ^ k) := by
  have : BorelSpace x.K := ⟨rfl⟩
  have hm : MeasurableSet {a : x.K | ‖a‖ ≤ (x.q : ℝ) ^ k} := measurableSet_norm_le _
  have e : (fun a : x.K => if ‖a‖ ≤ (x.q : ℝ) ^ k then (1 : ℂ) else 0) =
      Set.indicator {a : x.K | ‖a‖ ≤ (x.q : ℝ) ^ k} (fun _ => 1) := by
    funext a; simp [Set.indicator_apply]
  rw [e, integral_indicator_const _ hm, measureReal_def, dx_ball_zpow_eq D h,
    ENNReal.toReal_ofReal (zpow_nonneg (Nat.cast_nonneg _) _)]
  simp

theorem ult (a b : x.K) {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem char_int (D : Ms x) (h : IsUnramifiedAddChar D.ψ) (k : ℤ) :
    ∫ a, (if ‖a‖ ≤ (x.q : ℝ) ^ k then conj (D.ψ a : ℂ) else 0) ∂D.dx = if k ≤ 0 then (x.q : ℂ) ^ k else 0 := by
  split_ifs with hk
  · rw [← one_int D h k]
    congr 1
    funext a
    split_ifs with ha
    · rw [h.1 a (ha.trans (zpow_le_one_of_nonpos₀ (q1 x).le hk))]; simp
    · rfl
  · obtain ⟨a0, ha0, hn⟩ := h.2
    have hb : ‖a0‖ ≤ (x.q : ℝ) ^ k := ha0.trans (by
      simpa using zpow_le_zpow_right₀ (q1 x).le (show (1 : ℤ) ≤ k by omega))
    have : D.dx.IsAddHaarMeasure := D.haar
    have : BorelSpace x.K := ⟨rfl⟩
    set f : x.K → ℂ := fun a => if ‖a‖ ≤ (x.q : ℝ) ^ k then conj (D.ψ a : ℂ) else 0
    have t : ∀ a, f (a0 + a) = conj (D.ψ a0 : ℂ) * f a := by
      intro a
      have iff : ‖a0 + a‖ ≤ (x.q : ℝ) ^ k ↔ ‖a‖ ≤ (x.q : ℝ) ^ k := by
        constructor
        · intro l
          have := ult (a0 + a) (-a0) l (by rwa [norm_neg])
          rwa [add_comm a0, add_neg_cancel_right] at this
        · exact ult a0 a hb
      simp only [f, iff]
      split_ifs
      · rw [AddChar.map_add_eq_mul, Circle.coe_mul, map_mul]
      · rw [mul_zero]
    have e := integral_add_left_eq_self (μ := D.dx) f a0
    simp only [t, integral_const_mul] at e
    by_contra ne
    have one : conj (D.ψ a0 : ℂ) = 1 := mul_right_cancel₀ ne (e.trans (one_mul _).symm)
    refine hn (Circle.ext ?_)
    simpa using congrArg conj one

def IsIntegralUnitMatrix₂ {n : ℕ} (s : Matrix (Fin n) (Fin n) x.K) : Prop := (∀ i j, ‖s i j‖ ≤ 1) ∧ ‖s.det‖ = 1

theorem det_le {n : ℕ} {s : Matrix (Fin n) (Fin n) x.K} (h : ∀ i j, ‖s i j‖ ≤ 1) : ‖s.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  have : ‖∏ i, s (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simpa [e, Units.smul_def] using this

theorem IsIntegralUnitMatrix₂.mul {n : ℕ} {s t : Matrix (Fin n) (Fin n) x.K} (hs : IsIntegralUnitMatrix₂ s) (ht : IsIntegralUnitMatrix₂ t) : IsIntegralUnitMatrix₂ (s * t) := by
  refine ⟨fun i j => ?_, by rw [det_mul, norm_mul, hs.2, ht.2, mul_one]⟩
  rw [mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun l _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hs.1 i l) (norm_nonneg _) (ht.1 l j)

theorem IsIntegralUnitMatrix₂.inv {n : ℕ} {s : Matrix (Fin n) (Fin n) x.K} (hs : IsIntegralUnitMatrix₂ s) : IsIntegralUnitMatrix₂ s⁻¹ := by
  have d : ‖Ring.inverse s.det‖ = 1 := by rw [Ring.inverse_eq_inv', norm_inv, hs.2, inv_one]
  have a : ∀ i j, ‖s.adjugate i j‖ ≤ 1 := by
    intro i j
    rw [adjugate_apply]
    refine det_le fun a b => ?_
    rw [updateRow_apply]
    split_ifs
    · by_cases e : b = i
      · subst e; simp
      · simp [e]
    · exact hs.1 a b
  refine ⟨fun i j => ?_, by rw [det_nonsing_inv, d]⟩
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, d, one_mul]
  exact a i j

theorem IsIntegralUnitMatrix₂.of_gl {n : ℕ} {h : x.G n} (hh : ∀ i j, ‖h.val i j‖ ≤ 1 ∧ ‖(h⁻¹).val i j‖ ≤ 1) :
    IsIntegralUnitMatrix₂ h.val ∧ IsIntegralUnitMatrix₂ (h⁻¹).val := by
  have a := det_le fun i j => (hh i j).1
  have b := det_le fun i j => (hh i j).2
  have p : ‖h.val.det‖ * ‖(h⁻¹).val.det‖ = 1 := by
    rw [← norm_mul, ← det_mul, Units.mul_inv, det_one, norm_one]
  have a1 : ‖h.val.det‖ = 1 := le_antisymm a (p ▸ mul_le_of_le_one_right (norm_nonneg _) b)
  exact ⟨⟨fun i j => (hh i j).1, a1⟩, fun i j => (hh i j).2, by rw [a1, one_mul] at p; exact p⟩

def sphericalIndicator {n : ℕ} (ω : x.Kˣ →* ℂˣ) (s : Matrix (Fin n) (Fin n) x.K) : ℂ :=
  if h : ∃ z : x.Kˣ, (∀ i j, ‖((z : x.K)⁻¹ • s) i j‖ ≤ 1) ∧ ‖((z : x.K)⁻¹ • s).det‖ = 1
    then (ω h.choose : ℂ) else 0

theorem sphericalIndicator_eq {n : ℕ} (hn : n ≠ 0) {ω : x.Kˣ →* ℂˣ} (hω : ArtinGalois.EllipticWhittakerLocal.IsUnramifiedLocalCharacter ω) {s : Matrix (Fin n) (Fin n) x.K}
    (z : x.Kˣ) (hz : IsIntegralUnitMatrix₂ ((z : x.K)⁻¹ • s)) : sphericalIndicator ω s = (ω z : ℂ) := by
  have h : ∃ z : x.Kˣ, (∀ i j, ‖((z : x.K)⁻¹ • s) i j‖ ≤ 1) ∧ ‖((z : x.K)⁻¹ • s).det‖ = 1 := ⟨z, hz⟩
  rw [sphericalIndicator, dif_pos h]
  set w := h.choose
  have a := h.choose_spec.2
  have b := hz.2
  rw [det_smul, norm_mul, norm_pow, norm_inv, Fintype.card_fin] at a b
  have s0 : ‖s.det‖ ≠ 0 := fun e => by rw [e, mul_zero] at b; exact zero_ne_one b
  have e : ‖(w : x.K)‖⁻¹ ^ n = ‖(z : x.K)‖⁻¹ ^ n := mul_right_cancel₀ s0 (a.trans b.symm)
  have e' := inv_injective ((pow_left_inj₀ (by positivity) (by positivity) hn).1 e)
  have u : ω (w * z⁻¹) = 1 := hω _ (by
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, e', mul_inv_cancel₀ (norm_ne_zero_iff.2 z.ne_zero)])
  rw [map_mul, map_inv, mul_inv_eq_one] at u
  rw [u]

theorem sphericalIndicator_eq_zero {n : ℕ} {ω : x.Kˣ →* ℂˣ} {s : Matrix (Fin n) (Fin n) x.K}
    (hz : ∀ z : x.Kˣ, ¬ IsIntegralUnitMatrix₂ ((z : x.K)⁻¹ • s)) : sphericalIndicator ω s = 0 := by
  rw [sphericalIndicator, dif_neg]
  rintro ⟨z, h⟩
  exact hz z h

theorem sphericalIndicator_biinvariant {n : ℕ} (hn : n ≠ 0) {ω : x.Kˣ →* ℂˣ} (hω : ArtinGalois.EllipticWhittakerLocal.IsUnramifiedLocalCharacter ω) {a b a' b' : Matrix (Fin n) (Fin n) x.K}
    (ha : IsIntegralUnitMatrix₂ a) (hb : IsIntegralUnitMatrix₂ b) (ha' : IsIntegralUnitMatrix₂ a') (hb' : IsIntegralUnitMatrix₂ b') (ea : a' * a = 1) (eb : b * b' = 1)
    (s : Matrix (Fin n) (Fin n) x.K) : sphericalIndicator ω (a * s * b) = sphericalIndicator ω s := by
  have key : ∀ {a b s : Matrix (Fin n) (Fin n) x.K} (z : x.Kˣ), IsIntegralUnitMatrix₂ a → IsIntegralUnitMatrix₂ b → IsIntegralUnitMatrix₂ ((z : x.K)⁻¹ • s) →
      IsIntegralUnitMatrix₂ ((z : x.K)⁻¹ • (a * s * b)) := by
    intro a b s z ha hb hs
    simpa [Matrix.mul_smul, Matrix.smul_mul] using (ha.mul hs).mul hb
  by_cases h : ∃ z : x.Kˣ, IsIntegralUnitMatrix₂ ((z : x.K)⁻¹ • s)
  · obtain ⟨z, hz⟩ := h
    rw [sphericalIndicator_eq hn hω z (key z ha hb hz), sphericalIndicator_eq hn hω z hz]
  · push Not at h
    rw [sphericalIndicator_eq_zero h, sphericalIndicator_eq_zero]
    intro z hz
    have := key z ha' hb' hz
    rw [show a' * (a * s * b) * b' = (a' * a) * s * (b * b') by simp [Matrix.mul_assoc], ea, eb, one_mul, mul_one] at this
    exact h z this

theorem smul_inv {n : ℕ} (z : x.Kˣ) {N : Matrix (Fin n) (Fin n) x.K} (hN : IsUnit N.det) :
    ((z : x.K) • N)⁻¹ = (z : x.K)⁻¹ • N⁻¹ := by
  refine inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ z.ne_zero, one_smul, mul_nonsing_inv _ hN]

theorem sphericalIndicator_inv {n : ℕ} (hn : n ≠ 0) {ω : x.Kˣ →* ℂˣ} (hω : ArtinGalois.EllipticWhittakerLocal.IsUnramifiedLocalCharacter ω) {N : Matrix (Fin n) (Fin n) x.K}
    (hN : IsUnit N.det) : (∀ z : x.Kˣ, IsIntegralUnitMatrix₂ ((z : x.K) • N) → sphericalIndicator ω N⁻¹ = (ω z : ℂ)) ∧
      ((∀ z : x.Kˣ, ¬ IsIntegralUnitMatrix₂ ((z : x.K) • N)) → sphericalIndicator ω N⁻¹ = 0) := by
  refine ⟨fun z hz => sphericalIndicator_eq hn hω z (smul_inv z hN ▸ hz.inv), fun h => sphericalIndicator_eq_zero fun z hz => h z ?_⟩
  have := hz.inv
  rw [← smul_inv z hN, nonsing_inv_nonsing_inv] at this
  · exact this
  · rw [det_smul]; exact (z.isUnit.pow _).mul hN

end ArtinGaloisProofs.SplitUnramifiedVector
