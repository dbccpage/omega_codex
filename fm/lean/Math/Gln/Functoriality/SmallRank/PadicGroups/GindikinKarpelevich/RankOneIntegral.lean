import Gln.Functoriality.SmallRank.PadicGroups.Decompositions.IwasawaExponents
import Gln.Functoriality.SmallRank.RepresentationTheory.ClassicalGroupCharacters.CharacterStatements
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
noncomputable section
namespace UnitaryLift.RankOneGindikinKarpelevich
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem exists_poleOrder (r : Fv F v) : ∃ m : ℕ, (‖r‖ ≤ 1 ∧ m = 0) ∨ (‖r‖ = qv v ^ m ∧ 0 < m) := by
  by_cases hr : ‖r‖ ≤ 1
  · exact ⟨0, .inl ⟨hr, rfl⟩⟩
  obtain ⟨m, hm⟩ := exists_norm_zpow (fun e : r = 0 => hr (by simp [e]))
  have m0 : 0 < m := (one_lt_zpow_iff_right₀ (one_lt_residueCard₇ v)).1 (hm ▸ not_le.1 hr)
  lift m to ℕ using m0.le
  exact ⟨m, .inr ⟨by simpa using hm, by omega⟩⟩
def hm (r : Fv F v) : ℕ := (exists_poleOrder r).choose
theorem poleOrder_spec (r : Fv F v) : (‖r‖ ≤ 1 ∧ hm r = 0) ∨ (‖r‖ = qv v ^ hm r ∧ 0 < hm r) := (exists_poleOrder r).choose_spec
theorem hm0 : {r : Fv F v | hm r = 0} = {r | ‖r‖ ≤ 1} := by
  ext r
  rcases poleOrder_spec r with h | h
  · exact ⟨fun _ => h.1, fun _ => h.2⟩
  · have := one_lt_pow₀ (one_lt_residueCard₇ v) h.2.ne'
    exact ⟨fun e => absurd e h.2.ne', fun e => absurd (h.1 ▸ e : qv v ^ hm r ≤ 1) (not_le.2 this)⟩
theorem hm1 (j : ℕ) : {r : Fv F v | hm r = j + 1} = {r | ‖r‖ = qv v ^ ((j + 1 : ℕ) : ℤ)} := by
  ext r
  simp only [Set.mem_ofPred_eq, zpow_natCast]
  rcases poleOrder_spec r with h | h
  · have := one_lt_pow₀ (one_lt_residueCard₇ v) (Nat.succ_ne_zero j)
    exact ⟨fun e => by omega, fun e => absurd h.1 (by rw [e]; exact not_le.2 this)⟩
  · rw [h.1, pow_right_inj₀ (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne']
theorem measurableSet_hm_eq (j : ℕ) : MeasurableSet {r : Fv F v | hm r = j} := by
  cases j with
  | zero => rw [hm0]; exact meas_ball _
  | succ j => rw [hm1]; exact (isClosed_eq continuous_norm continuous_const).measurableSet
theorem vol1_hm_eq_ne_top (j : ℕ) : localFieldHaar v {r | hm r = j} ≠ ⊤ := by
  cases j with
  | zero => rw [hm0, localVolume_unitBall]; simp
  | succ j => rw [hm1, localVolume_sphere]; simp
theorem shell_sum {X : ℂ} (hX : ‖X‖ < 1) : HasSum
    (fun j => ∫ r in {r | hm r = j}, (X / (qv v : ℂ)) ^ hm r ∂localFieldHaar v) ((1 - X / (qv v : ℂ)) / (1 - X)) := by
  have q0 : (qv v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (residueCard_ne_zero₄ v)
  have x1 : 1 - X ≠ 0 := fun e => by rw [← sub_eq_zero.1 e] at hX; simp at hX
  have e : ∀ j, ∫ r in {r | hm r = j}, (X / (qv v : ℂ)) ^ hm r ∂localFieldHaar v =
      ((localFieldHaar v).real {r | hm r = j} : ℂ) * (X / (qv v : ℂ)) ^ j := fun j => by
    rw [setIntegral_congr_fun (g := fun _ => (X / (qv v : ℂ)) ^ j) (measurableSet_hm_eq j) fun r hr => by
      simp only [show hm r = j from hr], setIntegral_const, Complex.real_smul]
  have q1 : 0 ≤ 1 - (qv v)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (one_lt_residueCard₇ v).le)
  have := residueCard_pos₃ v
  simp only [e]
  rw [← hasSum_nat_add_iff' 1]
  convert (hasSum_geometric_of_norm_lt_one hX).mul_left (X * (1 - (qv v : ℂ)⁻¹)) using 1
  · funext j
    rw [hm1, Measure.real, localVolume_sphere, ENNReal.toReal_ofReal (by positivity), zpow_natCast, div_pow]
    push_cast; field_simp; ring
  · rw [Finset.sum_range_one, hm0, Measure.real, localVolume_unitBall]; simp; field_simp; ring
theorem integral_pow_poleOrder {X : ℂ} (hX : ‖X‖ < 1) : Integrable (fun r => (X / (qv v : ℂ)) ^ hm r) (localFieldHaar v) ∧
    ∫ r, (X / (qv v : ℂ)) ^ hm r ∂localFieldHaar v = (1 - X / (qv v : ℂ)) / (1 - X) := by
  have u : ⋃ j, {r : Fv F v | hm r = j} = Set.univ := by ext; simp
  have i : IntegrableOn (fun r => (X / (qv v : ℂ)) ^ hm r) (⋃ j, {r : Fv F v | hm r = j}) (localFieldHaar v) := by
    refine integrableOn_iUnion_of_summable_integral_norm (fun j => ?_) ?_
    · exact (integrableOn_const (C := (X / (qv v : ℂ)) ^ j) (vol1_hm_eq_ne_top j)).congr_fun
        (fun r hr => by simp only [show hm r = j from hr]) (measurableSet_hm_eq j)
    · have := (shell_sum (v := v) (X := (‖X‖ : ℝ)) (by simpa using hX)).summable
      refine (Complex.summable_ofReal.1 (this.congr fun j => ?_))
      rw [← integral_complex_ofReal]
      simp [abs_of_pos (residueCard_pos₃ v)]
  have := hasSum_integral_iUnion measurableSet_hm_eq (fun a b h => Set.disjoint_left.2 fun r x y => h (x.symm.trans y)) i
  rw [u] at i this
  exact ⟨integrableOn_univ.1 i, by simpa using this.unique (shell_sum hX)⟩
end UnitaryLift.RankOneGindikinKarpelevich
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.RankOneGindikinKarpelevich
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem rad_cut {w : ι → ℤ} (hw : Function.Injective w) {a b : ι} (h : w a = w b + 1)
    {u : Matrix ι ι (Fv F v)} (h1 : Rad (w ∘ Equiv.swap a b) u) : Rad w (u * transvection b a (-u b a)) := by
  have ab : a ≠ b := fun e => by rw [e] at h; omega
  have sw : ∀ c, c ≠ a → c ≠ b → (w ∘ Equiv.swap a b) c = w c := fun c x y => by
    simp [Equiv.swap_apply_of_ne_of_ne x y]
  have sa : (w ∘ Equiv.swap a b) a = w b := by simp
  have sb : (w ∘ Equiv.swap a b) b = w a := by simp
  have ne : ∀ {c d}, c ≠ d → w c ≠ w d := fun x y => x (hw y)
  intro c d e
  by_cases da : d = a
  · subst da
    rw [mul_transvection_apply_same]
    by_cases c1 : c = d
    · subst c1; rw [h1 c c le_rfl, h1 c b (by omega), one_apply_ne ab]; simp
    by_cases c2 : c = b
    · subst c2; rw [h1 c c le_rfl, one_apply_ne c1]; simp
    have := ne c1; have := ne c2; have := sw c c1 c2
    rw [h1 c d (by omega), h1 c b (by omega), one_apply_ne c2]; simp
  rw [mul_transvection_apply_of_ne _ _ _ _ da]
  refine h1 c d ?_
  by_cases c1 : c = a
  · subst c1
    by_cases d2 : d = b
    · subst d2; omega
    · rw [sw d da d2]; omega
  by_cases c2 : c = b
  · subst c2
    by_cases d2 : d = c
    · rw [d2]
    · have := ne d2; have := ne da; rw [sw d da d2]; omega
  by_cases d2 : d = b
  · subst d2; rw [sw c c1 c2]; omega
  · rw [sw c c1 c2, sw d da d2]; exact e
theorem T_dec {a b : ι} (ab : a ≠ b) {r : Fv F v} {m : ℕ} (hm : ‖r‖ = qv v ^ m) : ∃ k, IsIntegralMatrix₃ v k ∧ ‖k.det‖ = 1 ∧
    transvection b a r = transvection a b r⁻¹ * UniformizerDiagonal v (Pi.single a (m : ℤ) - Pi.single b (m : ℤ)) * k := by
  have q0 := residueCard_pos₃ v
  have r0 : r ≠ 0 := norm_pos_iff.1 (hm ▸ pow_pos q0 m)
  set δ : ι → ℤ := Pi.single a (m : ℤ) - Pi.single b (m : ℤ)
  have δa : δ a = m := by simp [δ, ab]
  have δb : δ b = -m := by simp [δ, ab.symm]
  refine ⟨UniformizerDiagonal v (-δ) * (transvection a b (-r⁻¹) * transvection b a r), fun i j => ?_, ?_, ?_⟩
  · rw [UniformizerDiagonal, diagonal_mul, norm_mul, norm_unif_zpow, Pi.neg_apply, neg_neg]
    by_cases i1 : i = a
    · subst i1
      rw [transvection_mul_apply_same, δa]
      by_cases j1 : j = i
      · subst j1; simp [transvection, ab.symm, r0]
      by_cases j2 : j = b
      · subst j2; simp [transvection, ab, ab.symm, hm, (pow_pos q0 m).ne']
      · simp [transvection, ab.symm, one_apply, Ne.symm j1, Ne.symm j2]
    rw [transvection_mul_apply_of_ne _ _ _ _ i1]
    by_cases i2 : i = b
    · subst i2
      rw [δb]
      by_cases j1 : j = a
      · subst j1; simp [transvection, ab.symm, hm, (pow_pos q0 m).ne']
      · refine mul_le_one₀ (zpow_le_one_of_nonpos₀ (one_lt_residueCard₇ v).le (by omega)) (norm_nonneg _) ?_
        simpa [transvection, Ne.symm j1] using IsIntegralMatrix₃.one (v := v) i j
    · simpa [δ, i1, i2, transvection, Ne.symm i2] using IsIntegralMatrix₃.one (v := v) i j
  · have : ∑ c, (-δ) c = 0 := by simp [δ, sum_sub_distrib]
    simp only [det_mul, norm_mul, norm_det_DG, this, det_transvection_of_ne _ _ ab, det_transvection_of_ne _ _ ab.symm]
    simp
  · have d : UniformizerDiagonal v δ * UniformizerDiagonal v (-δ) = 1 := by rw [← DG_add_eq_mul, add_neg_cancel, DG_zero_eq_one]
    have s : transvection a b r⁻¹ * transvection a b (-r⁻¹) = 1 := by
      rw [transvection_mul_transvection_same _ _ ab]; simp
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (UniformizerDiagonal v δ), d, Matrix.one_mul, ← Matrix.mul_assoc, s, Matrix.one_mul]
variable (v) in
def chi (w : ι → ℤ) (z : ι → ℂ) (μ : ι → ℤ) : ℂ := (∏ c, z c ^ μ c) * (qv v : ℂ) ^ (-∑ c, w c * μ c)
def Sph (w : ι → ℤ) (z : ι → ℂ) (C : ℂ) (Φ : Matrix ι ι (Fv F v) → ℂ) : Prop :=
  ∀ u μ k, Rad w u → IsIntegralMatrix₃ v k → ‖k.det‖ = 1 → Φ (u * UniformizerDiagonal v μ * k) = C * chi v w z μ
theorem qc0 : (qv v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (residueCard_ne_zero₄ v)
theorem chi_add {w : ι → ℤ} {z : ι → ℂ} (hz : ∀ c, z c ≠ 0) (μ ν) :
    chi v w z (μ + ν) = chi v w z μ * chi v w z ν := by
  simp only [chi, Pi.add_apply, zpow_add₀ (hz _), prod_mul_distrib, mul_add, sum_add_distrib, neg_add,
    zpow_add₀ (qc0 (v := v))]
  ring
theorem chi_single {w : ι → ℤ} {z : ι → ℂ} (a) (m : ℤ) :
    chi v w z (Pi.single a m) = z a ^ m * (qv v : ℂ) ^ (-(w a * m)) := by
  rw [chi, prod_eq_single a (fun c _ h => by simp [h]) (by simp), sum_eq_single a (fun c _ h => by simp [h]) (by simp)]
  simp
theorem chi_delta {w : ι → ℤ} {z : ι → ℂ} (hz : ∀ c, z c ≠ 0) {a b : ι} (h : w a = w b + 1) (m : ℕ) :
    chi v w z (Pi.single a (m : ℤ) - Pi.single b (m : ℤ)) = (z a / z b / (qv v : ℂ)) ^ m := by
  rw [sub_eq_add_neg, ← Pi.single_neg, chi_add hz, chi_single, chi_single, h, mul_mul_mul_comm,
    ← zpow_add₀ qc0, show -((w b + 1) * m) + -(w b * -m) = -(m : ℤ) by ring]
  simp [div_eq_mul_inv, mul_pow]
theorem chi_swap {w : ι → ℤ} {z : ι → ℂ} {a b : ι} (h : w a = w b + 1) (μ) :
    chi v (w ∘ Equiv.swap a b) z μ = chi v w z μ * (qv v : ℂ) ^ (μ a - μ b) := by
  have ab : a ≠ b := fun e => by rw [e] at h; omega
  have : ∀ c, (w ∘ Equiv.swap a b) c * μ c =
      w c * μ c - (if c = a then μ c else 0) + if c = b then μ c else 0 := fun c => by
    by_cases x : c = a
    · subst x; simp [ab, h]; ring
    by_cases y : c = b
    · subst y; simp [ab.symm, h]; ring
    simp [Equiv.swap_apply_of_ne_of_ne x y, x, y]
  simp only [chi, this, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, mul_assoc]
  rw [← zpow_add₀ qc0]; congr 2; ring
theorem iwasawa_rank_one_step {w : ι → ℤ} (hw : Function.Injective w) {a b : ι} (h : w a = w b + 1)
    {u k : Matrix ι ι (Fv F v)} (h1 : Rad (w ∘ Equiv.swap a b) u) (h2 : IsIntegralMatrix₃ v k) (h3 : ‖k.det‖ = 1) (μ) (r) :
    HasIwasawaExponent w (transvection b a r * (u * UniformizerDiagonal v μ * k)) (μ + (Pi.single a (hm ((r + u b a) * (unif v ^ (μ a - μ b)).val) : ℤ) -
      Pi.single b (hm ((r + u b a) * (unif v ^ (μ a - μ b)).val) : ℤ))) := by
  have ab : a ≠ b := fun e => by rw [e] at h; omega
  have r0 : Rad (w ∘ Equiv.swap a b) (transvection b a r * u) := (rad_T (by simp [h]) r).mul h1
  have r1 := rad_cut hw h r0
  rw [transvection_mul_apply_same, h1 a a le_rfl, one_apply_eq, mul_one, add_comm] at r1
  set s := r + u b a
  set U := transvection b a r * u * transvection b a (-s)
  set ρ := s * (unif v ^ (μ a - μ b)).val
  have e1 : transvection b a r * (u * UniformizerDiagonal v μ * k) = U * UniformizerDiagonal v μ * (transvection b a ρ * k) := by
    have t := transvection_mul_uniformizerDiagonal (a := b) (b := a) μ s
    calc _ = transvection b a r * u * (transvection b a (-s) * transvection b a s) * UniformizerDiagonal v μ * k := by
          rw [transvection_mul_transvection_same _ _ ab.symm]; simp [Matrix.mul_assoc]
      _ = U * (transvection b a s * UniformizerDiagonal v μ) * k := by simp only [U, Matrix.mul_assoc]
      _ = _ := by rw [t]; simp only [Matrix.mul_assoc]; rfl
  rcases poleOrder_spec ρ with ⟨x, y⟩ | ⟨x, -⟩
  · exact ⟨U, transvection b a ρ * k, r1, (int_T x).mul h2, by simp [det_transvection_of_ne _ _ ab.symm, h3],
      by simpa [y] using e1⟩
  obtain ⟨k', k1, k2, k3⟩ := T_dec ab x
  have t : transvection a b (ρ⁻¹ * (unif v ^ (μ a - μ b)).val) * UniformizerDiagonal v μ = UniformizerDiagonal v μ * transvection a b ρ⁻¹ := by
    rw [transvection_mul_uniformizerDiagonal, mul_assoc, ← Units.val_mul, ← _root_.zpow_add]; simp
  refine ⟨U * transvection a b (ρ⁻¹ * (unif v ^ (μ a - μ b)).val), k' * k, r1.mul (rad_T (by omega) _), k1.mul h2,
    by simp [k2, h3], ?_⟩
  rw [e1, DG_add_eq_mul, Matrix.mul_assoc U (transvection a b _), ← Matrix.mul_assoc (transvection a b _) (UniformizerDiagonal v μ), t]
  conv_lhs => rw [k3]
  simp only [Matrix.mul_assoc]
theorem Sph.spherical_apply_of_iwasawa {w : ι → ℤ} {z C} {Φ : Matrix ι ι (Fv F v) → ℂ} (H : Sph w z C Φ) {g μ} (h : HasIwasawaExponent w g μ) :
    Φ g = C * chi v w z μ := by
  obtain ⟨u, k, a, b, c, rfl⟩ := h
  exact H u μ k a b c
theorem step {w : ι → ℤ} (hw : Function.Injective w) {a b : ι} (h : w a = w b + 1) {z C}
    {Φ : Matrix ι ι (Fv F v) → ℂ} (H : Sph w z C Φ) (hz : ∀ c, z c ≠ 0) (hX : ‖z a / z b‖ < 1) :
    (∀ g μ, HasIwasawaExponent (w ∘ Equiv.swap a b) g μ → Integrable (fun r => Φ (transvection b a r * g)) (localFieldHaar v)) ∧
    Sph (w ∘ Equiv.swap a b) z (C * ((1 - z a / z b / (qv v : ℂ)) / (1 - z a / z b)))
      fun g => ∫ r, Φ (transvection b a r * g) ∂localFieldHaar v := by
  obtain ⟨i1, i2⟩ := integral_pow_poleOrder (v := v) hX
  have e : ∀ u μ k, Rad (w ∘ Equiv.swap a b) u → IsIntegralMatrix₃ v k → ‖k.det‖ = 1 → ∀ r,
      Φ (transvection b a r * (u * UniformizerDiagonal v μ * k)) = C * chi v w z μ *
        (z a / z b / (qv v : ℂ)) ^ hm ((unif v ^ (μ a - μ b)).val * (r + u b a)) := fun u μ k h1 h2 h3 r => by
    rw [H.spherical_apply_of_iwasawa (iwasawa_rank_one_step hw h h1 h2 h3 μ r), chi_add hz, chi_delta hz h, mul_assoc, mul_comm (r + _)]
  refine ⟨?_, fun u μ k h1 h2 h3 => ?_⟩
  · rintro _ μ ⟨u, k, h1, h2, h3, rfl⟩
    simp only [e u μ k h1 h2 h3]
    refine Integrable.const_mul (Integrable.comp_add_right (f := fun r =>
      (z a / z b / (qv v : ℂ)) ^ hm ((unif v ^ (μ a - μ b)).val * r)) ?_ _) _
    have n := (unif v ^ (μ a - μ b)).ne_zero
    refine ((Homeomorph.mulLeft₀ _ n).measurableEmbedding.integrable_map_iff
      (g := fun r => (z a / z b / (qv v : ℂ)) ^ hm r)).1 ?_
    rw [show (localFieldHaar v).map (Homeomorph.mulLeft₀ _ n) = _ from addHaar_map_mul_left_local (localFieldHaar v) n]
    exact i1.smul_measure (by simp)
  · simp only [e u μ k h1 h2 h3, integral_const_mul]
    rw [integral_add_right_eq_self (fun r => (z a / z b / (qv v : ℂ)) ^ hm ((unif v ^ (μ a - μ b)).val * r)),
      integral_comp_mul_left_local _ (Units.ne_zero _) fun r => (z a / z b / (qv v : ℂ)) ^ hm r, i2, chi_swap h, norm_unif_zpow,
      ← _root_.zpow_neg, neg_neg]
    push_cast; ring
theorem Sph.norm {w : ι → ℤ} {z C} {Φ : Matrix ι ι (Fv F v) → ℂ} (H : Sph w z C Φ) :
    Sph w (fun c => (‖z c‖ : ℝ)) (‖C‖ : ℝ) fun g => (‖Φ g‖ : ℝ) := fun u μ k a b c => by
  simp [H u μ k a b c, chi, abs_of_pos (residueCard_pos₃ v)]
end UnitaryLift.RankOneGindikinKarpelevich
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.RankOneGindikinKarpelevich
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals Sum
theorem mp_update {P E : Type} [Fintype P] [DecidableEq P] [MeasurableSpace E] (μ : P → Measure E) (ν : Measure E)
    [∀ p, SigmaFinite (μ p)] [SigmaFinite ν] (p : P) (h : μ p Set.univ = 1) :
    MeasurePreserving (fun x : (P → E) × E => Function.update x.1 p x.2) ((Measure.pi μ).prod ν)
      (Measure.pi (Function.update μ p ν)) := by
  have : ∀ q, SigmaFinite (Function.update μ p ν q) := fun q => by
    by_cases e : q = p
    · subst e; simpa
    · rw [Function.update_of_ne e]; infer_instance
  refine ⟨measurable_update', (Measure.pi_eq fun s hs => ?_).symm⟩
  have e : (fun x : (P → E) × E => Function.update x.1 p x.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Function.update s p Set.univ) ×ˢ s p := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_prod]
    refine ⟨fun H => ⟨fun q => ?_, by simpa using H p⟩, fun H q => ?_⟩
    · by_cases e : q = p
      · subst e; simp
      · simpa [e] using H q
    · by_cases e : q = p
      · subst e; simpa using H.2
      · simpa [e] using H.1 q
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs), e, Measure.prod_prod, Measure.pi_pi,
    ← mul_prod_erase _ _ (mem_univ p), ← mul_prod_erase _ _ (mem_univ p), Function.update_self,
    Function.update_self, h, one_mul, mul_comm]
  congr 1
  exact prod_congr rfl fun q hq => by simp [ne_of_mem_erase hq]
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {κ : Type} [Fintype κ] [DecidableEq κ]
def low (S : Finset (κ × κ)) (β : κ × κ → Fv F v) : Matrix (κ ⊕ κ) (κ ⊕ κ) (Fv F v) :=
  fromBlocks 1 0 (of fun i j => if (i, j) ∈ S then β (i, j) else 0) 1
theorem low_add (S) (β γ : κ × κ → Fv F v) : low S (β + γ) = low S β * low S γ := by
  simp only [low, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1; ext i j; by_cases h : (i, j) ∈ S <;> simp [h]
theorem low_det (S) (β : κ × κ → Fv F v) : (low S β).det = 1 := by simp [low]
theorem low_int (S) {β : κ × κ → Fv F v} (h : ‖β‖ ≤ 1) : IsIntegralMatrix₃ v (low S β) := by
  rintro (i | i) (j | j)
  · exact IsIntegralMatrix₃.one i j
  · simp [low]
  · by_cases e : (i, j) ∈ S
    · simpa [low, e, -Valued.toNormedField.norm_le_one_iff] using (norm_le_pi_norm β (i, j)).trans h
    · simp [low, e]
  · exact IsIntegralMatrix₃.one i j
theorem low_update_eq_transvection_mul {S : Finset (κ × κ)} {p} (hp : p ∈ S) (β : κ × κ → Fv F v) (r) :
    low S (Function.update β p r) = transvection (inr p.1) (inl p.2) r * low (S.erase p) β := by
  obtain ⟨a, b⟩ := p
  ext c d
  by_cases e : c = inr a
  · subst e
    rw [transvection_mul_apply_same]
    rcases d with d | d
    · by_cases x : d = b
      · subst x; simp [low, hp]
      · simp [low, x, Ne.symm x]
    · simp [low]
  rw [transvection_mul_apply_of_ne _ _ _ _ e]
  rcases c with c | c <;> rcases d with d | d <;> simp_all [low]
def Sw (w : κ ⊕ κ → ℤ) : Finset (κ × κ) := univ.filter fun p => w (inr p.1) < w (inl p.2)
def HasIntervalRange {ι : Type} (w : ι → ℤ) : Prop := ∀ a b, w b < w a → ∃ c, w c = w b + 1
theorem pick {w : κ ⊕ κ → ℤ} (hw : Function.Injective w) (hi : HasIntervalRange w) (e : (Sw w).Nonempty) : ∃ p ∈ Sw w,
    w (inl p.2) = w (inr p.1) + 1 ∧ Sw (w ∘ Equiv.swap (inl p.2) (inr p.1)) = (Sw w).erase p := by
  have : ∃ p : κ × κ, w (inl p.2) = w (inr p.1) + 1 := by
    obtain ⟨⟨i, j⟩, h1, h2⟩ := exists_min_image _ (fun p : κ × κ => w (inl p.2) - w (inr p.1)) e
    have h3 : w (inr i) < w (inl j) := (mem_filter.1 h1).2
    obtain ⟨c | c, hc⟩ := hi _ _ h3
    · exact ⟨(i, c), hc⟩
    · have n : w (inr c) ≠ w (inl j) := fun x => by simpa using hw x
      have := h2 (c, j) (mem_filter.2 ⟨mem_univ _, by simp only; omega⟩)
      simp only at this; omega
  obtain ⟨⟨i, j⟩, h⟩ := this
  simp only at h
  refine ⟨(i, j), mem_filter.2 ⟨mem_univ _, by simp only; omega⟩, h, ?_⟩
  ext ⟨c, d⟩
  have n1 : w (inr c) ≠ w (inl j) := fun x => by simpa using hw x
  have n2 : w (inr i) ≠ w (inl d) := fun x => by simpa using hw x
  have n3 : c ≠ i → w (inr c) ≠ w (inr i) := fun y x => y (by simpa using hw x)
  have n4 : d ≠ j → w (inl d) ≠ w (inl j) := fun y x => y (by simpa using hw x)
  by_cases x : c = i <;> by_cases y : d = j <;> simp [Sw, Equiv.swap_apply_def, x, y] <;>
    (try have := n3 x) <;> (try have := n4 y) <;> omega
variable (v) in
def ms (S : Finset (κ × κ)) (p : κ × κ) : Measure (Fv F v) := if p ∈ S then localFieldHaar v else Measure.dirac 0
instance (S : Finset (κ × κ)) (p) : SigmaFinite (ms v S p) := by unfold ms; split_ifs <;> infer_instance
theorem low_cont {w z C} {Φ : Matrix (κ ⊕ κ) (κ ⊕ κ) (Fv F v) → ℂ} (H : Sph w z C Φ) {S}
    (h : ∀ β : κ × κ → Fv F v, ∃ μ, HasIwasawaExponent w (low S β) μ) : Continuous fun β => Φ (low S β) := by
  refine continuous_iff_continuousAt.2 fun β => (continuousAt_const (y := Φ (low S β))).congr ?_
  filter_upwards [Metric.closedBall_mem_nhds β one_pos] with γ hγ
  obtain ⟨μ, u, k, a, b, c, e⟩ := h β
  rw [show γ = β + (γ - β) by abel, low_add, e, Matrix.mul_assoc _ k, H u μ k a b c,
    H u μ _ a (b.mul (low_int S (mem_closedBall_iff_norm.1 hγ))) (by simp [low_det, c])]
theorem gindikinKarpelevich_prod_crossInversionSet (N : ℕ) : ∀ w : κ ⊕ κ → ℤ, Function.Injective w → HasIntervalRange w → (Sw w).card = N →
    (∀ β : κ × κ → Fv F v, ∃ μ, HasIwasawaExponent w (low (Sw w) β) μ) ∧
    ∀ z C (Φ : Matrix (κ ⊕ κ) (κ ⊕ κ) (Fv F v) → ℂ), Sph w z C Φ → (∀ c, z c ≠ 0) →
      (∀ p ∈ Sw w, ‖z (inl p.2) / z (inr p.1)‖ < 1) →
      Integrable (fun β => Φ (low (Sw w) β)) (Measure.pi (ms v (Sw w))) ∧
      ∫ β, Φ (low (Sw w) β) ∂Measure.pi (ms v (Sw w)) = C * ∏ p ∈ Sw w,
        (1 - z (inl p.2) / z (inr p.1) / (qv v : ℂ)) / (1 - z (inl p.2) / z (inr p.1)) := by
  induction N with
  | zero =>
    intro w hw hi hN
    rw [card_eq_zero.1 hN]
    have l : ∀ β : κ × κ → Fv F v, low ∅ β = 1 := fun β => by
      rw [← fromBlocks_one, low]; congr 1
    have i : HasIwasawaExponent w (1 : Matrix _ _ (Fv F v)) 0 := ⟨1, 1, Rad.one _, IsIntegralMatrix₃.one, by simp, by simp [DG_zero_eq_one]⟩
    refine ⟨fun β => ⟨0, l β ▸ i⟩, fun z C Φ H _ _ => ?_⟩
    have : ∀ p : κ × κ, IsProbabilityMeasure (ms v ∅ p) := fun p => by rw [ms, if_neg (notMem_empty p)]; infer_instance
    simp [l, H.spherical_apply_of_iwasawa i, chi]
  | succ N ih =>
    intro w hw hi hN
    obtain ⟨p, hp, h, hS⟩ := pick hw hi (card_pos.1 (by omega))
    obtain ⟨I1, I2⟩ := ih (w ∘ Equiv.swap (inl p.2) (inr p.1)) (hw.comp (Equiv.injective _))
      (fun a b x => let ⟨c, hc⟩ := hi _ _ x; ⟨Equiv.swap (inl p.2) (inr p.1) c, by simpa using hc⟩)
      (by rw [hS, card_erase_of_mem hp, hN]; rfl)
    rw [hS] at I1 I2
    have J : ∀ β : κ × κ → Fv F v, ∃ μ, HasIwasawaExponent w (low (Sw w) β) μ := fun β => by
      obtain ⟨μ, u, k, a, b, c, e⟩ := I1 β
      have := low_update_eq_transvection_mul hp β (β p)
      rw [Function.update_eq_self, e] at this
      exact ⟨_, this ▸ iwasawa_rank_one_step hw h a b c μ _⟩
    refine ⟨J, fun z C Φ H hz hX => ?_⟩
    have mp := mp_update (ms v ((Sw w).erase p)) (localFieldHaar v) p (by simp [ms])
    have em : Function.update (ms v ((Sw w).erase p)) p (localFieldHaar v) = ms v (Sw w) := funext fun q => by
      by_cases e : q = p
      · subst e; simp [ms, hp]
      · simp [ms, e]
    simp only [em] at mp
    have cm := (low_cont H J).aestronglyMeasurable (μ := Measure.pi (ms v (Sw w)))
    obtain ⟨s1, s2⟩ := step hw h H hz (hX p hp)
    have nX : ∀ q ∈ Sw w, ‖((‖z (inl q.2)‖ : ℝ) : ℂ) / (‖z (inr q.1)‖ : ℝ)‖ < 1 := fun q hq => by simpa using hX q hq
    have nz : ∀ c, ((‖z c‖ : ℝ) : ℂ) ≠ 0 := fun c => by simp [hz]
    have t := (I2 _ _ _ (step hw h H.norm nz (nX p hp)).2 nz fun q hq => nX q (mem_of_mem_erase hq)).1
    have ig : Integrable ((fun β => Φ (low (Sw w) β)) ∘ fun x : (κ × κ → Fv F v) × Fv F v =>
        Function.update x.1 p x.2) ((Measure.pi (ms v ((Sw w).erase p))).prod (localFieldHaar v)) := by
      refine (integrable_prod_iff (cm.comp_measurePreserving mp)).2 ⟨.of_forall fun β => ?_, ?_⟩
      · obtain ⟨μ, hμ⟩ := I1 β
        simpa only [Function.comp, low_update_eq_transvection_mul hp] using s1 _ μ hμ
      · simp only [integral_complex_ofReal] at t
        simpa only [Function.comp, low_update_eq_transvection_mul hp, RCLike.re_to_complex, Complex.ofReal_re] using t.re
    refine ⟨(mp.integrable_comp cm).1 ig, ?_⟩
    rw [← mp.map_eq] at cm
    have := integral_map mp.measurable.aemeasurable cm
    rw [mp.map_eq] at this
    rw [this]
    refine (integral_prod _ ig).trans ?_
    simp only [Function.comp, low_update_eq_transvection_mul hp]
    rw [(I2 _ _ _ s2 hz fun q hq => hX q (mem_of_mem_erase hq)).2, ← mul_prod_erase _ _ hp, mul_assoc]
end UnitaryLift.RankOneGindikinKarpelevich
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Finset
noncomputable section
namespace UnitaryLift
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals Sum
namespace RankOneGindikinKarpelevich
variable {K : Type} [Field K] [NumberField K] {w : Pl K} {n : ℕ}
def w0 (n : ℕ) : Fin n ⊕ Fin n → ℤ := Sum.elim (fun i => (n : ℤ) - i) fun i => (i : ℤ) - n + 1
theorem w0_inj : Function.Injective (w0 n) := by
  rintro (a | a) (b | b) h <;> simp only [w0, elim_inl, elim_inr] at h <;> have := a.2 <;> have := b.2
  · congr 1; ext; omega
  · omega
  · omega
  · congr 1; ext; omega
theorem intv_w0 : HasIntervalRange (w0 n) := by
  intro a b h
  have ha : w0 n a ≤ n := by rcases a with a | a <;> have := a.2 <;> simp [w0] <;> omega
  have hb : -(n : ℤ) < w0 n b := by rcases b with a | a <;> have := a.2 <;> simp [w0] <;> omega
  generalize w0 n b = m at *
  by_cases x : 0 ≤ m
  · exact ⟨inl ⟨(n - m - 1).toNat, by omega⟩, by simp only [w0, elim_inl]; omega⟩
  · exact ⟨inr ⟨(n + m).toNat, by omega⟩, by simp only [w0, elim_inr]; omega⟩
theorem w0_S : Sw (w0 n) = univ := by
  refine filter_true_of_mem fun p _ => ?_
  have := p.1.2; have := p.2.2; simp only [w0, elim_inl, elim_inr]; omega
theorem w0_rad {u : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Fv K w)} (h : Rad (w0 n) u) : Rad (wtB n) u := by
  intro a b e
  refine h a b ?_
  rcases a with a | a <;> rcases b with b | b <;> have := a.2 <;> have := b.2 <;>
    simp only [w0, wtB, elim_inl, elim_inr] at e ⊢ <;> omega
theorem chi_w0 (y y' : Fin n → ℂ) (l : Fin n ⊕ Fin n → ℤ) :
    chi w (w0 n) (Sum.elim (fun i => y i * (qv w ^ (1 / 2 : ℝ) : ℝ)) fun i => (y' i)⁻¹ * (qv w ^ (1 / 2 : ℝ) : ℝ)) l =
      ∏ i, y i ^ l (inl i) * y' i ^ (-l (inr i)) *
        (qv w ^ (-((n : ℝ) - i - 1 / 2) * (l (inl i) + (-l (inr i) : ℤ))) : ℝ) := by
  have q := residueCard_pos₃ w
  have z : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ), (qv w : ℂ) ^ (∑ i ∈ s, f i) = ∏ i ∈ s, (qv w : ℂ) ^ f i := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | insert a s h ih => rw [prod_insert h, sum_insert h, ← ih, zpow_add₀ qc0]
  rw [chi, Fintype.prod_sum_type, Fintype.sum_sum_type, ← sum_add_distrib, ← sum_neg_distrib, z, ← prod_mul_distrib,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [elim_inl, elim_inr, w0, mul_zpow, _root_.inv_zpow', ← Complex.ofReal_zpow, ← Real.rpow_intCast,
    ← Real.rpow_mul q.le]
  rw [mul_mul_mul_comm, mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add q, ← Real.rpow_add q]
  congr 3; push_cast; ring
end RankOneGindikinKarpelevich
open RankOneGindikinKarpelevich
theorem gindikinKarpelevichSiegelParabolic_holds : GindikinKarpelevichSiegelParabolic := by
  intro K _ _ w n y y' F hy hX hF
  classical
  let Φ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Fv K w) → ℂ := fun g => if h : IsUnit g then F h.unit else 0
  have hΦ : ∀ g : GL (Fin n ⊕ Fin n) (Fv K w), Φ g.val = F g := fun g => by simp [Φ]
  have un : ∀ {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Fv K w)}, 0 < ‖g.det‖ → IsUnit g := fun h =>
    (isUnit_iff_isUnit_det _).2 (norm_pos_iff.1 h).isUnit
  have s0 : ((qv w ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (residueCard_pos₃ w) _).ne'
  have H : Sph (w0 n) (Sum.elim (fun i => y i * (qv w ^ (1 / 2 : ℝ) : ℝ))
      fun i => (y' i)⁻¹ * (qv w ^ (1 / 2 : ℝ) : ℝ)) 1 Φ := fun u l k a b c => by
    obtain ⟨u, rfl⟩ := un (g := u) (by simp [a.det])
    obtain ⟨k, rfl⟩ := un (g := k) (by simp [c])
    obtain ⟨t, ht⟩ := un (g := UniformizerDiagonal w l) (by rw [norm_det_DG]; exact zpow_pos (residueCard_pos₃ w) _)
    rw [← ht, ← Units.val_mul, ← Units.val_mul, hΦ, chi_w0, one_mul]
    refine hF u (mem_unipotentRadicalGL.2 (w0_rad a)) (fun i => l (inl i)) (fun i => -l (inr i)) t k (mem_integralGL_iff_norm_det.2 ⟨b, c⟩) ?_
    rw [ht, UniformizerDiagonal]; congr 1; funext a; rcases a with a | a <;> simp
  have ez : ∀ i j, y i * ((qv w ^ (1 / 2 : ℝ) : ℝ) : ℂ) / ((y' j)⁻¹ * (qv w ^ (1 / 2 : ℝ) : ℝ)) = y i * y' j :=
    fun i j => by have := (hy j).2; field_simp
  have G := (gindikinKarpelevich_prod_crossInversionSet _ (w0 n) w0_inj intv_w0 rfl).2 _ _ _ H
    (by rintro (i | i)
        · exact mul_ne_zero (hy i).1 s0
        · exact mul_ne_zero (inv_ne_zero (hy i).2) s0)
    (fun p _ => by simp only [elim_inl, elim_inr, ez]; exact hX _ _)
  simp only [w0_S, elim_inl, elim_inr, ez, one_mul, Fintype.prod_prod_type] at G
  rw [prod_comm, show ms w (univ : Finset (Fin n × Fin n)) = fun _ => localFieldHaar w from funext fun p => by simp [ms]] at G
  letI : MeasurableSpace (Fin n → Fin n → Fv K w) := borel _
  haveI : BorelSpace (Fin n → Fin n → Fv K w) := ⟨rfl⟩
  let e : (Fin n × Fin n → Fv K w) ≃ₜ+ (Fin n → Fin n → Fv K w) :=
    { toFun := fun β i j => β (i, j)
      invFun := fun b p => b p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have eb : {b : Fin n → Fin n → Fv K w | ‖b‖ ≤ 1} = Metric.closedBall 0 1 := Set.ext fun _ => mem_closedBall_zero_iff.symm
  obtain ⟨h1, h2⟩ := normalizedAddHaar_spec (B := {b : Fin n → Fin n → Fv K w | ‖b‖ ≤ 1}) (eb ▸ isCompact_closedBall _ _) le_rfl (by
    rw [eb, (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).interior_eq]; exact ⟨0, by simp⟩)
  have h3 := e.isAddHaarMeasure_map (Measure.pi fun _ => localFieldHaar w)
  have h4 : (Measure.pi fun _ => localFieldHaar w).map e {b | ‖b‖ ≤ 1} = 1 := by
    rw [Measure.map_apply (f := e) e.continuous.measurable (meas_ball _)]
    have := pi_box (v := w) (fun _ : Fin n × Fin n => 0)
    simp only [zpow_zero, sum_const_zero, ENNReal.ofReal_one] at this
    rw [← this]; congr 1; ext β
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, pi_norm_le_iff_of_nonneg zero_le_one, Prod.forall]
    rfl
  have me := e.toHomeomorph.measurableEmbedding
  have l : ∀ β, Φ (low univ β) = F (lowerBlockUnipotent₃ (e β)) := fun β => by rw [← hΦ]; simp only [low, mem_univ, if_true]; rfl
  rw [addHaar_unique _ _ (h2.trans h4.symm) (by simp [h4]) (by simp [h4])]
  simp only [l] at G
  exact ⟨me.integrable_map_iff.2 G.1, (me.integral_map _).trans G.2⟩
end UnitaryLift
end
end
