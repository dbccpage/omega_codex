import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.RealFunctions
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Growth
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Algebraicity

namespace FiniteCoverTheory.Rep.HasRules
open GaussianFoundations Set Real Filter Isolation Poles
open Complex (reLm imLm I)
open scoped ComplexConjugate IntermediateField
variable {Z : Flow} {Λ : Local Z} {R : Rep Z} (h : R.HasRules Λ)

theorem exists_over (φ) (part : φ = reLm ∨ φ = imLm := by simp) : ∃ E : Subfield ℝ, NumberField E ∧ (h.setting φ).Over E := by
  refine Setting.exists_over fun z => (em' (z ∈ R.H)).imp (fun m => by simp [tr, theta_eq_zero m]) fun m => ?_
  have ne : (0 : ℂ) ∉ (R.Θ z).charpoly.roots := by
    rw [← Multiset.prod_eq_zero_iff, ← Matrix.det_eq_prod_roots_charpoly]
    simpa [Θ, m] using (Matrix.UnitaryGroup.det_isUnit (R.ρ ⟨z, m⟩)).ne_zero
  simp only [setting_f, tr_pow m]
  generalize (R.Θ z).charpoly.roots = s at ne
  induction s using Multiset.induction with
  | empty => simp [← Pi.zero_def]
  | cons α s ih =>
    rw [Multiset.mem_cons, not_or] at ne
    have a : (α ^ ·) ∈ geometric := Submodule.subset_span ⟨.mk0 α (Ne.symm ne.1), rfl⟩
    have b : (fun r : ℕ => conj (α ^ r)) ∈ geometric := Submodule.subset_span ⟨.mk0 (conj α) (by simpa using Ne.symm ne.1), by simp⟩
    simp only [Multiset.map_cons, Multiset.sum_cons, map_add, Complex.ofReal_add]
    refine geometric.add_mem ?_ (ih ne.2)
    obtain rfl | rfl := part
    · convert geometric.smul_mem ⟨2⁻¹, inv_mem (ofNat_mem _ 2)⟩ (add_mem a b) using 2
      exact (Complex.re_eq_add_conj _).trans (div_eq_inv_mul ..)
    · convert geometric.smul_mem ⟨(2 * I)⁻¹, inv_mem (mul_mem (ofNat_mem _ 2) (Complex.isIntegral_I ℚ))⟩ (sub_mem a b) using 2
      exact (Complex.im_eq_sub_conj _).trans (div_eq_inv_mul ..)

include h

theorem isRational : R.IsRational Λ := by
  have key (φ) (part : φ = reLm ∨ φ = imLm) : ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ ∀ p ∈ Λ.good, ∀ z, Λ.IsPower p z → (φ (R.tr z) : ℂ) ∈ E := by
    obtain ⟨E, _, o⟩ := h.exists_over φ part
    let i := (Complex.ofRealHom.comp E.subtype).toRatAlgHom
    exact ⟨i.fieldRange, i.toLinearMap.finiteDimensional_range, fun p g z w => ⟨⟨_, o p g z w⟩, rfl⟩⟩
  obtain ⟨E, _, re⟩ := key _ (.inl rfl)
  obtain ⟨F, _, im⟩ := key _ (.inr rfl)
  have := IntermediateField.adjoin.finiteDimensional (Complex.isIntegral_I ℚ)
  let G : IntermediateField ℚ ℂ := E ⊔ (F ⊔ ℚ⟮I⟯)
  obtain ⟨a, b, c⟩ : E ≤ G ∧ F ≤ G ∧ ℚ⟮I⟯ ≤ G := by rw [← sup_le_iff, ← sup_le_iff]
  refine ⟨G.toSubfield, .of_module_finite ℚ G, fun p g z w => ?_⟩
  rw [← (R.tr z).re_add_im]
  exact G.add_mem (a (re p g z w)) (G.mul_mem (b (im p g z w)) (c (IntermediateField.mem_adjoin_simple_self ℚ I)))

theorem isIntegral (a : R.a = 0) : R.IsIntegral Λ := by
  obtain ⟨_, _, re⟩ := h.exists_over reLm
  obtain ⟨_, _, im⟩ := h.exists_over imLm
  refine isIntegral_of_den fun p good ε e => ?_
  obtain ⟨D, D0, re⟩ := re.den_powers a good
  obtain ⟨D', D0', im⟩ := im.den_powers a good
  filter_upwards [re, im, (tendsto_natCast_atTop_atTop.const_mul_atTop e).eventually_ge_atTop (log (D * D' : ℕ))] with r re im l z c
  have x := (den_dvd_iff.1 ((re z c).mul_right D')).algebraMap (B := ℂ)
  have y := (den_dvd_iff.1 ((im z c).mul_left D)).algebraMap (B := ℂ)
  refine ⟨_, Nat.mul_pos D0 D0', l, ?_⟩
  convert x.add (y.mul (Complex.isIntegral_I ℤ))
  simp [Complex.ext_iff]

theorem isBounded (a : R.a = 0) : R.IsBounded Λ := by
  have key (φ) (part : φ = reLm ∨ φ = imLm) : ∀ᶠ C : ℝ in atTop, ∀ᶠ p in cofinite, ∀ σ : ℂ →+* ℂ, ∃ K, ∀ z, Λ.IsPower p z →
      ‖σ (φ (R.tr z))‖ ≤ K * exp (C * Z.pos z) := by
    obtain ⟨_, _, o⟩ := h.exists_over φ part
    obtain ⟨C, one, m⟩ := o.proposition114 a
    filter_upwards [eventually_ge_atTop (2 * log C)] with C' l
    refine (Setting.growth one m).mono fun p g σ => ?_
    obtain ⟨K, K0, x⟩ := g (conjForm σ 1)
    obtain ⟨K', K0', y⟩ := g (conjForm σ I)
    refine ⟨K + K', fun z w => (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
    have : 0 ≤ Z.pos z := by obtain ⟨r, -, c⟩ := w; rw [pos_of_isConj_pow c]; positivity
    grw [← l, add_mul]
    simpa [conjForm_apply] using add_le_add (x z w) (y z w)
  obtain ⟨C, re, im⟩ := ((key _ (.inl rfl)).and (key _ (.inr rfl))).exists
  refine isBounded_of_traces (C := C) ?_
  filter_upwards [re, im] with p re im σ
  obtain ⟨K, x⟩ := re σ
  obtain ⟨K', y⟩ := im σ
  have : ‖σ I‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (n := 4) (by simp [← map_pow]) (by norm_num)
  refine ⟨K + K', fun z w => ?_⟩
  rw [← (R.tr z).re_add_im, map_add, map_mul, add_mul]
  exact norm_add_le_of_le (x z w) (by simpa [this] using y z w)

theorem notIsolated (a : R.a = 0) (real : R.IsReal) : R.NotIsolated Λ := by
  obtain ⟨_, _, o⟩ := h.exists_over reLm
  obtain ⟨C, one, m⟩ := o.proposition114 a
  obtain ⟨C', pos', zero⟩ := exists_typical_zero
  have pos : 0 < C := by linarith
  have e (z) : ((h.setting reLm).f z : ℂ) = R.tr z := by simp [Complex.ext_iff, real.im]
  refine fun σ => ⟨C + C', .of_typical (by positivity) (fun _ _ => norm_nonneg _) (m.mono fun p m r r0 => ?_)⟩
  by_cases z : σ (R.tr (Λ.cls p ^ r)) = 0
  · exact (zero _ (fun _ => norm_nonneg _) _ (by positivity)).mono pos' (by linarith) (by rw [z]; simp)
  have := (m (Λ.cls p ^ r) ⟨r, r0, .refl _⟩ (conjForm σ _) (by rw [conjForm_apply, inv_mul_cancel₀ (e _ ▸ z)]; simp)).typical pos fun x y c => by
    obtain ⟨g, rfl⟩ := isConj_iff.1 c
    simp [tr_conj (real.mem g)]
  simp only [e, pos_of_isConj_pow (.refl (Λ.cls p ^ r)), setting_Λ, pow_one] at this ⊢
  exact this.mono pos (by linarith) (by gcongr; linarith)

end FiniteCoverTheory.Rep.HasRules
