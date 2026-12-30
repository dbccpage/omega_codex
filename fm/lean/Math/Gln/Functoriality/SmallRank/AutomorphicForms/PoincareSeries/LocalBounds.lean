import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LocallyUniformSeries
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeightsAndSections
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)} {s : ℂ}
  {f : M.G → GL (Fin n) (Fv F v) → ℂ}
theorem unipotentLift_zero₂ (M : Mp n v ψ) : M.nt 0 = 1 := by
  rcases (M.ker (M.nt 0)).1 (by rw [M.proj_unipotentLift, siegelUnipotent_zero₂]) with h | h
  · exact h
  · have h1 := M.ω_n 0 (integralIndicatorSchwartz n v) 0
    rw [h, M.weilRep_central_eq_neg] at h1
    simp [integralIndicatorSchwartz, integralVectorIndicator] at h1
    norm_num at h1
theorem det_ne (a : GL (Fin n) (Fv F v)) : a.val.det ≠ 0 := (gl_det_isUnit a).ne_zero
theorem section_leviLift (h : IsSec M P s f) (a) : f (M.mt a) =
    (M.γψ a.val.det * (‖a.val.det‖ : ℂ) ^ (s + (n + 1) / 2)) • rt a (f 1) := by
  have := h.2.2.1 a 0 1
  rwa [unipotentLift_zero₂, mul_one, mul_one] at this
theorem section_transform_apply_eq_norm_det_cpow (h : IsSec M P s f) (Φ : SchwartzBruhatSpace n v) (a) : wPhi M Φ f (mS a) =
    (‖a.val.det‖ : ℂ) ^ (s + 1 + n / 2) * Φ.1 (eA n _ ᵥ* a.val) * f 1 a := by
  have hγ : M.γψ a.val.det ≠ 0 := fun e => by simpa [e] using M.γψ_norm _ (det_ne a)
  have hd : (‖a.val.det‖ : ℂ) ≠ 0 := by simpa using det_ne a
  rw [← M.proj_auxMap_eq, weilWhittakerProduct_proj M Φ h.2.1, M.ω_m, section_leviLift h, Complex.ofReal_cpow (norm_nonneg _),
    show s + 1 + (n : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) + (s + (n + 1) / 2) by push_cast; ring,
    Complex.cpow_add _ (s + (n + 1) / 2) hd]
  simp only [Pi.smul_apply, smul_eq_mul, rightTranslate_apply₂, one_mul]
  field_simp
theorem eq_or_eq_neg_of_proj_eq (h : ∀ x, f (M.zz * x) = -f x) {x y : M.G} (e : M.pr x = M.pr y) :
    f x = f y ∨ f x = -f y := by
  rcases M.eq_or_eq_central_mul_of_proj_eq e with rfl | rfl
  · exact .inl rfl
  · exact .inr (h y)
theorem sec_frame (h : IsSec M P s f) {x : M.G} {b c k} (e : M.pr x = nS b * mS c * k) (a) :
    ‖f x a‖ = ‖c.val.det‖ ^ (s.re + (n + 1) / 2) * ‖f (M.lift k) (a * c)‖ := by
  have e' : M.pr x = M.pr (M.mt c * M.nt (symCongruence (c⁻¹).val b) * M.lift k) := by
    rw [e, map_mul, map_mul, M.proj_auxMap_eq, M.proj_unipotentLift, M.proj_lift₂, siegelUnipotent_mul_siegelLevi]
  have : ‖f x a‖ = ‖f (M.mt c * M.nt (symCongruence (c⁻¹).val b) * M.lift k) a‖ := by
    rcases eq_or_eq_neg_of_proj_eq h.2.1 e' with e | e <;> simp [e]
  rw [this, h.2.2.1]
  simp only [Pi.smul_apply, smul_eq_mul, rightTranslate_apply₂, norm_mul, M.γψ_norm _ (det_ne c), one_mul]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 (det_ne c))]
  congr 2; simp
theorem WBd.neg {b0 C c D} {W : GL (Fin n) (Fv F v) → ℂ} (h : WhittakerSupportBound₂ v b0 C c D W) : WhittakerSupportBound₂ v b0 C c D (-W) :=
  fun μ k hk => by simpa using h μ k hk
theorem wBd_of_sphSec {b0 sg} {f : ℂ → M.G → GL (Fin n) (Fv F v) → ℂ} (h : SphSec M b0 sg f)
    (ho : OddUnram v ψ) (hs : b0 + 1 < sg * s.re) (hz : ∀ x, f s (M.zz * x) = -f s x) (x)
    (hx : M.pr x ∈ Kv n v) : WhittakerSupportBound₂ v b0 1 0 (n * (n - 1) / 2) (f s x) := by
  obtain ⟨W, -, h1, h2⟩ := h
  have hx' : M.pr x ∈ M.K' := (M.good ho).1 ▸ hx
  rcases eq_or_eq_neg_of_proj_eq hz (M.projSection ⟨_, hx'⟩).symm with e | e <;> rw [e, h2 s hs]
  exacts [h1, WBd.neg h1]
theorem exists_iwasawa_decomposition₆ {g κ : GL (Fin n) (Fv F v)} {ν} {t : Fin n → Fv F v} (hν : UpperUni ν)
    (hκ : κ ∈ IntegralGLSubgroup v (Fin n)) (e : g.val = ν * diagonal t * κ.val) :
    ∃ u μ k, UniT u ∧ k ∈ IntegralGLSubgroup v (Fin n) ∧ g = u * tμ n v μ * k ∧ ∀ i, ‖t i‖ = qv v ^ (-μ i) := by
  have hd := det_ne g
  rw [e, det_mul, det_mul, det_diagonal] at hd
  have ht : ∀ i, t i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hd)) i (Finset.mem_univ i)
  choose μ w hw hμ using fun i => exists_unif_zpow (Units.mk0 (t i) (ht i))
  have ht' : ∀ i, t i = (unif v ^ μ i * w i).val := fun i => by rw [← hμ]; rfl
  refine ⟨GeneralLinearGroup.mkOfDetNeZero ν (left_ne_zero_of_mul (left_ne_zero_of_mul hd)), μ,
    dg w * κ, upperUni_iff.1 hν, mul_mem (diagonal_mem_integralGL_iff.2 hw) hκ, ?_, fun i => ?_⟩
  · ext1
    rw [e, ← mul_assoc, mul_assoc _ (tμ n v μ), tμ, ← diagonalGL_mul₂]
    simp only [Units.val_mul, diagonalGL_val, funext ht']; rfl
  · rw [ht', Units.val_mul, norm_mul, hw, mul_one, norm_unif_zpow]
theorem max_zpow {q : ℝ} (hq : 1 < q) (m : ℤ) : max (q ^ (-m)) (q ^ (-m))⁻¹ = q ^ |(m : ℝ)| := by
  rw [← _root_.zpow_neg, neg_neg, ← Real.rpow_intCast, ← Real.rpow_intCast, abs_eq_max_neg, max_comm]
  push_cast
  exact ((Real.strictMono_rpow_of_base_gt_one hq).monotone.map_max).symm
theorem support_and_norm_le_of_wBd {b0 C C' c D} {W : GL (Fin n) (Fv F v) → ℂ} (h : WhittakerSupportBound₂ v b0 C c D W) (hW : IsWhittakerFunctionGL ψ W)
    (hC : ∀ m : ℕ, |C| * (1 + m : ℝ) ^ D ≤ C' * qv v ^ (((n : ℝ) ^ 2 - (n - 1) / 2) * m))
    {g κ : GL (Fin n) (Fv F v)} {ν} {t : Fin n → Fv F v} (hν : UpperUni ν)
    (hκ : κ ∈ IntegralGLSubgroup v (Fin n)) (e : g.val = ν * diagonal t * κ.val) :
    (W g ≠ 0 → ∀ i j : Fin n, (j : ℕ) = i + 1 → ‖t i / t j‖ ≤ qv v ^ c) ∧
    ‖W g‖ ≤ C' * ∏ i, max ‖t i‖ ‖t i‖⁻¹ ^ (b0 + n ^ 2) := by
  obtain ⟨u, μ, k, hu, hk, rfl, ht⟩ := exists_iwasawa_decomposition₆ hν hκ e
  have q1 := one_lt_residueCard₇ v
  have q0 := residueCard_pos₃ v
  obtain ⟨h1, h2⟩ := h μ k hk
  rw [mul_assoc, hW u hu]
  refine ⟨fun h0 i j hij => ?_, ?_⟩
  · rw [norm_div, ht, ht, ← zpow_sub₀ q0.ne']
    exact zpow_le_zpow_right₀ q1.le (by linarith [h1 (right_ne_zero_of_mul h0) i j hij])
  rw [norm_mul, Circle.norm_coe, one_mul]
  refine h2.trans ?_
  have hm := hC (∑ i, (μ i).natAbs)
  have em : ((∑ i, (μ i).natAbs : ℕ) : ℝ) = ∑ i, |(μ i : ℝ)| := by push_cast; simp
  rw [em] at hm
  simp only [ht, max_zpow q1, ← Real.rpow_mul q0.le]
  rw [← Real.rpow_sum_of_pos q0, ← Finset.sum_mul]
  have hδ : δnh v μ ≤ qv v ^ (((n : ℝ) - 1) / 2 * ∑ i, |(μ i : ℝ)|) := by
    rw [δnh, ← Real.rpow_sum_of_pos q0, Finset.mul_sum]
    refine Real.rpow_le_rpow_of_exponent_le q1.le (Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ?_) (abs_nonneg _)
    have : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    constructor <;> linarith
  have hδ0 : 0 ≤ δnh v μ := Finset.prod_nonneg fun _ _ => by positivity
  have m0 : 0 ≤ ∑ i, |(μ i : ℝ)| := by positivity
  generalize ∑ i, |(μ i : ℝ)| = m at *
  rw [show m * (b0 + n ^ 2) = ((n : ℝ) ^ 2 - (n - 1) / 2) * m + (((n : ℝ) - 1) / 2 * m + b0 * m) by ring,
    Real.rpow_add q0, Real.rpow_add q0, ← mul_assoc C']
  calc _ = C * (1 + m) ^ D * (δnh v μ * qv v ^ (b0 * m)) := by ring
    _ ≤ |C| * (1 + m) ^ D * (δnh v μ * qv v ^ (b0 * m)) := by gcongr; exact le_abs_self _
    _ ≤ _ := mul_le_mul hm (by gcongr) (by positivity) (le_trans (by positivity) hm)
theorem slack_good (v : Pl F) (hn : 1 ≤ n) (m : ℕ) : |(1 : ℝ)| * (1 + m : ℝ) ^ (n * (n - 1) / 2) ≤
    1 * qv v ^ (((n : ℝ) ^ 2 - (n - 1) / 2) * m) := by
  have h1 : (1 + m : ℝ) ≤ qv v ^ m := by
    refine le_trans ?_ (pow_le_pow_left₀ zero_le_two (two_le_residueCard₃ v) m)
    have : 1 + m ≤ 2 ^ m := by rw [add_comm]; exact Nat.lt_two_pow_self
    exact_mod_cast this
  rw [abs_one, one_mul, one_mul]
  refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
  rw [← pow_mul, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ v).le ?_
  rw [Nat.cast_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (Nat.cast_div_le.trans ?_) m.cast_nonneg
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast [Nat.cast_sub hn]
  nlinarith
theorem slack_bad (v : Pl F) (hn : 1 ≤ n) (C : ℝ) (D : ℕ) : ∃ C', ∀ m : ℕ, |C| * (1 + m : ℝ) ^ D ≤
    C' * qv v ^ (((n : ℝ) ^ 2 - (n - 1) / 2) * m) := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt D (one_lt_residueCard₇ v)).bddAbove_range
  obtain ⟨B, hB⟩ := this
  have q0 := residueCard_pos₃ v
  refine ⟨|C| * (B * qv v), fun m => ?_⟩
  have h := hB ⟨m + 1, rfl⟩
  have B0 : 0 ≤ B := le_trans (by positivity) h
  simp only [] at h
  rw [div_le_iff₀ (by positivity), pow_succ (qv v)] at h
  push_cast at h
  have h2 : qv v ^ m ≤ qv v ^ (((n : ℝ) ^ 2 - (n - 1) / 2) * m) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ v).le (le_mul_of_one_le_left m.cast_nonneg ?_)
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [mul_assoc, add_comm]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (abs_nonneg _)
  calc _ = B * qv v * qv v ^ m := by ring
    _ ≤ _ := by gcongr
end SymplecticTransfer.HeightsAndSections
