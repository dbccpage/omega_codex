import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.LerchSubordination
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.ComplexStandardModules
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.StandardModuleCoefficients
section
open MeasureTheory Set Filter Topology Matrix
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL
def ch2 (a b : ℂ) : Fin 2 → ℂ → ℂ := fun i => chC 0 (![a, b] i)
def rr (x : ℂ) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)
theorem bigCellRadius_pos_complex (x : ℂ) : 0 < rr x := Real.sqrt_pos.2 (by positivity)
theorem bigCellRadius_sq_complex (x : ℂ) : (rr x : ℂ) ^ 2 = 1 + x * conj x := by
  rw [Complex.mul_conj', ← Complex.ofReal_pow, rr, Real.sq_sqrt (by positivity)]; push_cast; ring
theorem rc_ne (x : ℂ) : (rr x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (bigCellRadius_pos_complex x).ne'
def lowerUnipotentComplex (x : ℂ) : GL (Fin 2) ℂ := ⟨!![1, 0; x, 1], !![1, 0; -x, 1], by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
def diagInvSelfComplex (t : ℝ) (ht : t ≠ 0) : GL (Fin 2) ℂ := ⟨!![(t : ℂ)⁻¹, 0; 0, t], !![(t : ℂ), 0; 0, (t : ℂ)⁻¹], by
  have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, this], by
  have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, this]⟩
def bx (x : ℂ) : GL (Fin 2) ℂ := ⟨!![1 / (rr x : ℂ), conj x / rr x; 0, rr x], !![(rr x : ℂ), -conj x / rr x; 0, 1 / (rr x : ℂ)], by
  have := rc_ne x
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, this]; field_simp; ring, by
  have := rc_ne x
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, this]; field_simp; ring⟩
def kx (x : ℂ) : GL (Fin 2) ℂ := ⟨!![1 / (rr x : ℂ), -conj x / rr x; x / rr x, 1 / (rr x : ℂ)],
  !![1 / (rr x : ℂ), conj x / rr x; -x / rr x, 1 / (rr x : ℂ)], by
  have := rc_ne x; have h2 := bigCellRadius_sq_complex x
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, this] <;> field_simp <;> rw [h2] <;> ring, by
  have := rc_ne x; have h2 := bigCellRadius_sq_complex x
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, this] <;> field_simp <;> rw [h2] <;> ring⟩
theorem lowerUnipotent_eq (x : ℂ) : lowerUnipotentComplex x = bx x * kx x := by
  have := rc_ne x; have h2 := bigCellRadius_sq_complex x
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerUnipotentComplex, bx, kx, Matrix.mul_apply, Fin.sum_univ_two, this] <;> field_simp <;>
    rw [h2] <;> ring
theorem bigCellCompactPart_mem_unitary (x : ℂ) : kx x ∈ MaximalCompactGL ℂ 2 := by
  rw [MaximalCompactGL, Loc.mem_unitaryMaximalCompact]
  have := rc_ne x; have h2 := bigCellRadius_sq_complex x
  have hc : conj (rr x : ℂ) = rr x := Complex.conj_ofReal _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kx, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, this, hc] <;> field_simp <;> rw [h2] <;> ring
theorem bigCellBorelPart_blockTriangular_complex (x : ℂ) : (bx x).val.BlockTriangular id := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [bx]
theorem diagTorus_tri (t : ℝ) (ht : t ≠ 0) : (diagInvSelfComplex t ht).val.BlockTriangular id := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [diagInvSelfComplex]
theorem lowerUnipotent_mul_diagTorus (x y : ℂ) (t : ℝ) (ht : t ≠ 0) : lowerUnipotentComplex x * diagInvSelfComplex t ht * lowerUnipotentComplex y = diagInvSelfComplex t ht * lowerUnipotentComplex (x / (t : ℂ) ^ 2 + y) := by
  have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerUnipotentComplex, diagInvSelfComplex, Matrix.mul_apply, Fin.sum_univ_two, this]; field_simp
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open MeasureTheory Set Filter Topology Matrix
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
theorem complexCharacter_zero_eq_norm_cpow (u z : ℂ) : chC 0 u z = (‖z‖ : ℂ) ^ (2 * u) := by simp [chC]
theorem borelCharacter_unramified_complex (a b : ℂ) {g : GL (Fin 2) ℂ} (h : g.val.BlockTriangular id) :
    cB (ch2 a b) g = (‖g.val 0 0‖ : ℂ) ^ (2 * a + 1) * (‖g.val 1 1‖ : ℂ) ^ (2 * b - 1) := by
  have n0 : (‖g.val 0 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Loc.tri_ne h 0))
  have n1 : (‖g.val 1 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Loc.tri_ne h 1))
  rw [cB, Fin.prod_univ_two]
  simp only [ch2, complexCharacter_zero_eq_norm_cpow, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.finrank_real_complex, rhoB]
  rw [← Complex.cpow_add _ _ n0, ← Complex.cpow_add _ _ n1]
  congr 2 <;> simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] <;> ring
theorem borelCharacter_mul_neg_eq_modulus_complex (a b : ℂ) {g : GL (Fin 2) ℂ} (h : g.val.BlockTriangular id) :
    cB (ch2 a b) g * cB (ch2 (-a) (-b)) g = ∏ i, (‖g.val i i‖ : ℂ) ^ (2 * (dk ℂ : ℂ) * rhoB 2 i) := by
  have n0 : (‖g.val 0 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Loc.tri_ne h 0))
  have n1 : (‖g.val 1 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Loc.tri_ne h 1))
  rw [borelCharacter_unramified_complex _ _ h, borelCharacter_unramified_complex _ _ h, Fin.prod_univ_two]
  simp only [dk, Complex.finrank_real_complex, rhoB]
  rw [mul_mul_mul_comm, ← Complex.cpow_add _ _ n0, ← Complex.cpow_add _ _ n1]
  congr 2 <;> simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] <;> ring
theorem sqrt_cpow {A : ℝ} (hA : 0 < A) (w : ℂ) : ((Real.sqrt A : ℝ) : ℂ) ^ (2 * w) = (A : ℂ) ^ w := by
  have hs : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
  have l : Complex.log (Real.sqrt A : ℂ) = (Real.log (Real.sqrt A) : ℂ) := (Complex.ofReal_log hs.le).symm
  rw [Complex.cpow_mul _ (by rw [l]; norm_cast; simp [Real.pi_pos]) (by rw [l]; norm_cast; simp [Real.pi_pos.le])]
  congr 1
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, ← Complex.ofReal_pow, Real.sq_sqrt hA.le]
theorem borelCharacter_bigCellBorelPart_complex (a b : ℂ) (x : ℂ) : cB (ch2 (-a) (-b)) (bx x) = ((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (a - b - 1) := by
  rw [borelCharacter_unramified_complex _ _ (bigCellBorelPart_blockTriangular_complex x)]
  have r0 := bigCellRadius_pos_complex x
  simp only [bx, one_div, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r0, Complex.ofReal_inv,
    Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg r0.le]; exact Real.pi_pos.ne), ← Complex.cpow_neg,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 r0.ne')]
  rw [show -(2 * -a + 1) + (2 * -b - 1) = 2 * (a - b - 1) by ring, rr, sqrt_cpow (by positivity)]
theorem cB_diagTorus (a b : ℂ) (t : ℝ) (ht : 0 < t) : cB (ch2 a b) (diagInvSelfComplex t ht.ne') = (t : ℂ) ^ (2 * (b - a) - 2) := by
  rw [borelCharacter_unramified_complex _ _ (diagTorus_tri t ht.ne')]
  simp only [diagInvSelfComplex]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.ofReal_inv,
    Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg ht.le]; exact Real.pi_pos.ne), ← Complex.cpow_neg,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 ht.ne')]
  congr 1; ring
instance uNI : Unique (LowerLeftBlockIndex 2 1) where
  default := ⟨(1, 0), by decide⟩
  uniq := by
    rintro ⟨⟨i, j⟩, h1, h2⟩
    have := i.isLt; have := j.isLt
    simp at h1 h2
    exact Subtype.ext (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)))
theorem lowerUnipotent_eq_complex (X : LowerLeftBlockIndex 2 1 → ℂ) : nb 1 X = lowerUnipotentComplex (X default) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nb, lowerUnipotentComplex, nM] <;> rfl
theorem blockTriangular_of_mem_compactLevi_complex {k : GL (Fin 2) ℂ} (h : k ∈ MaximalCompactInterLevi ℂ 2 1) : k.val.BlockTriangular id := by
  intro i j hij
  have := h.2
  fin_cases i <;> fin_cases j <;> simp_all
  exact this 1 0 (by decide) (by decide)
theorem sph_ex (a b : ℂ) : ∃ v : GL (Fin 2) ℂ → ℂ, Continuous v ∧ Eqv (ch2 a b) v ∧ ∀ k ∈ MaximalCompactGL ℂ 2, v k = 1 := by
  obtain ⟨v, hv, hk, hc, -⟩ := (ext (𝕜 := ℂ) 2).2.2 (ch2 a b) (fun _ => 1) (fun i => G.qcC 0 _) (fun t ht tr k hk => by
    rw [Fin.prod_univ_two]
    simp only [ch2, complexCharacter_zero_eq_norm_cpow, Matrix.cons_val_zero, Matrix.cons_val_one, B.norm_diag_eq_one_of_triangular_compact tr ht, Complex.ofReal_one, Complex.one_cpow,
      mul_one])
  exact ⟨v, hc continuous_const, hv, hk⟩
theorem spherical_apply_bigCell_complex {a b : ℂ} {v : GL (Fin 2) ℂ → ℂ} (hv : Eqv (ch2 (-a) (-b)) v) (hk : ∀ k ∈ MaximalCompactGL ℂ 2, v k = 1) (x : ℂ) :
    v (lowerUnipotentComplex x) = ((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (a - b - 1) := by
  rw [lowerUnipotent_eq, hv _ _ (bigCellBorelPart_blockTriangular_complex x), hk _ (bigCellCompactPart_mem_unitary x), mul_one, borelCharacter_bigCellBorelPart_complex]
theorem avg_formula (a b : ℂ) : ∃ c : ℝ, 0 < c ∧ ∀ f, Continuous f → Eqv (ch2 a b) f → ∀ g,
    ∫ k : MaximalCompactGL ℂ 2, f (k.1 * g) ∂hm _ = c * ∫ x : ℂ, f (lowerUnipotentComplex x * g) * ((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (a - b - 1) := by
  obtain ⟨v, vc, hv, hk⟩ := sph_ex (-a) (-b)
  obtain ⟨c, c0, hB⟩ := big 2 1 (volume : Measure (LowerLeftBlockIndex 2 1 → ℂ)) inferInstance
  refine ⟨c, c0, fun f fc hf g => ?_⟩
  set F : GL (Fin 2) ℂ → ℂ := fun h => f (h * g) * v h
  have Fc : Continuous F := (fc.comp (continuous_id.mul continuous_const)).mul vc
  have FD : EqD F := fun b h tr => by
    simp only [F]
    rw [mul_assoc, hf _ _ tr, hv _ _ tr, ← borelCharacter_mul_neg_eq_modulus_complex a _ tr]; ring
  have e := (hB F Fc FD).2
  have l : ∫ k : MaximalCompactGL ℂ 2, F k ∂hm _ = ∫ k : MaximalCompactGL ℂ 2, f (k.1 * g) ∂hm _ :=
    integral_congr_ae (.of_forall fun k => by simp only [F]; rw [hk _ k.2, mul_one])
  have i : ∀ X, ∫ k : MaximalCompactInterLevi ℂ 2 1, F (k.1 * nb 1 X) ∂hm _ = F (nb 1 X) := fun X => by
    have : ∀ k : MaximalCompactInterLevi ℂ 2 1, F (k.1 * nb 1 X) = F (nb 1 X) := fun k => by
      rw [FD _ _ (blockTriangular_of_mem_compactLevi_complex k.2), Fin.prod_univ_two, B.norm_diag_eq_one_of_triangular_compact (blockTriangular_of_mem_compactLevi_complex k.2) k.2.1, B.norm_diag_eq_one_of_triangular_compact (blockTriangular_of_mem_compactLevi_complex k.2) k.2.1]; simp
    simp_rw [this]
    have := isProbabilityMeasure_hm (MaximalCompactInterLevi ℂ 2 1)
    simp
  simp_rw [i] at e
  have hX : ∫ X : LowerLeftBlockIndex 2 1 → ℂ, F (nb 1 X) = ∫ x : ℂ, F (lowerUnipotentComplex x) := by
    rw [← (volume_preserving_funUnique (LowerLeftBlockIndex 2 1) ℂ).integral_comp' (fun x => F (lowerUnipotentComplex x))]
    congr 1; funext X; simp only [MeasurableEquiv.funUnique_apply, lowerUnipotent_eq_complex]
  rw [← l, e, hX]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [F]
  rw [spherical_apply_bigCell_complex hv hk]
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open MeasureTheory Set Filter Topology Matrix
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
def upperUnipotentComplex (t : ℂ) : GL (Fin 2) ℂ := ⟨!![1, t; 0, 1], !![1, -t; 0, 1], by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
theorem lowerUnipotent_cont : Continuous lowerUnipotentComplex := by
  refine Units.continuous_iff.2 ⟨continuous_pi fun i => continuous_pi fun j => ?_, continuous_pi fun i => continuous_pi fun j => ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp [lowerUnipotentComplex] <;> fun_prop
theorem upperUnipotent_cont : Continuous upperUnipotentComplex := by
  refine Units.continuous_iff.2 ⟨continuous_pi fun i => continuous_pi fun j => ?_, continuous_pi fun i => continuous_pi fun j => ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp [upperUnipotentComplex] <;> fun_prop
theorem upperUnipotent_zero_complex : upperUnipotentComplex 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [upperUnipotentComplex]
theorem lowerUnipotent_neg (x : ℂ) : lowerUnipotentComplex (-x) * lowerUnipotentComplex x = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerUnipotentComplex, Matrix.mul_apply, Fin.sum_univ_two]
theorem zero_of_cell {a b : ℂ} {f : GL (Fin 2) ℂ → ℂ} (fc : Continuous f) (hf : Eqv (ch2 a b) f) (h : ∀ x, f (lowerUnipotentComplex x) = 0) :
    f = 0 := by
  have cell : ∀ g : GL (Fin 2) ℂ, g.val 1 1 ≠ 0 → f g = 0 := fun g hg => by
    set x := g.val 1 0 / g.val 1 1
    have tr : (g * lowerUnipotentComplex (-x)).val.BlockTriangular id := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [lowerUnipotentComplex, Matrix.mul_apply, Fin.sum_univ_two, x]
      field_simp; ring
    have : g = g * lowerUnipotentComplex (-x) * lowerUnipotentComplex x := by rw [mul_assoc, lowerUnipotent_neg, mul_one]
    rw [this, hf _ _ tr, h, mul_zero]
  funext g
  by_cases hg : g.val 1 1 = 0
  · have h10 : g.val 1 0 ≠ 0 := by
      intro e; have := g.det_ne_zero; rw [Matrix.det_fin_two, hg, e] at this; simp at this
    have T : Tendsto (fun t : ℂ => f (g * upperUnipotentComplex t)) (𝓝[≠] 0) (𝓝 (f g)) := by
      have c : Continuous fun t : ℂ => f (g * upperUnipotentComplex t) := fc.comp (continuous_const.mul upperUnipotent_cont)
      have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa [upperUnipotent_zero_complex] using this
    have E : ∀ᶠ t in 𝓝[≠] (0 : ℂ), f (g * upperUnipotentComplex t) = 0 := eventually_nhdsWithin_of_forall fun t ht => cell _ (by
      simp [upperUnipotentComplex, Matrix.mul_apply, Fin.sum_univ_two, hg]; exact ⟨h10, ht⟩)
    exact tendsto_nhds_unique T (tendsto_const_nhds.congr' (E.mono fun t e => e.symm))
  · exact cell g hg
theorem peetre_inequality_complex (y z : ℂ) : 1 + ‖z‖ ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) * (1 + ‖z + y‖ ^ 2) := by
  have h1 : ‖z‖ ≤ ‖z + y‖ + ‖y‖ := by
    have := norm_sub_le (z + y) y; simpa using this
  have h2 : ‖z‖ ^ 2 ≤ 2 * ‖z + y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖z + y‖ - ‖y‖), norm_nonneg z, norm_nonneg (z + y), norm_nonneg y]
  nlinarith [sq_nonneg ‖y‖, sq_nonneg ‖z + y‖, mul_nonneg (sq_nonneg ‖y‖) (sq_nonneg ‖z + y‖)]
theorem eq_zero_of_spherical_averages_eq_zero_complex {a b : ℂ} (hab : |(a - b).re| < 1) {f : GL (Fin 2) ℂ → ℂ} (fc : Continuous f) (hf : Eqv (ch2 a b) f)
    (h0 : ∀ g, ∫ k : MaximalCompactGL ℂ 2, f (k.1 * g) ∂hm _ = 0) : f = 0 := by
  refine zero_of_cell fc hf fun y => ?_
  obtain ⟨c, c0, hA⟩ := avg_formula a b
  set σ := (a - b).re with hσd
  have hσ := abs_lt.1 hab
  set s : ℂ := 1 - (a - b) with hsd
  have sre : s.re = 1 - σ := by simp [s, σ]
  obtain ⟨M, hM⟩ := (Loc.isCompact_unitaryMaximalCompact (𝕜 := ℂ) (ι := Fin 2)).exists_bound_of_continuousOn fc.continuousOn
  have hbd : ∀ x, ‖f (lowerUnipotentComplex x)‖ ≤ M * (1 + ‖x‖ ^ 2) ^ (-(1 + σ)) := fun x => by
    rw [lowerUnipotent_eq, hf _ _ (bigCellBorelPart_blockTriangular_complex x), norm_mul]
    have e : cB (ch2 a b) (bx x) = ((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (-a - -b - 1) := by
      have := borelCharacter_bigCellBorelPart_complex (-a) (-b) x; simpa only [neg_neg] using this
    rw [e, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have : (-a - -b - 1).re = -(1 + σ) := by simp [σ]; ring
    rw [this, mul_comm]; exact mul_le_mul_of_nonneg_right (hM _ (bigCellCompactPart_mem_unitary x)) (by positivity)
  have M0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 1 (one_mem _))
  set ψ : ℂ → ℂ := fun z => f (lowerUnipotentComplex (z + y))
  have ψc : Continuous ψ := fc.comp (lowerUnipotent_cont.comp (continuous_id.add continuous_const))
  set D := 2 * (1 + ‖y‖ ^ 2)
  have hψ : ∀ z, ‖ψ z‖ ≤ (M * D ^ (1 + σ)) * (1 + ‖z‖ ^ 2) ^ (-(1 + σ)) := fun z => by
    refine (hbd (z + y)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ M0
    have hB : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have hA : 0 < 1 + ‖z + y‖ ^ 2 := by positivity
    rw [Real.rpow_neg hA.le, Real.rpow_neg hB.le, ← Real.inv_rpow hA.le, ← Real.inv_rpow hB.le,
      ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    rw [← div_eq_mul_inv, le_div_iff₀ hB, inv_mul_eq_div, div_le_iff₀ hA]
    have := peetre_inequality_complex y z; linarith
  have key := subord (s := s) (by rw [sre]; linarith) ψc (by linarith : 0 ≤ 1 + σ) hψ (by rw [sre]; linarith) (fun p hp => ?_)
  · simpa [ψ] using key
  set t : ℝ := p⁻¹ ^ ((1 : ℝ) / 4)
  have tp : 0 < t := by positivity
  have t4 : t ^ 4 = p⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have z0 := h0 (diagInvSelfComplex t tp.ne' * lowerUnipotentComplex y)
  rw [hA f fc hf] at z0
  have e1 : ∀ x, f (lowerUnipotentComplex x * (diagInvSelfComplex t tp.ne' * lowerUnipotentComplex y)) = cB (ch2 a b) (diagInvSelfComplex t tp.ne') * f (lowerUnipotentComplex (x / (t : ℂ) ^ 2 + y)) := fun x => by
    rw [← mul_assoc, lowerUnipotent_mul_diagTorus, hf _ _ (diagTorus_tri _ _)]
  simp_rw [e1, mul_assoc] at z0
  rw [integral_const_mul, cB_diagTorus a b t tp] at z0
  have cne : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 c0.ne'
  have tne : (t : ℂ) ^ (2 * (b - a) - 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => (Complex.ofReal_ne_zero.2 tp.ne') h.1
  have I1 := (mul_eq_zero.1 ((mul_eq_zero.1 z0).resolve_left cne)).resolve_left tne
  have cv := Measure.integral_comp_smul (μ := (volume : Measure ℂ))
    (fun x => f (lowerUnipotentComplex (x / (t : ℂ) ^ 2 + y)) * ((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (a - b - 1)) (t ^ 2)
  rw [I1, smul_zero] at cv
  have t4c : ((t ^ 4 : ℝ) : ℂ) ^ (-s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => (Complex.ofReal_ne_zero.2 (by positivity)) h.1
  refine (mul_eq_zero.1 (?_ : ((t ^ 4 : ℝ) : ℂ) ^ (-s) * ∫ z : ℂ, ψ z * ((p + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-s) = 0)).resolve_left t4c
  rw [← integral_const_mul, ← cv]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [ψ]
  have tc : ((t : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 tp.ne'
  have e2 : ((t ^ 2 : ℝ) • z) / (t : ℂ) ^ 2 = z := by rw [Complex.real_smul]; push_cast; field_simp
  have e3 : 1 + ‖(t ^ 2 : ℝ) • z‖ ^ 2 = t ^ 4 * (p + ‖z‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2), mul_pow,
      show (t ^ 2) ^ 2 = t ^ 4 by ring, t4, mul_add, inv_mul_cancel₀ hp.ne']
  rw [e2, e3, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
    show a - b - 1 = -s by simp [s]]
  ring
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open MeasureTheory Set Filter Topology Matrix
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
def dd (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) : GL (Fin 2) ℂ := ⟨!![a, 0; 0, b], !![a⁻¹, 0; 0, b⁻¹], by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb], by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]⟩
def RR (g : GL (Fin 2) ℂ) : ℝ := ‖g.val 1 0‖ ^ 2 + ‖g.val 1 1‖ ^ 2
def NN (g : GL (Fin 2) ℂ) : ℂ := g.val 0 0 * conj (g.val 1 0) + g.val 0 1 * conj (g.val 1 1)
theorem iwasawaRadius_pos_complex (g : GL (Fin 2) ℂ) : 0 < RR g := by
  have d := g.det_ne_zero
  rw [Matrix.det_fin_two] at d
  by_contra! h
  simp only [RR] at h
  have h1 : ‖g.val 1 0‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖g.val 1 1‖]) (sq_nonneg _)
  have h2 : ‖g.val 1 1‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖g.val 1 0‖]) (sq_nonneg _)
  simp at h1 h2
  exact d (by rw [h1, h2]; ring)
theorem sq_ne (g : GL (Fin 2) ℂ) : ((Real.sqrt (RR g) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (iwasawaRadius_pos_complex g)).ne'
theorem ofReal_RR_eq_bottom_row (g : GL (Fin 2) ℂ) : ((RR g : ℝ) : ℂ) = g.val 1 0 * conj (g.val 1 0) + g.val 1 1 * conj (g.val 1 1) := by
  rw [RR, Complex.mul_conj', Complex.mul_conj']; push_cast; ring
def bI (g : GL (Fin 2) ℂ) : GL (Fin 2) ℂ :=
  upperUnipotentComplex (NN g / RR g) * dd (g.val.det / Real.sqrt (RR g)) (Real.sqrt (RR g)) (div_ne_zero g.det_ne_zero (sq_ne g)) (sq_ne g)
theorem bI_tri (g : GL (Fin 2) ℂ) : (bI g).val.BlockTriangular id := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [bI, upperUnipotentComplex, dd, Matrix.mul_apply, Fin.sum_univ_two]
theorem bI_00 (g : GL (Fin 2) ℂ) : (bI g).val 0 0 = g.val.det / Real.sqrt (RR g) := by
  simp [bI, upperUnipotentComplex, dd, Matrix.mul_apply, Fin.sum_univ_two]
theorem bI_11 (g : GL (Fin 2) ℂ) : (bI g).val 1 1 = Real.sqrt (RR g) := by
  simp [bI, upperUnipotentComplex, dd, Matrix.mul_apply, Fin.sum_univ_two]
theorem bI_val (g : GL (Fin 2) ℂ) : (bI g).val =
    !![g.val.det / ((Real.sqrt (RR g) : ℝ) : ℂ), NN g / RR g * ((Real.sqrt (RR g) : ℝ) : ℂ); 0, ((Real.sqrt (RR g) : ℝ) : ℂ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bI, upperUnipotentComplex, dd, Matrix.mul_apply, Fin.sum_univ_two]
theorem lagrange (a b c d : ℂ) : (a * conj a + b * conj b) * (c * conj c + d * conj d) =
    (a * d - b * c) * (conj a * conj d - conj b * conj c) + (a * conj c + b * conj d) * (conj a * c + conj b * d) := by ring
theorem gram (g : GL (Fin 2) ℂ) : (bI g).val * (bI g).valᴴ = g.val * g.valᴴ := by
  have r0 := sq_ne g
  have D0 := g.det_ne_zero
  have hr2 : ((Real.sqrt (RR g) : ℝ) : ℂ) ^ 2 = g.val 1 0 * conj (g.val 1 0) + g.val 1 1 * conj (g.val 1 1) := by
    rw [← ofReal_RR_eq_bottom_row, ← Complex.ofReal_pow, Real.sq_sqrt (iwasawaRadius_pos_complex g).le]
  have hR : ((RR g : ℝ) : ℂ) = ((Real.sqrt (RR g) : ℝ) : ℂ) ^ 2 := by rw [hr2, ofReal_RR_eq_bottom_row]
  have hD : g.val.det = g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 := Matrix.det_fin_two _
  have R0 : ((RR g : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (iwasawaRadius_pos_complex g).ne'
  rw [bI_val]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, map_div₀, Complex.conj_ofReal, NN]
  · rw [hR] at R0 ⊢
    field_simp
    rw [hD, hr2]
    simp only [map_sub, map_mul]
    ring
  · rw [hR] at R0 ⊢; field_simp
  · rw [hR] at R0 ⊢; field_simp
  · linear_combination hr2
theorem borelPart_inv_mul_mem_unitary (g : GL (Fin 2) ℂ) : (bI g)⁻¹ * g ∈ MaximalCompactGL ℂ 2 := by
  rw [MaximalCompactGL, Loc.mem_unitaryMaximalCompact]
  set M := ((bI g)⁻¹ * g).val
  have h1 : M * Mᴴ = 1 := by
    have e : g.val = (bI g).val * M := by simp [M, ← mul_assoc]
    have hb : (bI g).val * ((bI g)⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hb' : ((bI g)⁻¹).val * (bI g).val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have g2 := gram g
    rw [e, conjTranspose_mul, ← mul_assoc, mul_assoc (bI g).val M] at g2
    have := congrArg (fun X => ((bI g)⁻¹).val * X * ((bI g)⁻¹).valᴴ) g2
    rw [← mul_assoc, ← mul_assoc, hb', one_mul, mul_assoc, ← conjTranspose_mul, hb', conjTranspose_one, mul_one] at this
    rw [← mul_assoc, hb', one_mul] at this
    exact this.symm
  exact mul_eq_one_comm.1 h1
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open MeasureTheory Set Filter Topology Matrix
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
open RankinSelbergTheory.RankinSelbergArchimedeanGL2 (uNI sqrt_cpow)
def ch2 (a b : ℂ) : Fin 2 → ℝ → ℂ := fun i => chR 0 (![a, b] i)
def rr (x : ℝ) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)
theorem bigCellRadius_pos_real (x : ℝ) : 0 < rr x := Real.sqrt_pos.2 (by positivity)
theorem bigCellRadius_sq_real (x : ℝ) : rr x ^ 2 = 1 + x * x := by
  rw [rr, Real.sq_sqrt (by positivity), Real.norm_eq_abs, sq_abs]; ring
theorem rc_ne (x : ℝ) : rr x ≠ 0 := (bigCellRadius_pos_real x).ne'
def lowerUnipotentReal (x : ℝ) : GL (Fin 2) ℝ := ⟨!![1, 0; x, 1], !![1, 0; -x, 1], by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
def diagInvSelfReal (t : ℝ) (ht : t ≠ 0) : GL (Fin 2) ℝ := ⟨!![t⁻¹, 0; 0, t], !![t, 0; 0, t⁻¹], by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ht], by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ht]⟩
def bx (x : ℝ) : GL (Fin 2) ℝ := ⟨!![1 / rr x, x / rr x; 0, rr x], !![rr x, -x / rr x; 0, 1 / rr x], by
  have := rc_ne x
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, this]; field_simp; ring, by
  have := rc_ne x
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, this]; field_simp; ring⟩
def kx (x : ℝ) : GL (Fin 2) ℝ := ⟨!![1 / rr x, -x / rr x; x / rr x, 1 / rr x],
  !![1 / rr x, x / rr x; -x / rr x, 1 / rr x], by
  have := rc_ne x; have h2 := bigCellRadius_sq_real x
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, this] <;> field_simp <;> rw [h2] <;> ring, by
  have := rc_ne x; have h2 := bigCellRadius_sq_real x
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, this] <;> field_simp <;> rw [h2] <;> ring⟩
theorem lowerUnipotent_eq (x : ℝ) : lowerUnipotentReal x = bx x * kx x := by
  have := rc_ne x; have h2 := bigCellRadius_sq_real x
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerUnipotentReal, bx, kx, Matrix.mul_apply, Fin.sum_univ_two, this] <;> field_simp <;>
    rw [h2] <;> ring
theorem bigCellCompactPart_mem_orthogonal (x : ℝ) : kx x ∈ MaximalCompactGL ℝ 2 := by
  rw [MaximalCompactGL, Loc.mem_unitaryMaximalCompact]
  have := rc_ne x; have h2 := bigCellRadius_sq_real x
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kx, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, this] <;> field_simp <;> rw [h2] <;> ring
theorem bigCellBorelPart_blockTriangular_real (x : ℝ) : (bx x).val.BlockTriangular id := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [bx]
theorem diagTorus_tri (t : ℝ) (ht : t ≠ 0) : (diagInvSelfReal t ht).val.BlockTriangular id := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [diagInvSelfReal]
theorem lowerUnipotent_mul_diagTorus (x y : ℝ) (t : ℝ) (ht : t ≠ 0) : lowerUnipotentReal x * diagInvSelfReal t ht * lowerUnipotentReal y = diagInvSelfReal t ht * lowerUnipotentReal (x / t ^ 2 + y) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerUnipotentReal, diagInvSelfReal, Matrix.mul_apply, Fin.sum_univ_two, ht]; field_simp
theorem ch0 (u : ℂ) (z : ℝ) : chR 0 u z = (‖z‖ : ℂ) ^ u := by simp [chR]
theorem borelCharacter_unramified_real (a b : ℂ) {g : GL (Fin 2) ℝ} (h : g.val.BlockTriangular id) :
    cB (ch2 a b) g = (‖g.val 0 0‖ : ℂ) ^ (a + 1 / 2) * (‖g.val 1 1‖ : ℂ) ^ (b - 1 / 2) := by
  have n0 : (‖g.val 0 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Loc.tri_ne h 0))
  have n1 : (‖g.val 1 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Loc.tri_ne h 1))
  rw [cB, Fin.prod_univ_two]
  simp only [ch2, ch0, Matrix.cons_val_zero, Matrix.cons_val_one, Module.finrank_self, rhoB]
  rw [← Complex.cpow_add _ _ n0, ← Complex.cpow_add _ _ n1]
  congr 2 <;> simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;> ring
theorem borelCharacter_mul_neg_eq_modulus_real (a b : ℂ) {g : GL (Fin 2) ℝ} (h : g.val.BlockTriangular id) :
    cB (ch2 a b) g * cB (ch2 (-a) (-b)) g = ∏ i, (‖g.val i i‖ : ℂ) ^ (2 * (dk ℝ : ℂ) * rhoB 2 i) := by
  have n0 : (‖g.val 0 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Loc.tri_ne h 0))
  have n1 : (‖g.val 1 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Loc.tri_ne h 1))
  rw [borelCharacter_unramified_real _ _ h, borelCharacter_unramified_real _ _ h, Fin.prod_univ_two]
  simp only [dk, Module.finrank_self, rhoB]
  rw [mul_mul_mul_comm, ← Complex.cpow_add _ _ n0, ← Complex.cpow_add _ _ n1]
  congr 2 <;> simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;> ring
theorem borelCharacter_bigCellBorelPart_real (a b : ℂ) (x : ℝ) : cB (ch2 (-a) (-b)) (bx x) = ((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ ((a - b - 1) / 2) := by
  rw [borelCharacter_unramified_real _ _ (bigCellBorelPart_blockTriangular_real x)]
  have r0 := bigCellRadius_pos_real x
  simp only [bx, one_div, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  rw [norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos r0, Complex.ofReal_inv,
    Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg r0.le]; exact Real.pi_pos.ne), ← Complex.cpow_neg,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 r0.ne')]
  rw [show -(-a + 2⁻¹) + (-b - 2⁻¹) = 2 * ((a - b - 1) / 2) by ring, rr, sqrt_cpow (by positivity), Real.norm_eq_abs]
theorem cB_diagTorus (a b : ℂ) (t : ℝ) (ht : 0 < t) : cB (ch2 a b) (diagInvSelfReal t ht.ne') = (t : ℂ) ^ (b - a - 1) := by
  rw [borelCharacter_unramified_real _ _ (diagTorus_tri t ht.ne')]
  simp only [diagInvSelfReal]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  rw [norm_inv, Real.norm_eq_abs, abs_of_pos ht, Complex.ofReal_inv,
    Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg ht.le]; exact Real.pi_pos.ne), ← Complex.cpow_neg,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 ht.ne')]
  congr 1; ring
theorem lowerUnipotent_eq_real (X : LowerLeftBlockIndex 2 1 → ℝ) : nb 1 X = lowerUnipotentReal (X default) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nb, lowerUnipotentReal, nM] <;> rfl
theorem blockTriangular_of_mem_compactLevi_real {k : GL (Fin 2) ℝ} (h : k ∈ MaximalCompactInterLevi ℝ 2 1) : k.val.BlockTriangular id := by
  intro i j hij
  have := h.2
  fin_cases i <;> fin_cases j <;> simp_all
  exact this 1 0 (by decide) (by decide)
theorem sph_ex (a b : ℂ) : ∃ v : GL (Fin 2) ℝ → ℂ, Continuous v ∧ Eqv (ch2 a b) v ∧ ∀ k ∈ MaximalCompactGL ℝ 2, v k = 1 := by
  obtain ⟨v, hv, hk, hc, -⟩ := (ext (𝕜 := ℝ) 2).2.2 (ch2 a b) (fun _ => 1) (fun i => C.qcR 0 _) (fun t ht tr k hk => by
    rw [Fin.prod_univ_two]
    simp only [ch2, ch0, Matrix.cons_val_zero, Matrix.cons_val_one, B.norm_diag_eq_one_of_triangular_compact tr ht, Complex.ofReal_one, Complex.one_cpow,
      mul_one])
  exact ⟨v, hc continuous_const, hv, hk⟩
theorem spherical_apply_bigCell_real {a b : ℂ} {v : GL (Fin 2) ℝ → ℂ} (hv : Eqv (ch2 (-a) (-b)) v) (hk : ∀ k ∈ MaximalCompactGL ℝ 2, v k = 1) (x : ℝ) :
    v (lowerUnipotentReal x) = ((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ ((a - b - 1) / 2) := by
  rw [lowerUnipotent_eq, hv _ _ (bigCellBorelPart_blockTriangular_real x), hk _ (bigCellCompactPart_mem_orthogonal x), mul_one, borelCharacter_bigCellBorelPart_real]
theorem avg_formula (a b : ℂ) : ∃ c : ℝ, 0 < c ∧ ∀ f, Continuous f → Eqv (ch2 a b) f → ∀ g,
    ∫ k : MaximalCompactGL ℝ 2, f (k.1 * g) ∂hm _ = c * ∫ x : ℝ, f (lowerUnipotentReal x * g) * ((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ ((a - b - 1) / 2) := by
  obtain ⟨v, vc, hv, hk⟩ := sph_ex (-a) (-b)
  obtain ⟨c, c0, hB⟩ := big 2 1 (volume : Measure (LowerLeftBlockIndex 2 1 → ℝ)) inferInstance
  refine ⟨c, c0, fun f fc hf g => ?_⟩
  set F : GL (Fin 2) ℝ → ℂ := fun h => f (h * g) * v h
  have Fc : Continuous F := (fc.comp (continuous_id.mul continuous_const)).mul vc
  have FD : EqD F := fun b h tr => by
    simp only [F]
    rw [mul_assoc, hf _ _ tr, hv _ _ tr, ← borelCharacter_mul_neg_eq_modulus_real a _ tr]; ring
  have e := (hB F Fc FD).2
  have l : ∫ k : MaximalCompactGL ℝ 2, F k ∂hm _ = ∫ k : MaximalCompactGL ℝ 2, f (k.1 * g) ∂hm _ :=
    integral_congr_ae (.of_forall fun k => by simp only [F]; rw [hk _ k.2, mul_one])
  have i : ∀ X, ∫ k : MaximalCompactInterLevi ℝ 2 1, F (k.1 * nb 1 X) ∂hm _ = F (nb 1 X) := fun X => by
    have : ∀ k : MaximalCompactInterLevi ℝ 2 1, F (k.1 * nb 1 X) = F (nb 1 X) := fun k => by
      rw [FD _ _ (blockTriangular_of_mem_compactLevi_real k.2), Fin.prod_univ_two, B.norm_diag_eq_one_of_triangular_compact (blockTriangular_of_mem_compactLevi_real k.2) k.2.1, B.norm_diag_eq_one_of_triangular_compact (blockTriangular_of_mem_compactLevi_real k.2) k.2.1]; simp
    simp_rw [this]
    have := isProbabilityMeasure_hm (MaximalCompactInterLevi ℝ 2 1)
    simp
  simp_rw [i] at e
  have hX : ∫ X : LowerLeftBlockIndex 2 1 → ℝ, F (nb 1 X) = ∫ x : ℝ, F (lowerUnipotentReal x) := by
    rw [← (volume_preserving_funUnique (LowerLeftBlockIndex 2 1) ℝ).integral_comp' (fun x => F (lowerUnipotentReal x))]
    congr 1; funext X; simp only [MeasurableEquiv.funUnique_apply, lowerUnipotent_eq_real]
  rw [← l, e, hX]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [F]
  rw [spherical_apply_bigCell_real hv hk]
end RankinSelbergTheory.SignTwist₂
end
end
section
open MeasureTheory Set Filter Topology Matrix
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
def upperUnipotentReal (t : ℝ) : GL (Fin 2) ℝ := ⟨!![1, t; 0, 1], !![1, -t; 0, 1], by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
theorem lowerUnipotent_cont : Continuous lowerUnipotentReal := by
  refine Units.continuous_iff.2 ⟨continuous_pi fun i => continuous_pi fun j => ?_, continuous_pi fun i => continuous_pi fun j => ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp [lowerUnipotentReal] <;> fun_prop
theorem upperUnipotent_cont : Continuous upperUnipotentReal := by
  refine Units.continuous_iff.2 ⟨continuous_pi fun i => continuous_pi fun j => ?_, continuous_pi fun i => continuous_pi fun j => ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp [upperUnipotentReal] <;> fun_prop
theorem upperUnipotent_zero_real : upperUnipotentReal 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [upperUnipotentReal]
theorem lowerUnipotent_neg (x : ℝ) : lowerUnipotentReal (-x) * lowerUnipotentReal x = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerUnipotentReal, Matrix.mul_apply, Fin.sum_univ_two]
theorem zero_of_cell {a b : ℂ} {f : GL (Fin 2) ℝ → ℂ} (fc : Continuous f) (hf : Eqv (ch2 a b) f) (h : ∀ x, f (lowerUnipotentReal x) = 0) :
    f = 0 := by
  have cell : ∀ g : GL (Fin 2) ℝ, g.val 1 1 ≠ 0 → f g = 0 := fun g hg => by
    set x := g.val 1 0 / g.val 1 1
    have tr : (g * lowerUnipotentReal (-x)).val.BlockTriangular id := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [lowerUnipotentReal, Matrix.mul_apply, Fin.sum_univ_two, x]
      field_simp; ring
    have : g = g * lowerUnipotentReal (-x) * lowerUnipotentReal x := by rw [mul_assoc, lowerUnipotent_neg, mul_one]
    rw [this, hf _ _ tr, h, mul_zero]
  funext g
  by_cases hg : g.val 1 1 = 0
  · have h10 : g.val 1 0 ≠ 0 := by
      intro e; have := g.det_ne_zero; rw [Matrix.det_fin_two, hg, e] at this; simp at this
    have T : Tendsto (fun t : ℝ => f (g * upperUnipotentReal t)) (𝓝[≠] 0) (𝓝 (f g)) := by
      have c : Continuous fun t : ℝ => f (g * upperUnipotentReal t) := fc.comp (continuous_const.mul upperUnipotent_cont)
      have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa [upperUnipotent_zero_real] using this
    have E : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f (g * upperUnipotentReal t) = 0 := eventually_nhdsWithin_of_forall fun t ht => cell _ (by
      simp [upperUnipotentReal, Matrix.mul_apply, Fin.sum_univ_two, hg]; exact ⟨h10, ht⟩)
    exact tendsto_nhds_unique T (tendsto_const_nhds.congr' (E.mono fun t e => e.symm))
  · exact cell g hg
theorem peetre_inequality_real (y z : ℝ) : 1 + ‖z‖ ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) * (1 + ‖z + y‖ ^ 2) := by
  have h1 : ‖z‖ ≤ ‖z + y‖ + ‖y‖ := by
    have := norm_sub_le (z + y) y; simpa using this
  have h2 : ‖z‖ ^ 2 ≤ 2 * ‖z + y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖z + y‖ - ‖y‖), norm_nonneg z, norm_nonneg (z + y), norm_nonneg y]
  nlinarith [sq_nonneg ‖y‖, sq_nonneg ‖z + y‖, mul_nonneg (sq_nonneg ‖y‖) (sq_nonneg ‖z + y‖)]
theorem eq_zero_of_spherical_averages_eq_zero_real {a b : ℂ} (hab : |(a - b).re| < 1) {f : GL (Fin 2) ℝ → ℂ} (fc : Continuous f) (hf : Eqv (ch2 a b) f)
    (h0 : ∀ g, ∫ k : MaximalCompactGL ℝ 2, f (k.1 * g) ∂hm _ = 0) : f = 0 := by
  refine zero_of_cell fc hf fun y => ?_
  obtain ⟨c, c0, hA⟩ := avg_formula a b
  set σ := (a - b).re with hσd
  have hσ := abs_lt.1 hab
  set s : ℂ := (1 - (a - b)) / 2 with hsd
  have sre : s.re = (1 - σ) / 2 := by simp [s, σ]
  set r : ℝ := (1 + σ) / 2 with hrd
  have r0 : 0 ≤ r := by simp only [r]; linarith
  obtain ⟨M, hM⟩ := (Loc.isCompact_unitaryMaximalCompact (𝕜 := ℝ) (ι := Fin 2)).exists_bound_of_continuousOn fc.continuousOn
  have hbd : ∀ x, ‖f (lowerUnipotentReal x)‖ ≤ M * (1 + ‖x‖ ^ 2) ^ (-r) := fun x => by
    rw [lowerUnipotent_eq, hf _ _ (bigCellBorelPart_blockTriangular_real x), norm_mul]
    have e : cB (ch2 a b) (bx x) = ((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ ((-a - -b - 1) / 2) := by
      have := borelCharacter_bigCellBorelPart_real (-a) (-b) x; simpa only [neg_neg] using this
    rw [e, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have : ((-a - -b - 1) / 2).re = -r := by simp [σ, r]; ring
    rw [this, mul_comm]; exact mul_le_mul_of_nonneg_right (hM _ (bigCellCompactPart_mem_orthogonal x)) (by positivity)
  have M0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 1 (one_mem _))
  set ψ : ℝ → ℂ := fun z => f (lowerUnipotentReal (z + y))
  have ψc : Continuous ψ := fc.comp (lowerUnipotent_cont.comp (continuous_id.add continuous_const))
  set D := 2 * (1 + ‖y‖ ^ 2)
  have hψ : ∀ z, ‖ψ z‖ ≤ (M * D ^ r) * (1 + ‖z‖ ^ 2) ^ (-r) := fun z => by
    refine (hbd (z + y)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ M0
    have hB : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have hA : 0 < 1 + ‖z + y‖ ^ 2 := by positivity
    rw [Real.rpow_neg hA.le, Real.rpow_neg hB.le, ← Real.inv_rpow hA.le, ← Real.inv_rpow hB.le,
      ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ r0
    rw [← div_eq_mul_inv, le_div_iff₀ hB, inv_mul_eq_div, div_le_iff₀ hA]
    have := peetre_inequality_real y z; linarith
  have key := subord (s := s) (by rw [sre]; linarith) ψc r0 hψ (by rw [sre]; simp only [r]; linarith) (fun p hp => ?_)
  · simpa [ψ] using key
  set t : ℝ := p⁻¹ ^ ((1 : ℝ) / 4)
  have tp : 0 < t := by positivity
  have t4 : t ^ 4 = p⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have z0 := h0 (diagInvSelfReal t tp.ne' * lowerUnipotentReal y)
  rw [hA f fc hf] at z0
  have e1 : ∀ x, f (lowerUnipotentReal x * (diagInvSelfReal t tp.ne' * lowerUnipotentReal y)) = cB (ch2 a b) (diagInvSelfReal t tp.ne') * f (lowerUnipotentReal (x / t ^ 2 + y)) := fun x => by
    rw [← mul_assoc, lowerUnipotent_mul_diagTorus, hf _ _ (diagTorus_tri _ _)]
  simp_rw [e1, mul_assoc] at z0
  rw [integral_const_mul, cB_diagTorus a b t tp] at z0
  have cne : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 c0.ne'
  have tne : (t : ℂ) ^ (b - a - 1) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => (Complex.ofReal_ne_zero.2 tp.ne') h.1
  have I1 := (mul_eq_zero.1 ((mul_eq_zero.1 z0).resolve_left cne)).resolve_left tne
  have cv := Measure.integral_comp_smul (μ := (volume : Measure ℝ))
    (fun x => f (lowerUnipotentReal (x / t ^ 2 + y)) * ((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ ((a - b - 1) / 2)) (t ^ 2)
  rw [I1, smul_zero] at cv
  have t4c : ((t ^ 4 : ℝ) : ℂ) ^ (-s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => (Complex.ofReal_ne_zero.2 (by positivity)) h.1
  refine (mul_eq_zero.1 (?_ : ((t ^ 4 : ℝ) : ℂ) ^ (-s) * ∫ z : ℝ, ψ z * ((p + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-s) = 0)).resolve_left t4c
  rw [← integral_const_mul, ← cv]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [ψ]
  have e2 : ((t ^ 2 : ℝ) • z) / t ^ 2 = z := by rw [smul_eq_mul]; field_simp
  have e3 : 1 + ‖(t ^ 2 : ℝ) • z‖ ^ 2 = t ^ 4 * (p + ‖z‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2), mul_pow,
      show (t ^ 2) ^ 2 = t ^ 4 by ring, t4, mul_add, inv_mul_cancel₀ hp.ne']
  rw [e2, e3, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
    show (a - b - 1) / 2 = -s by simp only [s]; ring]
  ring
end RankinSelbergTheory.SignTwist₂
end
end
section
open MeasureTheory Set Filter Topology Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath
theorem smC {f : GL (Fin 2) ℂ → ℂ} (h : SmoothG f) : Continuous f := by
  obtain ⟨F, hF, e⟩ := h
  rw [show f = fun g => F (fun a b => g.val a b) from funext e]
  have ce : Continuous fun g : GL (Fin 2) ℂ => (g.val : Matrix (Fin 2) (Fin 2) ℂ) := Units.continuous_val
  refine hF.continuousOn.comp_continuous (f := fun g : GL (Fin 2) ℂ => fun a b => g.val a b) ce fun g => ?_
  show (Matrix.of fun a b => g.val a b).det ≠ 0
  exact g.det_ne_zero
theorem equivariant_of_mem_principalSeries_complex {χ : Fin 2 → ℂ → ℂ} {f : GL (Fin 2) ℂ → ℂ} (h : f ∈ principalSeriesKFinite χ) : Eqv χ f := fun b g hb => h.2.2 b g hb
theorem maximalCompact_haar : (hm (MaximalCompactGL ℂ 2)).IsHaarMeasure := hm_isHaarMeasure _
theorem maximalCompact_prob : IsProbabilityMeasure (hm (MaximalCompactGL ℂ 2)) := isProbabilityMeasure_hm _
theorem prodF {χ : Fin 2 → ℂ → ℂ} {f f0 : GL (Fin 2) ℂ → ℂ} (hf : Eqv χ f) (h0 : Eqv χ f0) (h1 : ∀ k ∈ MaximalCompactGL ℂ 2, f0 k = 1)
    (x g : GL (Fin 2) ℂ) : ∫ k : MaximalCompactGL ℂ 2, f (x * k.1 * g) ∂hm _ = f0 x * ∫ k : MaximalCompactGL ℂ 2, f (k.1 * g) ∂hm _ := by
  have := maximalCompact_haar
  obtain ⟨b, hb, k0, hk0, rfl⟩ := A.iwasawa_exists_mem_BB_mul_mem_KK x
  have tb : b.val.BlockTriangular id := hb
  rw [h0 _ _ tb, h1 _ hk0, mul_one]
  have e : ∀ k : MaximalCompactGL ℂ 2, f (b * k0 * k.1 * g) = cB χ b * f ((⟨k0, hk0⟩ * k : MaximalCompactGL ℂ 2).1 * g) := fun k => by
    rw [show b * k0 * k.1 * g = b * ((⟨k0, hk0⟩ * k : MaximalCompactGL ℂ 2).1 * g) by simp [mul_assoc], hf _ _ tb]
  simp_rw [e]
  rw [integral_const_mul, integral_mul_left_eq_self (fun k : MaximalCompactGL ℂ 2 => f (k.1 * g)) (⟨k0, hk0⟩ : MaximalCompactGL ℂ 2)]
def UnitaryAverage (f : GL (Fin 2) ℂ → ℂ) (g : GL (Fin 2) ℂ) : ℂ := ∫ k : MaximalCompactGL ℂ 2, f (k.1 * g) ∂hm _
theorem integrable_unitary_of_continuous {F : MaximalCompactGL ℂ 2 → ℂ} (h : Continuous F) : Integrable F (hm (MaximalCompactGL ℂ 2)) := A.int_K h
theorem integrable_unitary_prod_of_continuous {F : MaximalCompactGL ℂ 2 × MaximalCompactGL ℂ 2 → ℂ} (h : Continuous F) : Integrable F ((hm (MaximalCompactGL ℂ 2)).prod (hm (MaximalCompactGL ℂ 2))) := by
  have := maximalCompact_prob
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
theorem integral_unitary_average_product_formula {χ : Fin 2 → ℂ → ℂ} {f f0 : GL (Fin 2) ℂ → ℂ} (fc : Continuous f) (hf : Eqv χ f) (h0 : Eqv χ f0)
    (h1 : ∀ k ∈ MaximalCompactGL ℂ 2, f0 k = 1) (h g : GL (Fin 2) ℂ) : ∫ k : MaximalCompactGL ℂ 2, UnitaryAverage f (h * k.1 * g) ∂hm _ = UnitaryAverage f0 h * UnitaryAverage f g := by
  simp only [UnitaryAverage]
  have c : Continuous fun p : MaximalCompactGL ℂ 2 × MaximalCompactGL ℂ 2 => f (p.2.1 * (h * p.1.1 * g)) :=
    fc.comp ((continuous_subtype_val.comp continuous_snd).mul ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul continuous_const))
  rw [integral_integral_swap (f := fun k k' : MaximalCompactGL ℂ 2 => f (k'.1 * (h * k.1 * g))) (integrable_unitary_prod_of_continuous c)]
  have e : ∀ k' : MaximalCompactGL ℂ 2, ∫ k : MaximalCompactGL ℂ 2, f (k'.1 * (h * k.1 * g)) ∂hm _ = f0 (k'.1 * h) * UnitaryAverage f g := fun k' => by
    rw [UnitaryAverage, ← prodF hf h0 h1]; simp only [mul_assoc]
  simp_rw [e, UnitaryAverage]
  rw [integral_mul_const]
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open MeasureTheory Set Filter Topology Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath SymplecticTransfer
variable (σ : URep (GL (Fin 2) ℂ))
theorem continuous_maximalCompact_orbit_complex (z : σ.E) : Continuous fun k : MaximalCompactGL ℂ 2 => σ.ρ k.1 z := (σ.cont z).comp continuous_subtype_val
theorem integrable_maximalCompact_orbit_complex (z : σ.E) : Integrable (fun k : MaximalCompactGL ℂ 2 => σ.ρ k.1 z) (hm _) := by
  have := maximalCompact_prob
  exact (continuous_maximalCompact_orbit_complex σ z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
def eKL : σ.E →L[ℂ] σ.E := LinearMap.mkContinuous
  { toFun := fun z => ∫ k : MaximalCompactGL ℂ 2, σ.ρ k.1 z ∂hm _
    map_add' := fun x y => by simp only [map_add]; exact integral_add (integrable_maximalCompact_orbit_complex σ x) (integrable_maximalCompact_orbit_complex σ y)
    map_smul' := fun c x => by simp only [map_smul, RingHom.id_apply]; exact integral_smul c _ } 1 fun z => by
  have := maximalCompact_prob
  simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
  refine (norm_integral_le_of_norm_le_const (C := ‖z‖) (.of_forall fun k : MaximalCompactGL ℂ 2 => ((σ.ρ k.1).norm_map z).le)).trans ?_
  simp
theorem unitaryProjection_apply (z : σ.E) : eKL σ z = ∫ k : MaximalCompactGL ℂ 2, σ.ρ k.1 z ∂hm _ := rfl
theorem inner_unitaryProjection (y z : σ.E) : ⟪y, eKL σ z⟫_ℂ = ∫ k : MaximalCompactGL ℂ 2, ⟪y, σ.ρ k.1 z⟫_ℂ ∂hm _ :=
  (integral_inner (integrable_maximalCompact_orbit_complex σ z) y).symm
theorem unitaryProjection_fixed (z : σ.E) {k : GL (Fin 2) ℂ} (hk : k ∈ MaximalCompactGL ℂ 2) : σ.ρ k (eKL σ z) = eKL σ z := by
  have := maximalCompact_haar
  have c := (σ.ρ k).toLinearIsometry.integral_comp_comm (fun k' : MaximalCompactGL ℂ 2 => σ.ρ k'.1 z) (μ := hm _)
  simp only [LinearIsometryEquiv.coe_toLinearIsometry] at c
  rw [unitaryProjection_apply, ← c]
  have e : ∀ k' : MaximalCompactGL ℂ 2, σ.ρ k (σ.ρ k'.1 z) = σ.ρ (⟨k, hk⟩ * k' : MaximalCompactGL ℂ 2).1 z := fun k' => by
    rw [Subgroup.coe_mul, map_mul]; rfl
  simp_rw [e]
  exact integral_mul_left_eq_self (fun k' : MaximalCompactGL ℂ 2 => σ.ρ k'.1 z) (⟨k, hk⟩ : MaximalCompactGL ℂ 2)
theorem unitaryProjection_of_fixed {y : σ.E} (h : ∀ k ∈ MaximalCompactGL ℂ 2, σ.ρ k y = y) : eKL σ y = y := by
  have := maximalCompact_prob
  rw [unitaryProjection_apply]
  simp_rw [fun k : MaximalCompactGL ℂ 2 => h k.1 k.2]
  simp
theorem rmul (g h : GL (Fin 2) ℂ) (x : σ.E) : σ.ρ (g * h) x = σ.ρ g (σ.ρ h x) := by rw [map_mul]; rfl
theorem inner_rho (h : GL (Fin 2) ℂ) (x y : σ.E) : ⟪σ.ρ h x, y⟫_ℂ = ⟪x, σ.ρ h⁻¹ y⟫_ℂ := by
  conv_lhs => rw [show y = σ.ρ h (σ.ρ h⁻¹ y) by rw [← rmul, mul_inv_cancel, map_one]; rfl]
  exact (σ.ρ h).inner_map_map x _
theorem irr_zero {w : σ.E} (hw : w ≠ 0) {z : σ.E} (h : ∀ g, ⟪σ.ρ g w, z⟫_ℂ = 0) : z = 0 := by
  set W : Submodule ℂ σ.E := { carrier := {z | ∀ g, ⟪σ.ρ g w, z⟫_ℂ = 0}
                               add_mem' := fun {a b} ha hb g => by rw [inner_add_right, ha g, hb g, add_zero]
                               zero_mem' := fun g => inner_zero_right _
                               smul_mem' := fun c {a} ha g => by rw [inner_smul_right, ha g, mul_zero] }
  have cl : IsClosed (W : Set σ.E) := by
    have : (W : Set σ.E) = ⋂ g, {z | ⟪σ.ρ g w, z⟫_ℂ = 0} := by ext; simp [W]
    rw [this]; exact isClosed_iInter fun g => isClosed_eq (continuous_const.inner continuous_id) continuous_const
  rcases σ.irr W cl (fun g x hx h' => by
    show ⟪σ.ρ h' w, σ.ρ g x⟫_ℂ = 0
    rw [show σ.ρ h' w = σ.ρ g (σ.ρ (g⁻¹ * h') w) by rw [← rmul, mul_inv_cancel_left], LinearIsometryEquiv.inner_map_map]
    exact hx _) with e | e
  · have : z ∈ W := h
    rw [e] at this; exact this
  · have : w ∈ W := by rw [e]; trivial
    have := this 1
    rw [map_one] at this
    exact absurd (inner_self_eq_zero.1 this) hw
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open MeasureTheory Set Filter Topology Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath SymplecticTransfer
def vs (u₁ u₂ : ℂ) : GL (Fin 2) ℂ → ℂ := (sph_ex u₁ u₂).choose
theorem sphericalVector_continuous_equivariant_one (u₁ u₂ : ℂ) : Continuous (vs u₁ u₂) ∧ Eqv (ch2 u₁ u₂) (vs u₁ u₂) ∧ ∀ k ∈ MaximalCompactGL ℂ 2, vs u₁ u₂ k = 1 :=
  (sph_ex u₁ u₂).choose_spec
def ωs (u₁ u₂ : ℂ) (h : GL (Fin 2) ℂ) : ℂ := UnitaryAverage (vs u₁ u₂) h
structure HasSphericalVector (σ : URep (GL (Fin 2) ℂ)) (ω : GL (Fin 2) ℂ → ℂ) : Prop where
  ex : ∃ x : σ.E, x ≠ 0 ∧ ∀ k ∈ MaximalCompactGL ℂ 2, σ.ρ k x = x
  sph : ∀ y : σ.E, (∀ k ∈ MaximalCompactGL ℂ 2, σ.ρ k y = y) → ∀ h, eKL σ (σ.ρ h y) = ω h • y
theorem zero_of_K {χ : Fin 2 → ℂ → ℂ} {f : GL (Fin 2) ℂ → ℂ} (hf : Eqv χ f) (h : ∀ k ∈ MaximalCompactGL ℂ 2, f k = 0) : f = 0 := by
  funext g
  obtain ⟨b, hb, k, hk, rfl⟩ := A.iwasawa_exists_mem_BB_mul_mem_KK g
  rw [show b * k = b * k * 1 by rw [mul_one], mul_one, hf _ _ hb, h k hk, mul_zero]; rfl
theorem L1 (σ : URep (GL (Fin 2) ℂ)) {χ : Fin 2 → ℂ → ℂ} {f f₀ v : GL (Fin 2) ℂ → ℂ} (fc : Continuous f) (f₀c : Continuous f₀)
    (hf : Eqv χ f) (hv : Eqv χ v) (v1 : ∀ k ∈ MaximalCompactGL ℂ 2, v k = 1) {w : σ.E} (C : ∀ g, ⟪w, σ.ρ g w⟫_ℂ = pr f₀ f g) (g h) :
    ⟪σ.ρ h w, eKL σ (σ.ρ g w)⟫_ℂ = pr f₀ v h⁻¹ * UnitaryAverage f g := by
  rw [inner_unitaryProjection]
  have e1 : ∀ k : MaximalCompactGL ℂ 2, ⟪σ.ρ h w, σ.ρ k.1 (σ.ρ g w)⟫_ℂ = ∫ k' : MaximalCompactGL ℂ 2, conj (f₀ k'.1) * f (k'.1 * (h⁻¹ * k.1 * g)) ∂hm _ :=
    fun k => by rw [inner_rho, ← rmul, ← rmul, C, pr]
  simp_rw [e1]
  have c : Continuous fun p : MaximalCompactGL ℂ 2 × MaximalCompactGL ℂ 2 => conj (f₀ p.2.1) * f (p.2.1 * (h⁻¹ * p.1.1 * g)) :=
    ((Complex.continuous_conj.comp (f₀c.comp (continuous_subtype_val.comp continuous_snd)))).mul
      (fc.comp ((continuous_subtype_val.comp continuous_snd).mul ((continuous_const.mul
        (continuous_subtype_val.comp continuous_fst)).mul continuous_const)))
  rw [integral_integral_swap (f := fun k k' : MaximalCompactGL ℂ 2 => conj (f₀ k'.1) * f (k'.1 * (h⁻¹ * k.1 * g))) (integrable_unitary_prod_of_continuous c)]
  have e2 : ∀ k' : MaximalCompactGL ℂ 2, ∫ k : MaximalCompactGL ℂ 2, conj (f₀ k'.1) * f (k'.1 * (h⁻¹ * k.1 * g)) ∂hm _ =
      conj (f₀ k'.1) * v (k'.1 * h⁻¹) * UnitaryAverage f g := fun k' => by
    rw [integral_const_mul, mul_assoc, UnitaryAverage, ← prodF hf hv v1]; simp only [mul_assoc]
  simp_rw [e2]
  rw [integral_mul_const, pr]
theorem pr_inv {u₁ u₂ : ℂ} {f₀ v₀ : GL (Fin 2) ℂ → ℂ} (v₀c : Continuous v₀) (hv₀ : Eqv (ch2 (-u₁) (-u₂)) v₀)
    (e : ∀ k ∈ MaximalCompactGL ℂ 2, v₀ k = conj (f₀ k)) (h : GL (Fin 2) ℂ) : pr f₀ (vs u₁ u₂) h⁻¹ = UnitaryAverage v₀ h := by
  obtain ⟨vc, hv, v1⟩ := sphericalVector_continuous_equivariant_one u₁ u₂
  set H : GL (Fin 2) ℂ → ℂ := fun x => v₀ (x * h) * vs u₁ u₂ x
  have Hc : Continuous H := (v₀c.comp (continuous_id.mul continuous_const)).mul vc
  have HD : EqD H := fun b x tr => by
    simp only [H]
    rw [mul_assoc, hv₀ _ _ tr, hv _ _ tr, ← borelCharacter_mul_neg_eq_modulus_complex u₁ u₂ tr]; ring
  have := LocalHarmonicAnalysis.Lr.inv 2 H Hc HD h⁻¹
  simp only [H, inv_mul_cancel_right] at this
  rw [pr, UnitaryAverage]
  convert this using 1
  · refine integral_congr_ae (.of_forall fun k => ?_); simp only; rw [e _ k.2]
  · refine integral_congr_ae (.of_forall fun k => ?_); simp only; rw [v1 _ k.2, mul_one]
theorem spherical_complexPlace {u₁ u₂ : ℂ} (hu : |(u₁ - u₂).re| < 1) (σ : URep (GL (Fin 2) ℂ)) {a : σ.E} (ha : a ≠ 0)
    {P : Submodule ℂ (GL (Fin 2) ℂ → ℂ)} (hP : P ≤ PrincipalSeriesSubmodule₂ (ch2 u₁ u₂)) (gk : IsGK P) {T}
    (hT : IsGKModuleMap (MonoidHom.id _) P (LinearMap.range (cf σ 1 a)) T) (h0 : ∃ f ∈ P, T f ≠ 0) : HasSphericalVector σ (ωs u₁ u₂) := by
  obtain ⟨f, hfP, hf0⟩ := h0
  obtain ⟨w, hw⟩ := (hT f hfP).1
  have w0 : w.1 ≠ 0 := fun e => hf0 (by rw [← hw, show w = 0 from Subtype.ext e, map_zero])
  obtain ⟨f₀, hf₀P, hco⟩ := standardModule_coefficients ext LocalHarmonicAnalysis.Lr.inv 2 σ a (ch2 u₁ u₂) P T ha (fun i => G.qcC 0 _) hP gk hT w
  have C : ∀ g, ⟪w.1, σ.ρ g w.1⟫_ℂ = pr f₀ f g := hco f hfP w hw.symm
  have pf : f ∈ principalSeriesKFinite (ch2 u₁ u₂) := hP hfP
  have pf₀ : f₀ ∈ principalSeriesKFinite (ch2 u₁ u₂) := hP hf₀P
  have fc := smC pf.1; have f₀c := smC pf₀.1
  have hf := equivariant_of_mem_principalSeries_complex pf; have hf₀ := equivariant_of_mem_principalSeries_complex pf₀
  obtain ⟨vc, hv, v1⟩ := sphericalVector_continuous_equivariant_one u₁ u₂
  have hL1 := L1 σ fc f₀c hf hv v1 C
  have fne : f ≠ 0 := fun e => hf0 (by rw [e, map_zero])
  have cK : ∀ (u v : ℂ) (t : GL (Fin 2) ℂ), t ∈ MaximalCompactGL ℂ 2 → t.val.BlockTriangular id → cB (ch2 u v) t = 1 := fun u v t ht tr => by
    rw [borelCharacter_unramified_complex _ _ tr, B.norm_diag_eq_one_of_triangular_compact tr ht 0, B.norm_diag_eq_one_of_triangular_compact tr ht 1]; simp
  have pK : ∀ (u v : ℂ) (t : GL (Fin 2) ℂ), t ∈ MaximalCompactGL ℂ 2 → t.val.BlockTriangular id → ∏ i, ch2 u v i (t.val i i) = 1 := fun u v t ht tr => by
    rw [Fin.prod_univ_two]; simp only [ch2, complexCharacter_zero_eq_norm_cpow, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [B.norm_diag_eq_one_of_triangular_compact tr ht 0, B.norm_diag_eq_one_of_triangular_compact tr ht 1]; simp
  obtain ⟨v₀, hv₀, ev₀, v₀c, -⟩ := (ext (𝕜 := ℂ) 2).2.2 (ch2 (-u₁) (-u₂)) (fun x => conj (f₀ x)) (fun i => G.qcC 0 _)
    (fun t ht tr k hk => by
      show conj (f₀ (t * k)) = (∏ i, ch2 (-u₁) (-u₂) i (t.val i i)) * conj (f₀ k)
      rw [hf₀ _ _ tr, cK _ _ t ht tr, pK _ _ t ht tr, one_mul, one_mul])
  have v₀c' := v₀c (Complex.continuous_conj.comp f₀c)
  have v₀ne : v₀ ≠ 0 := fun e => by
    have : f₀ = 0 := zero_of_K hf₀ fun k hk => by
      have := ev₀ k hk; rw [e] at this; simpa using this.symm
    have c1 := C 1
    rw [this] at c1; simp [pr] at c1; exact w0 (by rw [c1]; rfl)
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, UnitaryAverage f g₀ ≠ 0 := by
    by_contra! hc; exact fne (eq_zero_of_spherical_averages_eq_zero_complex hu fc hf hc)
  obtain ⟨h₀, hh₀⟩ : ∃ h₀, UnitaryAverage v₀ h₀ ≠ 0 := by
    by_contra! hc
    exact v₀ne (eq_zero_of_spherical_averages_eq_zero_complex (a := -u₁) (b := -u₂) (by rw [show -u₁ - -u₂ = -(u₁ - u₂) by ring, Complex.neg_re, abs_neg]; exact hu) v₀c' hv₀ hc)
  have hB : ∀ h, pr f₀ (vs u₁ u₂) h⁻¹ = UnitaryAverage v₀ h := pr_inv v₀c' hv₀ ev₀
  obtain ⟨x₀, hx₀⟩ : ∃ x, x = eKL σ (σ.ρ g₀ w.1) := ⟨_, rfl⟩
  have x0 : x₀ ≠ 0 := fun e => by
    have := hL1 g₀ h₀; rw [hB, ← hx₀, e, inner_zero_right] at this
    exact mul_ne_zero hh₀ hg₀ this.symm
  have line : ∀ g, eKL σ (σ.ρ g w.1) = (UnitaryAverage f g / UnitaryAverage f g₀) • x₀ := fun g => by
    refine sub_eq_zero.1 (irr_zero σ w0 fun h => ?_)
    rw [inner_sub_right, inner_smul_right, hx₀, hL1, hL1]; field_simp; ring
  have all : ∀ z, ∃ c : ℂ, eKL σ z = c • x₀ := by
    set S := Submodule.span ℂ (range fun g => σ.ρ g w.1)
    set Z := (ℂ ∙ x₀).comap (eKL σ).toLinearMap
    have SZ : S ≤ Z := Submodule.span_le.2 (by
      rintro _ ⟨g, rfl⟩; exact Submodule.mem_span_singleton.2 ⟨_, (line g).symm⟩)
    have Zc : IsClosed (Z : Set σ.E) := (Submodule.closed_of_finiteDimensional (ℂ ∙ x₀)).preimage (eKL σ).continuous
    have top : S.topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro z hz
      exact irr_zero σ w0 fun g => hz _ (Submodule.subset_span ⟨g, rfl⟩)
    intro z
    have : z ∈ Z := Submodule.topologicalClosure_minimal S SZ Zc (top ▸ Submodule.mem_top)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨c, hc.symm⟩
  have ic : ∀ (h : GL (Fin 2) ℂ), Continuous fun k : MaximalCompactGL ℂ 2 => σ.ρ (h * k.1 * g₀) w.1 := fun h =>
    (σ.cont w.1).comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have ii : ∀ h, Integrable (fun k : MaximalCompactGL ℂ 2 => σ.ρ (h * k.1 * g₀) w.1) (hm _) := fun h => by
    have := maximalCompact_prob; exact (ic h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have sx : ∀ h, eKL σ (σ.ρ h x₀) = ωs u₁ u₂ h • x₀ := fun h => by
    have e1 : σ.ρ h x₀ = ∫ k : MaximalCompactGL ℂ 2, σ.ρ (h * k.1 * g₀) w.1 ∂hm _ := by
      have c := (σ.ρ h).toLinearIsometry.integral_comp_comm (fun k : MaximalCompactGL ℂ 2 => σ.ρ k.1 (σ.ρ g₀ w.1)) (μ := hm _)
      simp only [LinearIsometryEquiv.coe_toLinearIsometry] at c
      rw [hx₀, unitaryProjection_apply, ← c]; simp only [rmul]
    rw [e1, ← (eKL σ).integral_comp_comm (ii h)]
    refine sub_eq_zero.1 (irr_zero σ w0 fun z => ?_)
    have ii2 : Integrable (fun k : MaximalCompactGL ℂ 2 => eKL σ (σ.ρ (h * k.1 * g₀) w.1)) (hm _) := (eKL σ).integrable_comp (ii h)
    rw [inner_sub_right, inner_smul_right, ← integral_inner ii2]
    simp_rw [hL1]
    rw [integral_const_mul, integral_unitary_average_product_formula fc hf hv v1, ωs, hx₀, hL1]; ring
  refine ⟨⟨x₀, x0, fun k hk => by rw [hx₀]; exact unitaryProjection_fixed σ _ hk⟩, fun y hy h => ?_⟩
  obtain ⟨c, hc⟩ := all y
  rw [unitaryProjection_of_fixed σ hy] at hc
  rw [hc, map_smul, map_smul, sx, smul_comm]
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open MeasureTheory Set Filter Topology Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath SymplecticTransfer LocalHarmonicAnalysis
section
variable {H : Type} [Group H] [TopologicalSpace H] (E : URep H) (j : GL (Fin 2) ℂ →* H) (hj : Continuous j)
include hj
theorem continuous_maximalCompact_orbit_comp_complex (z : E.E) : Continuous fun k : MaximalCompactGL ℂ 2 => E.ρ (j k.1) z := (E.cont z).comp (hj.comp continuous_subtype_val)
theorem integrable_maximalCompact_orbit_comp_complex (z : E.E) : Integrable (fun k : MaximalCompactGL ℂ 2 => E.ρ (j k.1) z) (hm _) := by
  have := maximalCompact_prob
  exact (continuous_maximalCompact_orbit_comp_complex E j hj z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
def eKj : E.E →L[ℂ] E.E := LinearMap.mkContinuous
  { toFun := fun z => ∫ k : MaximalCompactGL ℂ 2, E.ρ (j k.1) z ∂hm _
    map_add' := fun x y => by simp only [map_add]; exact integral_add (integrable_maximalCompact_orbit_comp_complex E j hj x) (integrable_maximalCompact_orbit_comp_complex E j hj y)
    map_smul' := fun c x => by simp only [map_smul, RingHom.id_apply]; exact integral_smul c _ } 1 fun z => by
  have := maximalCompact_prob
  simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
  refine (norm_integral_le_of_norm_le_const (C := ‖z‖) (.of_forall fun k : MaximalCompactGL ℂ 2 => ((E.ρ (j k.1)).norm_map z).le)).trans ?_
  simp
theorem eKj_ap (z : E.E) : eKj E j hj z = ∫ k : MaximalCompactGL ℂ 2, E.ρ (j k.1) z ∂hm _ := rfl
theorem eKj_of_fix {y : E.E} (h : ∀ k ∈ MaximalCompactGL ℂ 2, E.ρ (j k) y = y) : eKj E j hj y = y := by
  have := maximalCompact_prob
  rw [eKj_ap]
  simp_rw [fun k : MaximalCompactGL ℂ 2 => h k.1 k.2]
  simp
omit hj in
theorem rep_mul_apply_complex (g h : H) (x : E.E) : E.ρ (g * h) x = E.ρ g (E.ρ h x) := by rw [map_mul]; rfl
theorem eKj_comm {c : H} (hc : ∀ a, c * j a = j a * c) (z : E.E) : eKj E j hj (E.ρ c z) = E.ρ c (eKj E j hj z) := by
  have cc := (E.ρ c).toLinearIsometry.integral_comp_comm (fun k : MaximalCompactGL ℂ 2 => E.ρ (j k.1) z) (μ := hm _)
  simp only [LinearIsometryEquiv.coe_toLinearIsometry] at cc
  rw [eKj_ap, eKj_ap, ← cc]
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp only; rw [← rep_mul_apply_complex, ← rep_mul_apply_complex, hc]
theorem eKj_fix (z : E.E) {k : GL (Fin 2) ℂ} (hk : k ∈ MaximalCompactGL ℂ 2) : E.ρ (j k) (eKj E j hj z) = eKj E j hj z := by
  have := maximalCompact_haar
  have cc := (E.ρ (j k)).toLinearIsometry.integral_comp_comm (fun k' : MaximalCompactGL ℂ 2 => E.ρ (j k'.1) z) (μ := hm _)
  simp only [LinearIsometryEquiv.coe_toLinearIsometry] at cc
  rw [eKj_ap, ← cc]
  have e : ∀ k' : MaximalCompactGL ℂ 2, E.ρ (j k) (E.ρ (j k'.1) z) = E.ρ (j (⟨k, hk⟩ * k' : MaximalCompactGL ℂ 2).1) z := fun k' => by
    rw [← rep_mul_apply_complex, ← map_mul]; rfl
  simp_rw [e]
  exact integral_mul_left_eq_self (fun k' : MaximalCompactGL ℂ 2 => E.ρ (j k'.1) z) (⟨k, hk⟩ : MaximalCompactGL ℂ 2)
theorem mvE (dec : ∀ g : H, ∃ c g₀, g = c * j g₀ ∧ ∀ a, c * j a = j a * c) {A : URep (GL (Fin 2) ℂ)} {ω : GL (Fin 2) ℂ → ℂ}
    (S : HasSphericalVector A ω) (hA : BoundedIntertwiners A (ur E) j ≠ ⊥) :
    (∀ y : E.E, (∀ k ∈ MaximalCompactGL ℂ 2, E.ρ (j k) y = y) → ∀ h, eKj E j hj (E.ρ (j h) y) = ω h • y) ∧
      ∃ y : E.E, y ≠ 0 ∧ ∀ k ∈ MaximalCompactGL ℂ 2, E.ρ (j k) y = y := by
  obtain ⟨κ, hκ, κ0⟩ := (Submodule.ne_bot_iff _).1 hA
  have κe : ∀ g u, κ (A.ρ g u) = E.ρ (j g) (κ u) := hκ
  have κK : ∀ x, κ (eKL A x) = eKj E j hj (κ x) := fun x => by
    rw [unitaryProjection_apply, eKj_ap, ← κ.integral_comp_comm (integrable_maximalCompact_orbit_complex A x)]
    exact integral_congr_ae (.of_forall fun k => κe _ _)
  have inj : ∀ x, κ x = 0 → x = 0 := by
    set W : Submodule ℂ A.E := LinearMap.ker κ.toLinearMap
    rcases A.irr W (isClosed_eq κ.continuous continuous_const) (fun g x hx => by
      show κ (A.ρ g x) = 0; rw [κe]; have : κ x = 0 := hx; rw [this, map_zero]) with e | e
    · intro x hx; have : x ∈ W := hx; rw [e] at this; exact this
    · exact absurd (ContinuousLinearMap.ext fun x => (show κ x = 0 from (e ▸ Submodule.mem_top : x ∈ W))) κ0
  refine ⟨fun y hy h => ?_, ?_⟩
  · set Q : E.E →L[ℂ] E.E := eKj E j hj ∘L (E.ρ (j h)).toContinuousLinearEquiv.toContinuousLinearMap ∘L eKj E j hj -
      ω h • eKj E j hj
    have Qc : ∀ c : H, (∀ a, c * j a = j a * c) → ∀ z, Q (E.ρ c z) = E.ρ c (Q z) := fun c hc z => by
      simp only [Q, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      rw [eKj_comm E j hj hc, ← rep_mul_apply_complex, ← hc, rep_mul_apply_complex, eKj_comm E j hj hc, map_sub, map_smul]
    have Qκ : ∀ x, Q (κ x) = 0 := fun x => by
      simp only [Q, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      rw [← κK, ← κe, ← κK, S.sph _ (fun k hk => unitaryProjection_fixed A x hk) h, map_smul, sub_self]
    set W : Submodule ℂ E.E := { carrier := {z | ∀ g, Q (E.ρ g z) = 0}
                                 add_mem' := fun {a b} ha hb g => by rw [map_add, map_add, ha g, hb g, add_zero]
                                 zero_mem' := fun g => by rw [map_zero, map_zero]
                                 smul_mem' := fun c {a} ha g => by rw [map_smul, map_smul, ha g, smul_zero] }
    have cl : IsClosed (W : Set E.E) := by
      have : (W : Set E.E) = ⋂ g, {z | Q (E.ρ g z) = 0} := by ext; simp [W]
      rw [this]; exact isClosed_iInter fun g => isClosed_eq (Q.continuous.comp (E.ρ g).continuous) continuous_const
    have := A.nontriv
    obtain ⟨x, hx⟩ := exists_ne (0 : A.E)
    have mem : κ x ∈ W := fun g => by
      obtain ⟨c, g₀, rfl, hc⟩ := dec g
      rw [rep_mul_apply_complex, ← κe, Qc c hc, Qκ, map_zero]
    rcases E.irr W cl (fun g z hz g' => by show Q (E.ρ g' (E.ρ g z)) = 0; rw [← rep_mul_apply_complex]; exact hz _) with e | e
    · exact absurd (by have : κ x ∈ W := mem; rw [e] at this; exact this) (fun h' => hx (inj x h'))
    · have hQy : Q y = 0 := by have := (e ▸ Submodule.mem_top : y ∈ W) 1; rw [map_one] at this; exact this
      simp only [Q, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hQy
      rw [eKj_of_fix E j hj hy] at hQy
      exact sub_eq_zero.1 hQy
  · obtain ⟨x, x0, hx⟩ := S.ex
    exact ⟨κ x, fun e => x0 (inj x e), fun k hk => by rw [← κe, hx k hk]⟩
end
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open MeasureTheory Set Filter Topology Matrix
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
def a1 (k : GL (Fin 2) ℂ) : ℝ := ‖k.val 1 0‖ ^ 2 - ‖k.val 1 1‖ ^ 2
def mm (k : GL (Fin 2) ℂ) : ℂ := k.val 0 0 * conj (k.val 1 0) - k.val 0 1 * conj (k.val 1 1)
theorem unit_rel {k : GL (Fin 2) ℂ} (hk : k ∈ MaximalCompactGL ℂ 2) :
    ‖k.val 0 0‖ ^ 2 + ‖k.val 1 0‖ ^ 2 = 1 ∧ ‖k.val 0 1‖ ^ 2 + ‖k.val 1 1‖ ^ 2 = 1 ∧
    ‖k.val 0 0‖ ^ 2 + ‖k.val 0 1‖ ^ 2 = 1 ∧ ‖k.val 1 0‖ ^ 2 + ‖k.val 1 1‖ ^ 2 = 1 ∧
    k.val 0 0 * conj (k.val 1 0) + k.val 0 1 * conj (k.val 1 1) = 0 := by
  have h1 : k.valᴴ * k.val = 1 := Loc.mem_unitaryMaximalCompact.1 hk
  have h2 : k.val * k.valᴴ = 1 := mul_eq_one_comm.1 h1
  have c := fun i j => congrFun (congrFun h1 i) j
  have r := fun i j => congrFun (congrFun h2 i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.one_apply] at c r
  have n : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  have n' : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by rw [Complex.star_def, Complex.mul_conj']; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := c 0 0; simp at this; exact_mod_cast (by rw [Complex.ofReal_add, n, n]; exact this : ((‖k.val 0 0‖ ^ 2 + ‖k.val 1 0‖ ^ 2 : ℝ) : ℂ) = 1)
  · have := c 1 1; simp at this; exact_mod_cast (by rw [Complex.ofReal_add, n, n]; exact this : ((‖k.val 0 1‖ ^ 2 + ‖k.val 1 1‖ ^ 2 : ℝ) : ℂ) = 1)
  · have := r 0 0; simp at this; exact_mod_cast (by rw [Complex.ofReal_add, n', n']; exact this : ((‖k.val 0 0‖ ^ 2 + ‖k.val 0 1‖ ^ 2 : ℝ) : ℂ) = 1)
  · have := r 1 1; simp at this; exact_mod_cast (by rw [Complex.ofReal_add, n', n']; exact this : ((‖k.val 1 0‖ ^ 2 + ‖k.val 1 1‖ ^ 2 : ℝ) : ℂ) = 1)
  · have := r 0 1; simpa [Complex.star_def] using this
theorem sq_add_norm_sq_eq_one_of_mem_unitary (k : GL (Fin 2) ℂ) (hk : k ∈ MaximalCompactGL ℂ 2) : a1 k ^ 2 + ‖mm k‖ ^ 2 = 1 := by
  obtain ⟨c0, c1, r0, r1, o⟩ := unit_rel hk
  have hm : mm k = 2 * (k.val 0 0 * conj (k.val 1 0)) := by rw [mm]; linear_combination -o
  rw [hm, norm_mul, norm_mul, Complex.norm_conj, a1]
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this]
  have e1 : ‖k.val 1 1‖ ^ 2 = 1 - ‖k.val 1 0‖ ^ 2 := by linarith
  have e2 : ‖k.val 0 0‖ ^ 2 = 1 - ‖k.val 1 0‖ ^ 2 := by linarith
  nlinarith [e1, e2]
def s1 : GL (Fin 2) ℂ := dd 1 (-1) one_ne_zero (neg_ne_zero.2 one_ne_zero)
def s3 : GL (Fin 2) ℂ := dd 1 Complex.I one_ne_zero Complex.I_ne_zero
def s2 : GL (Fin 2) ℂ := ⟨!![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹; -(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹],
  !![(Real.sqrt 2 : ℂ)⁻¹, -(Real.sqrt 2 : ℂ)⁻¹; (Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹], by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> first | linear_combination h | linear_combination 2 * h | linear_combination (-2) * h | linear_combination -h, by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> first | linear_combination h | linear_combination 2 * h | linear_combination (-2) * h | linear_combination -h⟩
theorem s1_mem : s1 ∈ MaximalCompactGL ℂ 2 := by
  rw [MaximalCompactGL, Loc.mem_unitaryMaximalCompact]; ext i j; fin_cases i <;> fin_cases j <;> simp [s1, dd, Matrix.mul_apply, Fin.sum_univ_two]
theorem s3_mem : s3 ∈ MaximalCompactGL ℂ 2 := by
  rw [MaximalCompactGL, Loc.mem_unitaryMaximalCompact]; ext i j; fin_cases i <;> fin_cases j <;> simp [s3, dd, Matrix.mul_apply, Fin.sum_univ_two]
theorem s2_mem : s2 ∈ MaximalCompactGL ℂ 2 := by
  rw [MaximalCompactGL, Loc.mem_unitaryMaximalCompact]
  have h : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  ext i j; fin_cases i <;> fin_cases j <;> simp [s2, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal] <;>
    field_simp <;> first | linear_combination h | linear_combination 2 * h | linear_combination (-2) * h | linear_combination -h
theorem a1_s1 (k : GL (Fin 2) ℂ) : a1 (s1 * k) = a1 k := by simp [a1, s1, dd, Matrix.mul_apply, Fin.sum_univ_two]
theorem mm_s1_mul (k : GL (Fin 2) ℂ) : mm (s1 * k) = -mm k := by simp [mm, s1, dd, Matrix.mul_apply, Fin.sum_univ_two]; ring
theorem a1_s3 (k : GL (Fin 2) ℂ) : a1 (s3 * k) = a1 k := by simp [a1, s3, dd, Matrix.mul_apply, Fin.sum_univ_two]
theorem re_mm_s3_mul (k : GL (Fin 2) ℂ) : (mm (s3 * k)).re = (mm k).im := by
  simp [mm, s3, dd, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]; ring
theorem a1_s2 (k : GL (Fin 2) ℂ) (hk : k ∈ MaximalCompactGL ℂ 2) : a1 (s2 * k) = -(mm k).re := by
  obtain ⟨c0, c1, -, -, -⟩ := unit_rel hk
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  simp only [a1, mm, s2, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at c0 c1 ⊢
  simp only [Complex.sq_norm, Complex.normSq_apply, ← Complex.ofReal_inv] at c0 c1 ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.inv_re, Complex.inv_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.conj_re,
    Complex.conj_im, Complex.normSq_ofReal] at c0 c1 ⊢
  have hu0 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, h]; norm_num
  generalize (Real.sqrt 2)⁻¹ = u at hu0 ⊢
  have hu : u ^ 2 = 1 / 2 := hu0
  linear_combination u ^ 2 * (c0 - c1) - 2 * ((k.val 0 0).re * (k.val 1 0).re + (k.val 0 0).im * (k.val 1 0).im
    - (k.val 0 1).re * (k.val 1 1).re - (k.val 0 1).im * (k.val 1 1).im) * hu
theorem integrable_restrict_unitary_real {F : GL (Fin 2) ℂ → ℝ} (h : Continuous F) : Integrable (fun k : MaximalCompactGL ℂ 2 => F k.1) (hm _) := by
  have := maximalCompact_prob
  exact (h.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem integral_unitary_mul_left {F : GL (Fin 2) ℂ → ℝ} {s : GL (Fin 2) ℂ} (hs : s ∈ MaximalCompactGL ℂ 2) :
    ∫ k : MaximalCompactGL ℂ 2, F (s * k.1) ∂hm _ = ∫ k : MaximalCompactGL ℂ 2, F k.1 ∂hm _ := by
  have := maximalCompact_haar
  exact integral_mul_left_eq_self (fun k : MaximalCompactGL ℂ 2 => F k.1) (⟨s, hs⟩ : MaximalCompactGL ℂ 2)
theorem a1_cont : Continuous a1 := by
  unfold a1; fun_prop
theorem continuous_auxMap : Continuous mm := by
  unfold mm; fun_prop
theorem second_moments_maximalCompact : ∫ k : MaximalCompactGL ℂ 2, a1 k.1 ^ 2 ∂hm _ = 1 / 3 ∧ ∫ k : MaximalCompactGL ℂ 2, (mm k.1).re ^ 2 ∂hm _ = 1 / 3 ∧
    ∫ k : MaximalCompactGL ℂ 2, a1 k.1 * (mm k.1).re ∂hm _ = 0 := by
  have := maximalCompact_prob
  have e1 : ∫ k : MaximalCompactGL ℂ 2, a1 k.1 ^ 2 ∂hm _ = ∫ k : MaximalCompactGL ℂ 2, (mm k.1).re ^ 2 ∂hm _ := by
    rw [← integral_unitary_mul_left (F := fun k => a1 k ^ 2) s2_mem]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only; rw [a1_s2 _ k.2, neg_sq]
  have e2 : ∫ k : MaximalCompactGL ℂ 2, (mm k.1).re ^ 2 ∂hm _ = ∫ k : MaximalCompactGL ℂ 2, (mm k.1).im ^ 2 ∂hm _ := by
    rw [← integral_unitary_mul_left (F := fun k => (mm k).re ^ 2) s3_mem]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only; rw [re_mm_s3_mul]
  have i1 := integrable_restrict_unitary_real (F := fun k => a1 k ^ 2) (a1_cont.pow 2)
  have i2 := integrable_restrict_unitary_real (F := fun k => (mm k).re ^ 2) ((Complex.continuous_re.comp continuous_auxMap).pow 2)
  have i3 := integrable_restrict_unitary_real (F := fun k => (mm k).im ^ 2) ((Complex.continuous_im.comp continuous_auxMap).pow 2)
  have sum : ∫ k : MaximalCompactGL ℂ 2, (a1 k.1 ^ 2 + (mm k.1).re ^ 2 + (mm k.1).im ^ 2) ∂hm _ = 1 := by
    have : ∀ k : MaximalCompactGL ℂ 2, a1 k.1 ^ 2 + (mm k.1).re ^ 2 + (mm k.1).im ^ 2 = 1 := fun k => by
      have := sq_add_norm_sq_eq_one_of_mem_unitary k.1 k.2
      rw [Complex.sq_norm, Complex.normSq_apply] at this; nlinarith
    simp_rw [this]; simp
  rw [integral_add (f := fun k : MaximalCompactGL ℂ 2 => a1 k.1 ^ 2 + (mm k.1).re ^ 2) (i1.add i2) i3, integral_add i1 i2, ← e2, ← e1] at sum
  refine ⟨by linarith, by linarith, ?_⟩
  have e3 : ∫ k : MaximalCompactGL ℂ 2, a1 k.1 * (mm k.1).re ∂hm _ = -∫ k : MaximalCompactGL ℂ 2, a1 k.1 * (mm k.1).re ∂hm _ := by
    conv_lhs => rw [← integral_unitary_mul_left (F := fun k => a1 k * (mm k).re) s1_mem]
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only; rw [a1_s1, mm_s1_mul, Complex.neg_re, mul_neg]
  linarith
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open MeasureTheory Set Filter Topology Matrix
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
theorem exists_bound_unitary_Icc {F : MaximalCompactGL ℂ 2 → ℝ → ℂ} (hF : Continuous (Function.uncurry F)) (t₀ : ℝ) :
    ∃ C, ∀ k, ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ‖F k t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1))).exists_bound_of_continuousOn
    hF.continuousOn
  exact ⟨C, fun k t ht => hC (k, t) ⟨mem_univ _, ht⟩⟩
theorem hasDerivAt_integral_maximalCompact {F F' : ℝ → MaximalCompactGL ℂ 2 → ℂ} (hF : Continuous fun p : MaximalCompactGL ℂ 2 × ℝ => F p.2 p.1)
    (hF' : Continuous fun p : MaximalCompactGL ℂ 2 × ℝ => F' p.2 p.1) (hd : ∀ k t, HasDerivAt (fun t => F t k) (F' t k) t) (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ k, F t k ∂hm (MaximalCompactGL ℂ 2)) (∫ k, F' t₀ k ∂hm (MaximalCompactGL ℂ 2)) t₀ := by
  have := maximalCompact_prob
  obtain ⟨C, hC⟩ := exists_bound_unitary_Icc (F := fun k t => F' t k) hF' t₀
  have cF : ∀ t, Continuous (F t) := fun t => hF.comp (continuous_id.prodMk continuous_const)
  have cF' : ∀ t, Continuous (F' t) := fun t => hF'.comp (continuous_id.prodMk continuous_const)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (t₀ - 1) (t₀ + 1)) (bound := fun _ => C)
    (Ioo_mem_nhds (by linarith) (by linarith)) (.of_forall fun t => (cF t).aestronglyMeasurable)
    ((cF t₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (cF' t₀).aestronglyMeasurable
    (.of_forall fun k t ht => hC k t (Ioo_subset_Icc_self ht)) (integrable_const C)
    (.of_forall fun k t ht => hd k t)).2
theorem second_deriv_unitary_average_along_curves {Γ : ℝ × ℝ → ℂ} (hΓ : ContDiff ℝ 2 Γ) {c c' c'' : MaximalCompactGL ℂ 2 → ℝ → ℝ × ℝ}
    (hc : Continuous fun p : MaximalCompactGL ℂ 2 × ℝ => c p.1 p.2) (hc' : Continuous fun p : MaximalCompactGL ℂ 2 × ℝ => c' p.1 p.2)
    (hc'' : Continuous fun p : MaximalCompactGL ℂ 2 × ℝ => c'' p.1 p.2)
    (d1 : ∀ k t, HasDerivAt (c k) (c' k t) t) (d2 : ∀ k t, HasDerivAt (c' k) (c'' k t) t) (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ k, Γ (c k t) ∂hm (MaximalCompactGL ℂ 2)) (∫ k, fderiv ℝ Γ (c k t₀) (c' k t₀) ∂hm (MaximalCompactGL ℂ 2)) t₀ ∧
    HasDerivAt (fun t => ∫ k, fderiv ℝ Γ (c k t) (c' k t) ∂hm (MaximalCompactGL ℂ 2))
      (∫ k, (fderiv ℝ (fderiv ℝ Γ) (c k t₀) (c' k t₀) (c' k t₀) + fderiv ℝ Γ (c k t₀) (c'' k t₀)) ∂hm (MaximalCompactGL ℂ 2)) t₀ := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ Γ) := hΓ.fderiv_right (by norm_num)
  have cΓ : Continuous Γ := hΓ.continuous
  have cD : Continuous (fderiv ℝ Γ) := h1.continuous
  have cDD : Continuous (fderiv ℝ (fderiv ℝ Γ)) := h1.continuous_fderiv (by norm_num)
  have dΓ : Differentiable ℝ Γ := hΓ.differentiable (by norm_num)
  have dD : Differentiable ℝ (fderiv ℝ Γ) := h1.differentiable (by norm_num)
  refine ⟨hasDerivAt_integral_maximalCompact (F := fun t k => Γ (c k t)) (cΓ.comp hc) ((cD.comp hc).clm_apply hc') (fun k t =>
    (dΓ (c k t)).hasFDerivAt.comp_hasDerivAt t (d1 k t)) t₀, ?_⟩
  refine hasDerivAt_integral_maximalCompact (F := fun t k => fderiv ℝ Γ (c k t) (c' k t))
    (F' := fun t k => fderiv ℝ (fderiv ℝ Γ) (c k t) (c' k t) (c' k t) + fderiv ℝ Γ (c k t) (c'' k t)) ((cD.comp hc).clm_apply hc')
    ((((cDD.comp hc).clm_apply hc').clm_apply hc').add ((cD.comp hc).clm_apply hc'')) (fun k t => ?_) t₀
  exact ((dD (c k t)).hasFDerivAt.comp_hasDerivAt t (d1 k t)).clm_apply (d2 k t)
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open MeasureTheory Set Filter Topology Matrix
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
def hH (t : ℝ) : GL (Fin 2) ℂ := dd (Real.exp t : ℂ) (Real.exp (-t) : ℂ) (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne')
  (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
section
variable (k : GL (Fin 2) ℂ)
def LowerLeftEntryTerm (t : ℝ) : ℝ := ‖k.val 1 0‖ ^ 2 * Real.exp (2 * t)
def LowerRightEntryTerm (t : ℝ) : ℝ := ‖k.val 1 1‖ ^ 2 * Real.exp (-(2 * t))
def ScaledBottomRowNormSq (t : ℝ) : ℝ := LowerLeftEntryTerm k t + LowerRightEntryTerm k t
def Rk' (t : ℝ) : ℝ := 2 * LowerLeftEntryTerm k t - 2 * LowerRightEntryTerm k t
def RowHermitianProductExp (t : ℝ) : ℂ := k.val 0 0 * conj (k.val 1 0) * (Real.exp (2 * t) : ℂ) + k.val 0 1 * conj (k.val 1 1) * (Real.exp (-(2 * t)) : ℂ)
def Nk' (t : ℝ) : ℂ := 2 * (k.val 0 0 * conj (k.val 1 0)) * (Real.exp (2 * t) : ℂ) - 2 * (k.val 0 1 * conj (k.val 1 1)) * (Real.exp (-(2 * t)) : ℂ)
theorem mul_hyperbolicTorus_val (t : ℝ) : (k * hH t).val 0 0 = k.val 0 0 * (Real.exp t : ℂ) ∧ (k * hH t).val 0 1 = k.val 0 1 * (Real.exp (-t) : ℂ) ∧
    (k * hH t).val 1 0 = k.val 1 0 * (Real.exp t : ℂ) ∧ (k * hH t).val 1 1 = k.val 1 1 * (Real.exp (-t) : ℂ) := by
  simp only [hH, dd, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
theorem e2t (t : ℝ) : Real.exp t ^ 2 = Real.exp (2 * t) := by rw [← Real.exp_nat_mul]; norm_num
theorem RR_mul_hH (t : ℝ) : RR (k * hH t) = ScaledBottomRowNormSq k t := by
  obtain ⟨-, -, h3, h4⟩ := mul_hyperbolicTorus_val k t
  rw [RR, h3, h4, ScaledBottomRowNormSq, LowerLeftEntryTerm, LowerRightEntryTerm, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), mul_pow, mul_pow, e2t, e2t]
  ring_nf
theorem unipotentCoordinate_mul_hyperbolicTorus (t : ℝ) : NN (k * hH t) = RowHermitianProductExp k t := by
  obtain ⟨h1, h2, h3, h4⟩ := mul_hyperbolicTorus_val k t
  rw [NN, h1, h2, h3, h4, RowHermitianProductExp, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  have a : (Real.exp t : ℂ) * (Real.exp t : ℂ) = (Real.exp (2 * t) : ℂ) := by rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
  have b : (Real.exp (-t) : ℂ) * (Real.exp (-t) : ℂ) = (Real.exp (-(2 * t)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
  linear_combination (k.val 0 0 * conj (k.val 1 0)) * a + (k.val 0 1 * conj (k.val 1 1)) * b
theorem Rk_pos (t : ℝ) : 0 < ScaledBottomRowNormSq k t := by rw [← RR_mul_hH]; exact iwasawaRadius_pos_complex _
theorem hP (t : ℝ) : HasDerivAt (LowerLeftEntryTerm k) (2 * LowerLeftEntryTerm k t) t := by
  have := ((Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).const_mul (‖k.val 1 0‖ ^ 2)
  exact this.congr_deriv (by simp only [LowerLeftEntryTerm]; ring)
theorem hQ (t : ℝ) : HasDerivAt (LowerRightEntryTerm k) (-2 * LowerRightEntryTerm k t) t := by
  have := ((Real.hasDerivAt_exp (-(2 * t))).comp t (((hasDerivAt_id t).const_mul 2).neg)).const_mul (‖k.val 1 1‖ ^ 2)
  exact this.congr_deriv (by simp only [LowerRightEntryTerm]; ring)
theorem hR (t : ℝ) : HasDerivAt (ScaledBottomRowNormSq k) (Rk' k t) t :=
  ((hP k t).add (hQ k t)).congr_deriv (by unfold Rk'; ring)
theorem hR' (t : ℝ) : HasDerivAt (Rk' k) (4 * ScaledBottomRowNormSq k t) t := by
  have := ((hP k t).const_mul 2).sub ((hQ k t).const_mul 2)
  exact this.congr_deriv (by unfold ScaledBottomRowNormSq; ring)
theorem hE (c : ℂ) (a : ℝ) (t : ℝ) : HasDerivAt (fun t : ℝ => c * (Real.exp (a * t) : ℂ)) (a * (c * (Real.exp (a * t) : ℂ))) t := by
  have := (((Real.hasDerivAt_exp (a * t)).comp t ((hasDerivAt_id t).const_mul a)).ofReal_comp).const_mul c
  exact this.congr_deriv (by push_cast; ring)
theorem Nk_eq_add_exp : RowHermitianProductExp k = fun t : ℝ => k.val 0 0 * conj (k.val 1 0) * (Real.exp (2 * t) : ℂ) +
    k.val 0 1 * conj (k.val 1 1) * (Real.exp ((-2) * t) : ℂ) := funext fun t => by simp only [RowHermitianProductExp]; ring_nf
theorem Nk'_eq : Nk' k = fun t : ℝ => 2 * (k.val 0 0 * conj (k.val 1 0) * (Real.exp (2 * t) : ℂ)) -
    2 * (k.val 0 1 * conj (k.val 1 1) * (Real.exp ((-2) * t) : ℂ)) := funext fun t => by simp only [Nk']; ring_nf
theorem hN (t : ℝ) : HasDerivAt (RowHermitianProductExp k) (Nk' k t) t := by
  rw [Nk_eq_add_exp]
  exact ((hE (k.val 0 0 * conj (k.val 1 0)) 2 t).add (hE (k.val 0 1 * conj (k.val 1 1)) (-2) t)).congr_deriv
    (by rw [Nk'_eq]; push_cast; ring)
theorem hN' (t : ℝ) : HasDerivAt (Nk' k) (4 * RowHermitianProductExp k t) t := by
  rw [Nk'_eq]
  exact (((hE (k.val 0 0 * conj (k.val 1 0)) 2 t).const_mul 2).sub ((hE (k.val 0 1 * conj (k.val 1 1)) (-2) t).const_mul 2)).congr_deriv
    (by rw [Nk_eq_add_exp]; push_cast; ring)
end
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open MeasureTheory Set Filter Topology Matrix
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
section
variable (k : GL (Fin 2) ℂ)
def cc (t : ℝ) : ℝ × ℝ := (Real.log (ScaledBottomRowNormSq k t), (RowHermitianProductExp k t / (ScaledBottomRowNormSq k t : ℂ)).re)
def cc' (t : ℝ) : ℝ × ℝ := (Rk' k t / ScaledBottomRowNormSq k t, (Nk' k t / (ScaledBottomRowNormSq k t : ℂ) - RowHermitianProductExp k t * (Rk' k t : ℂ) / (ScaledBottomRowNormSq k t : ℂ) ^ 2).re)
def cc'' (t : ℝ) : ℝ × ℝ := (4 - (Rk' k t / ScaledBottomRowNormSq k t) ^ 2,
  (-2 * Nk' k t * (Rk' k t : ℂ) / (ScaledBottomRowNormSq k t : ℂ) ^ 2 + 2 * RowHermitianProductExp k t * (Rk' k t : ℂ) ^ 2 / (ScaledBottomRowNormSq k t : ℂ) ^ 3).re)
theorem hRc (t : ℝ) : HasDerivAt (fun t => (ScaledBottomRowNormSq k t : ℂ)) (Rk' k t : ℂ) t := (hR k t).ofReal_comp
theorem hRc' (t : ℝ) : HasDerivAt (fun t => (Rk' k t : ℂ)) ((4 * ScaledBottomRowNormSq k t : ℝ) : ℂ) t := (hR' k t).ofReal_comp
theorem hre {F : ℝ → ℂ} {F' : ℂ} {t : ℝ} (h : HasDerivAt F F' t) : HasDerivAt (fun t => (F t).re) F'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
theorem hcc (t : ℝ) : HasDerivAt (cc k) (cc' k t) t := by
  have R0 := Rk_pos k t
  have Rc : (ScaledBottomRowNormSq k t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 R0.ne'
  refine (hR k t |>.log R0.ne').prodMk (hre (((hN k t).div (hRc k t) Rc).congr_deriv ?_))
  field_simp
theorem hcc' (t : ℝ) : HasDerivAt (cc' k) (cc'' k t) t := by
  have R0 := Rk_pos k t
  have Rc : (ScaledBottomRowNormSq k t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 R0.ne'
  refine (((hR' k t).div (hR k t) R0.ne').congr_deriv ?_).prodMk (hre ((((hN' k t).div (hRc k t) Rc).sub
    (((hN k t).mul (hRc' k t)).div ((hRc k t).pow 2) (pow_ne_zero 2 Rc))).congr_deriv ?_))
  · field_simp
  · simp only [Pi.pow_apply, Pi.mul_apply]; push_cast; field_simp; ring
end
theorem ent (i j : Fin 2) : Continuous fun p : MaximalCompactGL ℂ 2 × ℝ => p.1.1.val i j := by
  have ce : Continuous fun g : GL (Fin 2) ℂ => (g.val : Matrix (Fin 2) (Fin 2) ℂ) := Units.continuous_val
  have c2 : Continuous fun p : MaximalCompactGL ℂ 2 × ℝ => (p.1.1.val : Matrix (Fin 2) (Fin 2) ℂ) :=
    ce.comp (continuous_subtype_val.comp continuous_fst)
  exact (continuous_apply j).comp ((continuous_apply i).comp c2)
theorem cRk : Continuous fun p : MaximalCompactGL ℂ 2 × ℝ => ScaledBottomRowNormSq p.1.1 p.2 := by
  unfold ScaledBottomRowNormSq LowerLeftEntryTerm LowerRightEntryTerm
  have := ent 1 0; have := ent 1 1
  fun_prop
theorem cRk' : Continuous fun p : MaximalCompactGL ℂ 2 × ℝ => Rk' p.1.1 p.2 := by
  unfold Rk' LowerLeftEntryTerm LowerRightEntryTerm
  have := ent 1 0; have := ent 1 1
  fun_prop
theorem cNk : Continuous fun p : MaximalCompactGL ℂ 2 × ℝ => RowHermitianProductExp p.1.1 p.2 := by
  unfold RowHermitianProductExp
  have := ent 0 0; have := ent 0 1; have := ent 1 0; have := ent 1 1
  fun_prop
theorem cNk' : Continuous fun p : MaximalCompactGL ℂ 2 × ℝ => Nk' p.1.1 p.2 := by
  unfold Nk'
  have := ent 0 0; have := ent 0 1; have := ent 1 0; have := ent 1 1
  fun_prop
theorem Rne (p : MaximalCompactGL ℂ 2 × ℝ) : (ScaledBottomRowNormSq p.1.1 p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Rk_pos _ _).ne'
theorem ccc : Continuous fun p : MaximalCompactGL ℂ 2 × ℝ => cc p.1.1 p.2 := by
  have c1 := Complex.continuous_ofReal.comp cRk
  refine (cRk.log fun p => (Rk_pos _ _).ne').prodMk (Complex.continuous_re.comp (cNk.div c1 Rne))
theorem continuous_cocycle_first : Continuous fun p : MaximalCompactGL ℂ 2 × ℝ => cc' p.1.1 p.2 := by
  have c1 := Complex.continuous_ofReal.comp cRk
  have c2 := Complex.continuous_ofReal.comp cRk'
  exact (cRk'.div cRk fun p => (Rk_pos _ _).ne').prodMk (Complex.continuous_re.comp ((cNk'.div c1 Rne).sub
    ((cNk.mul c2).div (c1.pow 2) fun p => pow_ne_zero 2 (Rne p))))
theorem continuous_cocycle_second : Continuous fun p : MaximalCompactGL ℂ 2 × ℝ => cc'' p.1.1 p.2 := by
  have c1 := Complex.continuous_ofReal.comp cRk
  have c2 := Complex.continuous_ofReal.comp cRk'
  exact (continuous_const.sub ((cRk'.div cRk fun p => (Rk_pos _ _).ne').pow 2)).prodMk (Complex.continuous_re.comp
    (((continuous_const.mul cNk').mul c2 |>.div (c1.pow 2) fun p => pow_ne_zero 2 (Rne p)).add
      (((continuous_const.mul cNk).mul (c2.pow 2)).div (c1.pow 3) fun p => pow_ne_zero 3 (Rne p))))
theorem cc_zero {k : GL (Fin 2) ℂ} (hk : k ∈ MaximalCompactGL ℂ 2) :
    cc k 0 = (0, 0) ∧ cc' k 0 = (2 * a1 k, 2 * (mm k).re) ∧ cc'' k 0 = (4 - 4 * a1 k ^ 2, -8 * a1 k * (mm k).re) := by
  obtain ⟨-, -, -, r1, o⟩ := unit_rel hk
  have R1 : ScaledBottomRowNormSq k 0 = 1 := by simp [ScaledBottomRowNormSq, LowerLeftEntryTerm, LowerRightEntryTerm, r1]
  have R1' : Rk' k 0 = 2 * a1 k := by simp [Rk', LowerLeftEntryTerm, LowerRightEntryTerm, a1]; ring
  have N0 : RowHermitianProductExp k 0 = 0 := by simp [RowHermitianProductExp, o]
  have N1 : Nk' k 0 = 2 * mm k := by simp [Nk', mm]; ring
  refine ⟨?_, ?_, ?_⟩ <;> simp only [cc, cc', cc'', R1, R1', N0, N1] <;> ext <;> simp <;> ring
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open MeasureTheory Set Filter Topology Matrix
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
def Γf (σ : ℂ) (ρ s₀ : ℝ) (G : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (σ * p.1 - 4 * Real.pi * ρ * Complex.I * p.2) * G (s₀ - p.1)
theorem contDiff_auxFunction {σ : ℂ} {ρ s₀ : ℝ} {G : ℝ → ℂ} (hG : ContDiff ℝ 2 G) : ContDiff ℝ 2 (Γf σ ρ s₀ G) := by
  unfold Γf
  refine ContDiff.mul ?_ (hG.comp (contDiff_const.sub contDiff_fst))
  refine Complex.contDiff_exp.comp ?_
  refine (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).sub
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))
theorem d2_line {Γ : ℝ × ℝ → ℂ} (hΓ : ContDiff ℝ 2 Γ) (v : ℝ × ℝ) {φ : ℝ → ℂ} {X : ℂ}
    (h1 : ∀ u : ℝ, fderiv ℝ Γ (u • v) v = φ u) (h2 : HasDerivAt φ X 0) : fderiv ℝ (fderiv ℝ Γ) 0 v v = X := by
  have h1c : ContDiff ℝ 1 (fderiv ℝ Γ) := hΓ.fderiv_right (by norm_num)
  have dD : Differentiable ℝ (fderiv ℝ Γ) := h1c.differentiable (by norm_num)
  have a := (dD ((0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have b : HasDerivAt (fun _ : ℝ => v) (0 : ℝ × ℝ) 0 := hasDerivAt_const _ _
  have c := a.clm_apply b
  have e : (fun y : ℝ => (fderiv ℝ Γ ∘ fun y => id y • v) y v) = φ := funext fun u => h1 u
  have e' : (fun y : ℝ => (fderiv ℝ Γ ∘ fun y => id y • v) y ((fun _ : ℝ => v) y)) = φ := e
  rw [e'] at c
  have := c.unique h2
  rw [map_zero, add_zero, zero_smul, one_smul] at this
  exact this
section
variable {σ : ℂ} {ρ s₀ : ℝ} {G : ℝ → ℂ} (hG : ContDiff ℝ 2 G) (v : ℝ × ℝ)
include hG
def LineExponent₂ (σ : ℂ) (ρ : ℝ) (v : ℝ × ℝ) : ℂ := σ * v.1 - 4 * Real.pi * ρ * Complex.I * v.2
theorem Γf_line (u : ℝ) : Γf σ ρ s₀ G (u • v) = Complex.exp (u * LineExponent₂ σ ρ v) * G (s₀ - u * v.1) := by
  simp only [Γf, LineExponent₂, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; push_cast; ring_nf
theorem dG (x : ℝ) : HasDerivAt G (deriv G x) x := ((hG.differentiable (by norm_num)) x).hasDerivAt
theorem dG' (x : ℝ) : HasDerivAt (deriv G) (deriv (deriv G) x) x := by
  have : ContDiff ℝ 1 (deriv G) := hG.iterate_deriv' 1 1
  exact ((this.differentiable (by norm_num)) x).hasDerivAt
def φ1 (σ : ℂ) (ρ s₀ : ℝ) (G : ℝ → ℂ) (v : ℝ × ℝ) (u : ℝ) : ℂ :=
  Complex.exp (u * LineExponent₂ σ ρ v) * (LineExponent₂ σ ρ v * G (s₀ - u * v.1) - v.1 * deriv G (s₀ - u * v.1))
theorem hφ (u : ℝ) : HasDerivAt (fun u : ℝ => Complex.exp (u * LineExponent₂ σ ρ v) * G (s₀ - u * v.1)) (φ1 σ ρ s₀ G v u) u := by
  have e1 : HasDerivAt (fun u : ℝ => Complex.exp (u * LineExponent₂ σ ρ v)) (Complex.exp (u * LineExponent₂ σ ρ v) * LineExponent₂ σ ρ v) u := by
    have := ((hasDerivAt_id (u : ℂ)).mul_const (LineExponent₂ σ ρ v)).cexp
    simpa using this.comp_ofReal
  have e2 : HasDerivAt (fun u : ℝ => G (s₀ - u * v.1)) (deriv G (s₀ - u * v.1) * (-v.1)) u := by
    have := (dG hG _).scomp u (((hasDerivAt_id u).mul_const v.1).const_sub s₀)
    exact this.congr_deriv (by simp [Complex.real_smul]; ring)
  have := e1.mul e2
  refine this.congr_deriv ?_
  simp only [φ1]; push_cast; ring
theorem hφ1 : HasDerivAt (φ1 σ ρ s₀ G v) (LineExponent₂ σ ρ v ^ 2 * G s₀ - 2 * LineExponent₂ σ ρ v * v.1 * deriv G s₀ +
    v.1 ^ 2 * deriv (deriv G) s₀) 0 := by
  have e1 : HasDerivAt (fun u : ℝ => Complex.exp (u * LineExponent₂ σ ρ v)) (Complex.exp ((0 : ℝ) * LineExponent₂ σ ρ v) * LineExponent₂ σ ρ v) 0 := by
    have := ((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const (LineExponent₂ σ ρ v)).cexp
    simpa using this.comp_ofReal
  have e2 : HasDerivAt (fun u : ℝ => G (s₀ - u * v.1)) (deriv G (s₀ - 0 * v.1) * (-v.1)) 0 := by
    have := (dG hG _).scomp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_sub s₀)
    exact this.congr_deriv (by simp [Complex.real_smul]; ring)
  have e3 : HasDerivAt (fun u : ℝ => deriv G (s₀ - u * v.1)) (deriv (deriv G) (s₀ - 0 * v.1) * (-v.1)) 0 := by
    have := (dG' hG _).scomp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_sub s₀)
    exact this.congr_deriv (by simp [Complex.real_smul]; ring)
  have := e1.mul (((e2.const_mul (LineExponent₂ σ ρ v))).sub (e3.const_mul (v.1 : ℂ)))
  unfold φ1
  refine this.congr_deriv ?_
  simp; ring
theorem Γf_d1u (u : ℝ) : fderiv ℝ (Γf σ ρ s₀ G) (u • v) v = φ1 σ ρ s₀ G v u := by
  have dΓ : Differentiable ℝ (Γf σ ρ s₀ G) := (contDiff_auxFunction hG).differentiable (by norm_num)
  have h1 := (dΓ (u • v)).hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).smul_const v)
  have e : (Γf σ ρ s₀ G ∘ fun y => id y • v) = fun u : ℝ => Complex.exp (u * LineExponent₂ σ ρ v) * G (s₀ - u * v.1) :=
    funext fun u => Γf_line hG v u
  rw [e] at h1
  have := h1.unique (hφ hG v u)
  rw [one_smul] at this
  exact this
theorem Γf_d1 : fderiv ℝ (Γf σ ρ s₀ G) 0 v = LineExponent₂ σ ρ v * G s₀ - v.1 * deriv G s₀ := by
  have := Γf_d1u (σ := σ) (ρ := ρ) (s₀ := s₀) hG v 0
  rw [zero_smul] at this
  rw [this]; simp [φ1]
theorem Γf_d2 : fderiv ℝ (fderiv ℝ (Γf σ ρ s₀ G)) 0 v v =
    LineExponent₂ σ ρ v ^ 2 * G s₀ - 2 * LineExponent₂ σ ρ v * v.1 * deriv G s₀ + v.1 ^ 2 * deriv (deriv G) s₀ :=
  d2_line (contDiff_auxFunction hG) v (fun u => Γf_d1u (σ := σ) (ρ := ρ) (s₀ := s₀) hG v u) (hφ1 hG v)
end
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open MeasureTheory Set Filter Topology Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath SymplecticTransfer
theorem smC {f : GL (Fin 2) ℝ → ℂ} (h : SmoothG f) : Continuous f := by
  obtain ⟨F, hF, e⟩ := h
  rw [show f = fun g => F (fun a b => g.val a b) from funext e]
  have ce : Continuous fun g : GL (Fin 2) ℝ => (g.val : Matrix (Fin 2) (Fin 2) ℝ) := Units.continuous_val
  refine hF.continuousOn.comp_continuous (f := fun g : GL (Fin 2) ℝ => fun a b => g.val a b) ce fun g => ?_
  show (Matrix.of fun a b => g.val a b).det ≠ 0
  exact g.det_ne_zero
theorem equivariant_of_mem_principalSeries_real {χ : Fin 2 → ℝ → ℂ} {f : GL (Fin 2) ℝ → ℂ} (h : f ∈ principalSeriesKFinite χ) : Eqv χ f := fun b g hb => h.2.2 b g hb
theorem maximalCompact_haar : (hm (MaximalCompactGL ℝ 2)).IsHaarMeasure := hm_isHaarMeasure _
theorem maximalCompact_prob : IsProbabilityMeasure (hm (MaximalCompactGL ℝ 2)) := isProbabilityMeasure_hm _
theorem prodF {χ : Fin 2 → ℝ → ℂ} {f f0 : GL (Fin 2) ℝ → ℂ} (hf : Eqv χ f) (h0 : Eqv χ f0) (h1 : ∀ k ∈ MaximalCompactGL ℝ 2, f0 k = 1)
    (x g : GL (Fin 2) ℝ) : ∫ k : MaximalCompactGL ℝ 2, f (x * k.1 * g) ∂hm _ = f0 x * ∫ k : MaximalCompactGL ℝ 2, f (k.1 * g) ∂hm _ := by
  have := maximalCompact_haar
  obtain ⟨b, hb, k0, hk0, rfl⟩ := A.iwasawa_exists_mem_BB_mul_mem_KK x
  have tb : b.val.BlockTriangular id := hb
  rw [h0 _ _ tb, h1 _ hk0, mul_one]
  have e : ∀ k : MaximalCompactGL ℝ 2, f (b * k0 * k.1 * g) = cB χ b * f ((⟨k0, hk0⟩ * k : MaximalCompactGL ℝ 2).1 * g) := fun k => by
    rw [show b * k0 * k.1 * g = b * ((⟨k0, hk0⟩ * k : MaximalCompactGL ℝ 2).1 * g) by simp [mul_assoc], hf _ _ tb]
  simp_rw [e]
  rw [integral_const_mul, integral_mul_left_eq_self (fun k : MaximalCompactGL ℝ 2 => f (k.1 * g)) (⟨k0, hk0⟩ : MaximalCompactGL ℝ 2)]
def OrthogonalAverage (f : GL (Fin 2) ℝ → ℂ) (g : GL (Fin 2) ℝ) : ℂ := ∫ k : MaximalCompactGL ℝ 2, f (k.1 * g) ∂hm _
theorem integrable_orthogonal_of_continuous {F : MaximalCompactGL ℝ 2 → ℂ} (h : Continuous F) : Integrable F (hm (MaximalCompactGL ℝ 2)) := A.int_K h
theorem integrable_orthogonal_prod_of_continuous {F : MaximalCompactGL ℝ 2 × MaximalCompactGL ℝ 2 → ℂ} (h : Continuous F) : Integrable F ((hm (MaximalCompactGL ℝ 2)).prod (hm (MaximalCompactGL ℝ 2))) := by
  have := maximalCompact_prob
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
theorem integral_orthogonal_average_product_formula {χ : Fin 2 → ℝ → ℂ} {f f0 : GL (Fin 2) ℝ → ℂ} (fc : Continuous f) (hf : Eqv χ f) (h0 : Eqv χ f0)
    (h1 : ∀ k ∈ MaximalCompactGL ℝ 2, f0 k = 1) (h g : GL (Fin 2) ℝ) : ∫ k : MaximalCompactGL ℝ 2, OrthogonalAverage f (h * k.1 * g) ∂hm _ = OrthogonalAverage f0 h * OrthogonalAverage f g := by
  simp only [OrthogonalAverage]
  have c : Continuous fun p : MaximalCompactGL ℝ 2 × MaximalCompactGL ℝ 2 => f (p.2.1 * (h * p.1.1 * g)) :=
    fc.comp ((continuous_subtype_val.comp continuous_snd).mul ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul continuous_const))
  rw [integral_integral_swap (f := fun k k' : MaximalCompactGL ℝ 2 => f (k'.1 * (h * k.1 * g))) (integrable_orthogonal_prod_of_continuous c)]
  have e : ∀ k' : MaximalCompactGL ℝ 2, ∫ k : MaximalCompactGL ℝ 2, f (k'.1 * (h * k.1 * g)) ∂hm _ = f0 (k'.1 * h) * OrthogonalAverage f g := fun k' => by
    rw [OrthogonalAverage, ← prodF hf h0 h1]; simp only [mul_assoc]
  simp_rw [e, OrthogonalAverage]
  rw [integral_mul_const]
variable (σ : URep (GL (Fin 2) ℝ))
theorem continuous_maximalCompact_orbit_real (z : σ.E) : Continuous fun k : MaximalCompactGL ℝ 2 => σ.ρ k.1 z := (σ.cont z).comp continuous_subtype_val
theorem integrable_maximalCompact_orbit_real (z : σ.E) : Integrable (fun k : MaximalCompactGL ℝ 2 => σ.ρ k.1 z) (hm _) := by
  have := maximalCompact_prob
  exact (continuous_maximalCompact_orbit_real σ z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
def eKL : σ.E →L[ℂ] σ.E := LinearMap.mkContinuous
  { toFun := fun z => ∫ k : MaximalCompactGL ℝ 2, σ.ρ k.1 z ∂hm _
    map_add' := fun x y => by simp only [map_add]; exact integral_add (integrable_maximalCompact_orbit_real σ x) (integrable_maximalCompact_orbit_real σ y)
    map_smul' := fun c x => by simp only [map_smul, RingHom.id_apply]; exact integral_smul c _ } 1 fun z => by
  have := maximalCompact_prob
  simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
  refine (norm_integral_le_of_norm_le_const (C := ‖z‖) (.of_forall fun k : MaximalCompactGL ℝ 2 => ((σ.ρ k.1).norm_map z).le)).trans ?_
  simp
theorem orthogonalAverage_apply (z : σ.E) : eKL σ z = ∫ k : MaximalCompactGL ℝ 2, σ.ρ k.1 z ∂hm _ := rfl
theorem inner_orthogonalAverage (y z : σ.E) : ⟪y, eKL σ z⟫_ℂ = ∫ k : MaximalCompactGL ℝ 2, ⟪y, σ.ρ k.1 z⟫_ℂ ∂hm _ :=
  (integral_inner (integrable_maximalCompact_orbit_real σ z) y).symm
theorem orthogonalAverage_invariant (z : σ.E) {k : GL (Fin 2) ℝ} (hk : k ∈ MaximalCompactGL ℝ 2) : σ.ρ k (eKL σ z) = eKL σ z := by
  have := maximalCompact_haar
  have c := (σ.ρ k).toLinearIsometry.integral_comp_comm (fun k' : MaximalCompactGL ℝ 2 => σ.ρ k'.1 z) (μ := hm _)
  simp only [LinearIsometryEquiv.coe_toLinearIsometry] at c
  rw [orthogonalAverage_apply, ← c]
  have e : ∀ k' : MaximalCompactGL ℝ 2, σ.ρ k (σ.ρ k'.1 z) = σ.ρ (⟨k, hk⟩ * k' : MaximalCompactGL ℝ 2).1 z := fun k' => by
    rw [Subgroup.coe_mul, map_mul]; rfl
  simp_rw [e]
  exact integral_mul_left_eq_self (fun k' : MaximalCompactGL ℝ 2 => σ.ρ k'.1 z) (⟨k, hk⟩ : MaximalCompactGL ℝ 2)
theorem orthogonalAverage_of_invariant {y : σ.E} (h : ∀ k ∈ MaximalCompactGL ℝ 2, σ.ρ k y = y) : eKL σ y = y := by
  have := maximalCompact_prob
  rw [orthogonalAverage_apply]
  simp_rw [fun k : MaximalCompactGL ℝ 2 => h k.1 k.2]
  simp
theorem rmul (g h : GL (Fin 2) ℝ) (x : σ.E) : σ.ρ (g * h) x = σ.ρ g (σ.ρ h x) := by rw [map_mul]; rfl
theorem inner_rho (h : GL (Fin 2) ℝ) (x y : σ.E) : ⟪σ.ρ h x, y⟫_ℂ = ⟪x, σ.ρ h⁻¹ y⟫_ℂ := by
  conv_lhs => rw [show y = σ.ρ h (σ.ρ h⁻¹ y) by rw [← rmul, mul_inv_cancel, map_one]; rfl]
  exact (σ.ρ h).inner_map_map x _
theorem irr_zero {w : σ.E} (hw : w ≠ 0) {z : σ.E} (h : ∀ g, ⟪σ.ρ g w, z⟫_ℂ = 0) : z = 0 := by
  set W : Submodule ℂ σ.E := { carrier := {z | ∀ g, ⟪σ.ρ g w, z⟫_ℂ = 0}
                               add_mem' := fun {a b} ha hb g => by rw [inner_add_right, ha g, hb g, add_zero]
                               zero_mem' := fun g => inner_zero_right _
                               smul_mem' := fun c {a} ha g => by rw [inner_smul_right, ha g, mul_zero] }
  have cl : IsClosed (W : Set σ.E) := by
    have : (W : Set σ.E) = ⋂ g, {z | ⟪σ.ρ g w, z⟫_ℂ = 0} := by ext; simp [W]
    rw [this]; exact isClosed_iInter fun g => isClosed_eq (continuous_const.inner continuous_id) continuous_const
  rcases σ.irr W cl (fun g x hx h' => by
    show ⟪σ.ρ h' w, σ.ρ g x⟫_ℂ = 0
    rw [show σ.ρ h' w = σ.ρ g (σ.ρ (g⁻¹ * h') w) by rw [← rmul, mul_inv_cancel_left], LinearIsometryEquiv.inner_map_map]
    exact hx _) with e | e
  · have : z ∈ W := h
    rw [e] at this; exact this
  · have : w ∈ W := by rw [e]; trivial
    have := this 1
    rw [map_one] at this
    exact absurd (inner_self_eq_zero.1 this) hw
end RankinSelbergTheory.SignTwist₂
end
end
section
open MeasureTheory Set Filter Topology Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath SymplecticTransfer
def vs (u₁ u₂ : ℂ) : GL (Fin 2) ℝ → ℂ := (sph_ex u₁ u₂).choose
theorem sphericalVector_continuous_equivariant_eq_one (u₁ u₂ : ℂ) : Continuous (vs u₁ u₂) ∧ Eqv (ch2 u₁ u₂) (vs u₁ u₂) ∧ ∀ k ∈ MaximalCompactGL ℝ 2, vs u₁ u₂ k = 1 :=
  (sph_ex u₁ u₂).choose_spec
def ωs (u₁ u₂ : ℂ) (h : GL (Fin 2) ℝ) : ℂ := OrthogonalAverage (vs u₁ u₂) h
structure SphR (σ : URep (GL (Fin 2) ℝ)) (ω : GL (Fin 2) ℝ → ℂ) : Prop where
  ex : ∃ x : σ.E, x ≠ 0 ∧ ∀ k ∈ MaximalCompactGL ℝ 2, σ.ρ k x = x
  sph : ∀ y : σ.E, (∀ k ∈ MaximalCompactGL ℝ 2, σ.ρ k y = y) → ∀ h, eKL σ (σ.ρ h y) = ω h • y
theorem zero_of_K {χ : Fin 2 → ℝ → ℂ} {f : GL (Fin 2) ℝ → ℂ} (hf : Eqv χ f) (h : ∀ k ∈ MaximalCompactGL ℝ 2, f k = 0) : f = 0 := by
  funext g
  obtain ⟨b, hb, k, hk, rfl⟩ := A.iwasawa_exists_mem_BB_mul_mem_KK g
  rw [show b * k = b * k * 1 by rw [mul_one], mul_one, hf _ _ hb, h k hk, mul_zero]; rfl
theorem L1 (σ : URep (GL (Fin 2) ℝ)) {χ : Fin 2 → ℝ → ℂ} {f f₀ v : GL (Fin 2) ℝ → ℂ} (fc : Continuous f) (f₀c : Continuous f₀)
    (hf : Eqv χ f) (hv : Eqv χ v) (v1 : ∀ k ∈ MaximalCompactGL ℝ 2, v k = 1) {w : σ.E} (C : ∀ g, ⟪w, σ.ρ g w⟫_ℂ = pr f₀ f g) (g h) :
    ⟪σ.ρ h w, eKL σ (σ.ρ g w)⟫_ℂ = pr f₀ v h⁻¹ * OrthogonalAverage f g := by
  rw [inner_orthogonalAverage]
  have e1 : ∀ k : MaximalCompactGL ℝ 2, ⟪σ.ρ h w, σ.ρ k.1 (σ.ρ g w)⟫_ℂ = ∫ k' : MaximalCompactGL ℝ 2, conj (f₀ k'.1) * f (k'.1 * (h⁻¹ * k.1 * g)) ∂hm _ :=
    fun k => by rw [inner_rho, ← rmul, ← rmul, C, pr]
  simp_rw [e1]
  have c : Continuous fun p : MaximalCompactGL ℝ 2 × MaximalCompactGL ℝ 2 => conj (f₀ p.2.1) * f (p.2.1 * (h⁻¹ * p.1.1 * g)) :=
    ((Complex.continuous_conj.comp (f₀c.comp (continuous_subtype_val.comp continuous_snd)))).mul
      (fc.comp ((continuous_subtype_val.comp continuous_snd).mul ((continuous_const.mul
        (continuous_subtype_val.comp continuous_fst)).mul continuous_const)))
  rw [integral_integral_swap (f := fun k k' : MaximalCompactGL ℝ 2 => conj (f₀ k'.1) * f (k'.1 * (h⁻¹ * k.1 * g))) (integrable_orthogonal_prod_of_continuous c)]
  have e2 : ∀ k' : MaximalCompactGL ℝ 2, ∫ k : MaximalCompactGL ℝ 2, conj (f₀ k'.1) * f (k'.1 * (h⁻¹ * k.1 * g)) ∂hm _ =
      conj (f₀ k'.1) * v (k'.1 * h⁻¹) * OrthogonalAverage f g := fun k' => by
    rw [integral_const_mul, mul_assoc, OrthogonalAverage, ← prodF hf hv v1]; simp only [mul_assoc]
  simp_rw [e2]
  rw [integral_mul_const, pr]
theorem pr_inv {u₁ u₂ : ℂ} {f₀ v₀ : GL (Fin 2) ℝ → ℂ} (v₀c : Continuous v₀) (hv₀ : Eqv (ch2 (-u₁) (-u₂)) v₀)
    (e : ∀ k ∈ MaximalCompactGL ℝ 2, v₀ k = conj (f₀ k)) (h : GL (Fin 2) ℝ) : pr f₀ (vs u₁ u₂) h⁻¹ = OrthogonalAverage v₀ h := by
  obtain ⟨vc, hv, v1⟩ := sphericalVector_continuous_equivariant_eq_one u₁ u₂
  set H : GL (Fin 2) ℝ → ℂ := fun x => v₀ (x * h) * vs u₁ u₂ x
  have Hc : Continuous H := (v₀c.comp (continuous_id.mul continuous_const)).mul vc
  have HD : EqD H := fun b x tr => by
    simp only [H]
    rw [mul_assoc, hv₀ _ _ tr, hv _ _ tr, ← borelCharacter_mul_neg_eq_modulus_real u₁ u₂ tr]; ring
  have := LocalHarmonicAnalysis.Lr.inv 2 H Hc HD h⁻¹
  simp only [H, inv_mul_cancel_right] at this
  rw [pr, OrthogonalAverage]
  convert this using 1
  · refine integral_congr_ae (.of_forall fun k => ?_); simp only; rw [e _ k.2]
  · refine integral_congr_ae (.of_forall fun k => ?_); simp only; rw [v1 _ k.2, mul_one]
theorem sphCore {u₁ u₂ : ℂ} (hu : |(u₁ - u₂).re| < 1) (σ : URep (GL (Fin 2) ℝ)) {w : σ.E} (w0 : w ≠ 0)
    {f f₀ : GL (Fin 2) ℝ → ℂ} (fc : Continuous f) (f₀c : Continuous f₀) (hf : Eqv (ch2 u₁ u₂) f) (hf₀ : Eqv (ch2 u₁ u₂) f₀)
    (fne : f ≠ 0) (C : ∀ g, ⟪w, σ.ρ g w⟫_ℂ = pr f₀ f g) : SphR σ (ωs u₁ u₂) := by
  obtain ⟨vc, hv, v1⟩ := sphericalVector_continuous_equivariant_eq_one u₁ u₂
  have hL1 := L1 σ fc f₀c hf hv v1 C
  have cK : ∀ (u v : ℂ) (t : GL (Fin 2) ℝ), t ∈ MaximalCompactGL ℝ 2 → t.val.BlockTriangular id → cB (ch2 u v) t = 1 := fun u v t ht tr => by
    rw [borelCharacter_unramified_real _ _ tr, B.norm_diag_eq_one_of_triangular_compact tr ht 0, B.norm_diag_eq_one_of_triangular_compact tr ht 1]; simp
  have pK : ∀ (u v : ℂ) (t : GL (Fin 2) ℝ), t ∈ MaximalCompactGL ℝ 2 → t.val.BlockTriangular id → ∏ i, ch2 u v i (t.val i i) = 1 := fun u v t ht tr => by
    rw [Fin.prod_univ_two]; simp only [ch2, ch0, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [B.norm_diag_eq_one_of_triangular_compact tr ht 0, B.norm_diag_eq_one_of_triangular_compact tr ht 1]; simp
  obtain ⟨v₀, hv₀, ev₀, v₀c, -⟩ := (ext (𝕜 := ℝ) 2).2.2 (ch2 (-u₁) (-u₂)) (fun x => conj (f₀ x)) (fun i => LocalHarmonicAnalysis.Lr.C.qcR 0 _)
    (fun t ht tr k hk => by
      show conj (f₀ (t * k)) = (∏ i, ch2 (-u₁) (-u₂) i (t.val i i)) * conj (f₀ k)
      rw [hf₀ _ _ tr, cK _ _ t ht tr, pK _ _ t ht tr, one_mul, one_mul])
  have v₀c' := v₀c (Complex.continuous_conj.comp f₀c)
  have v₀ne : v₀ ≠ 0 := fun e => by
    have : f₀ = 0 := zero_of_K hf₀ fun k hk => by
      have := ev₀ k hk; rw [e] at this; simpa using this.symm
    have c1 := C 1
    rw [this] at c1; simp [pr] at c1; exact w0 c1
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, OrthogonalAverage f g₀ ≠ 0 := by
    by_contra! hc; exact fne (eq_zero_of_spherical_averages_eq_zero_real hu fc hf hc)
  obtain ⟨h₀, hh₀⟩ : ∃ h₀, OrthogonalAverage v₀ h₀ ≠ 0 := by
    by_contra! hc
    exact v₀ne (eq_zero_of_spherical_averages_eq_zero_real (a := -u₁) (b := -u₂) (by rw [show -u₁ - -u₂ = -(u₁ - u₂) by ring, Complex.neg_re, abs_neg]; exact hu) v₀c' hv₀ hc)
  have hB : ∀ h, pr f₀ (vs u₁ u₂) h⁻¹ = OrthogonalAverage v₀ h := pr_inv v₀c' hv₀ ev₀
  obtain ⟨x₀, hx₀⟩ : ∃ x, x = eKL σ (σ.ρ g₀ w) := ⟨_, rfl⟩
  have x0 : x₀ ≠ 0 := fun e => by
    have := hL1 g₀ h₀; rw [hB, ← hx₀, e, inner_zero_right] at this
    exact mul_ne_zero hh₀ hg₀ this.symm
  have line : ∀ g, eKL σ (σ.ρ g w) = (OrthogonalAverage f g / OrthogonalAverage f g₀) • x₀ := fun g => by
    refine sub_eq_zero.1 (irr_zero σ w0 fun h => ?_)
    rw [inner_sub_right, inner_smul_right, hx₀, hL1, hL1]; field_simp; ring
  have all : ∀ z, ∃ c : ℂ, eKL σ z = c • x₀ := by
    set S := Submodule.span ℂ (range fun g => σ.ρ g w)
    set Z := (ℂ ∙ x₀).comap (eKL σ).toLinearMap
    have SZ : S ≤ Z := Submodule.span_le.2 (by
      rintro _ ⟨g, rfl⟩; exact Submodule.mem_span_singleton.2 ⟨_, (line g).symm⟩)
    have Zc : IsClosed (Z : Set σ.E) := (Submodule.closed_of_finiteDimensional (ℂ ∙ x₀)).preimage (eKL σ).continuous
    have top : S.topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro z hz
      exact irr_zero σ w0 fun g => hz _ (Submodule.subset_span ⟨g, rfl⟩)
    intro z
    have : z ∈ Z := Submodule.topologicalClosure_minimal S SZ Zc (top ▸ Submodule.mem_top)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨c, hc.symm⟩
  have ic : ∀ (h : GL (Fin 2) ℝ), Continuous fun k : MaximalCompactGL ℝ 2 => σ.ρ (h * k.1 * g₀) w := fun h =>
    (σ.cont w).comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have ii : ∀ h, Integrable (fun k : MaximalCompactGL ℝ 2 => σ.ρ (h * k.1 * g₀) w) (hm _) := fun h => by
    have := maximalCompact_prob; exact (ic h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have sx : ∀ h, eKL σ (σ.ρ h x₀) = ωs u₁ u₂ h • x₀ := fun h => by
    have e1 : σ.ρ h x₀ = ∫ k : MaximalCompactGL ℝ 2, σ.ρ (h * k.1 * g₀) w ∂hm _ := by
      have c := (σ.ρ h).toLinearIsometry.integral_comp_comm (fun k : MaximalCompactGL ℝ 2 => σ.ρ k.1 (σ.ρ g₀ w)) (μ := hm _)
      simp only [LinearIsometryEquiv.coe_toLinearIsometry] at c
      rw [hx₀, orthogonalAverage_apply, ← c]; simp only [rmul]
    rw [e1, ← (eKL σ).integral_comp_comm (ii h)]
    refine sub_eq_zero.1 (irr_zero σ w0 fun z => ?_)
    have ii2 : Integrable (fun k : MaximalCompactGL ℝ 2 => eKL σ (σ.ρ (h * k.1 * g₀) w)) (hm _) := (eKL σ).integrable_comp (ii h)
    rw [inner_sub_right, inner_smul_right, ← integral_inner ii2]
    simp_rw [hL1]
    rw [integral_const_mul, integral_orthogonal_average_product_formula fc hf hv v1, ωs, hx₀, hL1]; ring
  refine ⟨⟨x₀, x0, fun k hk => by rw [hx₀]; exact orthogonalAverage_invariant σ _ hk⟩, fun y hy h => ?_⟩
  obtain ⟨c, hc⟩ := all y
  rw [orthogonalAverage_of_invariant σ hy] at hc
  rw [hc, map_smul, map_smul, sx, smul_comm]
end RankinSelbergTheory.SignTwist₂
end
end
section
open MeasureTheory Set Filter Topology Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath SymplecticTransfer LocalHarmonicAnalysis
section
variable {H : Type} [Group H] [TopologicalSpace H] (E : URep H) (j : GL (Fin 2) ℝ →* H) (hj : Continuous j)
include hj
theorem continuous_maximalCompact_orbit_comp_real (z : E.E) : Continuous fun k : MaximalCompactGL ℝ 2 => E.ρ (j k.1) z := (E.cont z).comp (hj.comp continuous_subtype_val)
theorem integrable_maximalCompact_orbit_comp_real (z : E.E) : Integrable (fun k : MaximalCompactGL ℝ 2 => E.ρ (j k.1) z) (hm _) := by
  have := maximalCompact_prob
  exact (continuous_maximalCompact_orbit_comp_real E j hj z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
def eKj : E.E →L[ℂ] E.E := LinearMap.mkContinuous
  { toFun := fun z => ∫ k : MaximalCompactGL ℝ 2, E.ρ (j k.1) z ∂hm _
    map_add' := fun x y => by simp only [map_add]; exact integral_add (integrable_maximalCompact_orbit_comp_real E j hj x) (integrable_maximalCompact_orbit_comp_real E j hj y)
    map_smul' := fun c x => by simp only [map_smul, RingHom.id_apply]; exact integral_smul c _ } 1 fun z => by
  have := maximalCompact_prob
  simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
  refine (norm_integral_le_of_norm_le_const (C := ‖z‖) (.of_forall fun k : MaximalCompactGL ℝ 2 => ((E.ρ (j k.1)).norm_map z).le)).trans ?_
  simp
theorem eKj_ap (z : E.E) : eKj E j hj z = ∫ k : MaximalCompactGL ℝ 2, E.ρ (j k.1) z ∂hm _ := rfl
theorem eKj_of_fix {y : E.E} (h : ∀ k ∈ MaximalCompactGL ℝ 2, E.ρ (j k) y = y) : eKj E j hj y = y := by
  have := maximalCompact_prob
  rw [eKj_ap]
  simp_rw [fun k : MaximalCompactGL ℝ 2 => h k.1 k.2]
  simp
omit hj in
theorem rep_mul_apply_real (g h : H) (x : E.E) : E.ρ (g * h) x = E.ρ g (E.ρ h x) := by rw [map_mul]; rfl
theorem eKj_comm {c : H} (hc : ∀ a, c * j a = j a * c) (z : E.E) : eKj E j hj (E.ρ c z) = E.ρ c (eKj E j hj z) := by
  have cc := (E.ρ c).toLinearIsometry.integral_comp_comm (fun k : MaximalCompactGL ℝ 2 => E.ρ (j k.1) z) (μ := hm _)
  simp only [LinearIsometryEquiv.coe_toLinearIsometry] at cc
  rw [eKj_ap, eKj_ap, ← cc]
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp only; rw [← rep_mul_apply_real, ← rep_mul_apply_real, hc]
theorem eKj_fix (z : E.E) {k : GL (Fin 2) ℝ} (hk : k ∈ MaximalCompactGL ℝ 2) : E.ρ (j k) (eKj E j hj z) = eKj E j hj z := by
  have := maximalCompact_haar
  have cc := (E.ρ (j k)).toLinearIsometry.integral_comp_comm (fun k' : MaximalCompactGL ℝ 2 => E.ρ (j k'.1) z) (μ := hm _)
  simp only [LinearIsometryEquiv.coe_toLinearIsometry] at cc
  rw [eKj_ap, ← cc]
  have e : ∀ k' : MaximalCompactGL ℝ 2, E.ρ (j k) (E.ρ (j k'.1) z) = E.ρ (j (⟨k, hk⟩ * k' : MaximalCompactGL ℝ 2).1) z := fun k' => by
    rw [← rep_mul_apply_real, ← map_mul]; rfl
  simp_rw [e]
  exact integral_mul_left_eq_self (fun k' : MaximalCompactGL ℝ 2 => E.ρ (j k'.1) z) (⟨k, hk⟩ : MaximalCompactGL ℝ 2)
theorem mvE (dec : ∀ g : H, ∃ c g₀, g = c * j g₀ ∧ ∀ a, c * j a = j a * c) {A : URep (GL (Fin 2) ℝ)} {ω : GL (Fin 2) ℝ → ℂ}
    (S : SphR A ω) (hA : BoundedIntertwiners A (ur E) j ≠ ⊥) :
    (∀ y : E.E, (∀ k ∈ MaximalCompactGL ℝ 2, E.ρ (j k) y = y) → ∀ h, eKj E j hj (E.ρ (j h) y) = ω h • y) ∧
      ∃ y : E.E, y ≠ 0 ∧ ∀ k ∈ MaximalCompactGL ℝ 2, E.ρ (j k) y = y := by
  obtain ⟨κ, hκ, κ0⟩ := (Submodule.ne_bot_iff _).1 hA
  have κe : ∀ g u, κ (A.ρ g u) = E.ρ (j g) (κ u) := hκ
  have κK : ∀ x, κ (eKL A x) = eKj E j hj (κ x) := fun x => by
    rw [orthogonalAverage_apply, eKj_ap, ← κ.integral_comp_comm (integrable_maximalCompact_orbit_real A x)]
    exact integral_congr_ae (.of_forall fun k => κe _ _)
  have inj : ∀ x, κ x = 0 → x = 0 := by
    set W : Submodule ℂ A.E := LinearMap.ker κ.toLinearMap
    rcases A.irr W (isClosed_eq κ.continuous continuous_const) (fun g x hx => by
      show κ (A.ρ g x) = 0; rw [κe]; have : κ x = 0 := hx; rw [this, map_zero]) with e | e
    · intro x hx; have : x ∈ W := hx; rw [e] at this; exact this
    · exact absurd (ContinuousLinearMap.ext fun x => (show κ x = 0 from (e ▸ Submodule.mem_top : x ∈ W))) κ0
  refine ⟨fun y hy h => ?_, ?_⟩
  · set Q : E.E →L[ℂ] E.E := eKj E j hj ∘L (E.ρ (j h)).toContinuousLinearEquiv.toContinuousLinearMap ∘L eKj E j hj -
      ω h • eKj E j hj
    have Qc : ∀ c : H, (∀ a, c * j a = j a * c) → ∀ z, Q (E.ρ c z) = E.ρ c (Q z) := fun c hc z => by
      simp only [Q, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      rw [eKj_comm E j hj hc, ← rep_mul_apply_real, ← hc, rep_mul_apply_real, eKj_comm E j hj hc, map_sub, map_smul]
    have Qκ : ∀ x, Q (κ x) = 0 := fun x => by
      simp only [Q, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      rw [← κK, ← κe, ← κK, S.sph _ (fun k hk => orthogonalAverage_invariant A x hk) h, map_smul, sub_self]
    set W : Submodule ℂ E.E := { carrier := {z | ∀ g, Q (E.ρ g z) = 0}
                                 add_mem' := fun {a b} ha hb g => by rw [map_add, map_add, ha g, hb g, add_zero]
                                 zero_mem' := fun g => by rw [map_zero, map_zero]
                                 smul_mem' := fun c {a} ha g => by rw [map_smul, map_smul, ha g, smul_zero] }
    have cl : IsClosed (W : Set E.E) := by
      have : (W : Set E.E) = ⋂ g, {z | Q (E.ρ g z) = 0} := by ext; simp [W]
      rw [this]; exact isClosed_iInter fun g => isClosed_eq (Q.continuous.comp (E.ρ g).continuous) continuous_const
    have := A.nontriv
    obtain ⟨x, hx⟩ := exists_ne (0 : A.E)
    have mem : κ x ∈ W := fun g => by
      obtain ⟨c, g₀, rfl, hc⟩ := dec g
      rw [rep_mul_apply_real, ← κe, Qc c hc, Qκ, map_zero]
    rcases E.irr W cl (fun g z hz g' => by show Q (E.ρ g' (E.ρ g z)) = 0; rw [← rep_mul_apply_real]; exact hz _) with e | e
    · exact absurd (by have : κ x ∈ W := mem; rw [e] at this; exact this) (fun h' => hx (inj x h'))
    · have hQy : Q y = 0 := by have := (e ▸ Submodule.mem_top : y ∈ W) 1; rw [map_one] at this; exact this
      simp only [Q, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hQy
      rw [eKj_of_fix E j hj hy] at hQy
      exact sub_eq_zero.1 hQy
  · obtain ⟨x, x0, hx⟩ := S.ex
    exact ⟨κ x, fun e => x0 (inj x e), fun k hk => by rw [← κe, hx k hk]⟩
end
end RankinSelbergTheory.SignTwist₂
end
end
