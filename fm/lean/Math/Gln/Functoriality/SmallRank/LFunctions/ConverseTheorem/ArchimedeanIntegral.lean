import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.ArchimedeanMajorant
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.PrimalIntegral
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
section
open NumberField Matrix MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.UnfoldingMajorants.ArchimedeanIwasawaIntegral
open AutomorphicRepresentationsGL hiding WBC
open LocalHarmonicAnalysis.Lr (G MaximalCompactGL dI)
open SymplecticTransfer (UniT)
open RankinSelbergTheory (ArchimedeanGL₃ adI ArchUnipotent)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (K n) in
abbrev ArchimedeanTorusIndex := RealOrComplexPlace K × Fin n
def sl (y : ArchimedeanTorusIndex K n → ℝ) (w : RealOrComplexPlace K) : Fin n → ℝ := fun a => y (w, a)
theorem sl_add (y z : ArchimedeanTorusIndex K n → ℝ) (w) : sl (y + z) w = sl y w + sl z w := rfl
theorem sl_neg (y : ArchimedeanTorusIndex K n → ℝ) (w) : sl (-y) w = -sl y w := rfl
theorem sl_zero (w) : sl (0 : ArchimedeanTorusIndex K n → ℝ) w = 0 := rfl
def τ (y : ArchimedeanTorusIndex K n → ℝ) : ArchimedeanGL₃ K n := (fun w => tD (sl y (.inl w)), fun w => tD (sl y (.inr w)))
theorem τ_add (y z : ArchimedeanTorusIndex K n → ℝ) : τ (y + z) = τ y * τ z :=
  Prod.ext (funext fun w => tD_add_eq_mul _ _) (funext fun w => tD_add_eq_mul _ _)
theorem τ_zero : τ (0 : ArchimedeanTorusIndex K n → ℝ) = 1 :=
  Prod.ext (funext fun w => tD_zero_eq_one) (funext fun w => tD_zero_eq_one)
theorem τ_neg (y : ArchimedeanTorusIndex K n → ℝ) : τ (-y) = (τ y)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← τ_add]; simp [τ_zero])
theorem sl_cont (w : RealOrComplexPlace K) : Continuous fun y : ArchimedeanTorusIndex K n → ℝ => sl y w :=
  continuous_pi fun a => continuous_apply _
theorem τ_cont : Continuous (τ : (ArchimedeanTorusIndex K n → ℝ) → ArchimedeanGL₃ K n) :=
  (continuous_pi fun w => continuous_tD.comp (sl_cont _)).prodMk (continuous_pi fun w => continuous_tD.comp (sl_cont _))
theorem dd_inl_eq_dI (g : ArchimedeanGL₃ K n) (w) : dd g (.inl w) = dI (g.1 w) := rfl
theorem dd_inr_eq_dI (g : ArchimedeanGL₃ K n) (w) : dd g (.inr w) = dI (g.2 w) := rfl
theorem iwasawaDiagonal_pos (g : ArchimedeanGL₃ K n) (w a) : 0 < dd g w a := by
  rcases w with w | w
  · exact LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _
  · exact LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _
theorem continuous_iwasawaDiagonal (w a) : Continuous fun g : ArchimedeanGL₃ K n => dd g w a := by
  rcases w with w | w
  · exact (LocalHarmonicAnalysis.Lr.F.continuous_dI_apply LocalHarmonicAnalysis.Lr.ext a).comp ((continuous_apply w).comp continuous_fst)
  · exact (LocalHarmonicAnalysis.Lr.F.continuous_dI_apply LocalHarmonicAnalysis.Lr.ext a).comp ((continuous_apply w).comp continuous_snd)
theorem iwasawaRoot_eq_ratio (g : ArchimedeanGL₃ K n) (w a) : rt g w a = rr (dd g w) a := rfl
theorem iwasawaRoot_pos (g : ArchimedeanGL₃ K n) (w a) : 0 < rt g w a := rootRatio_pos (iwasawaDiagonal_pos g w) a
theorem snoc_cont (w) (i : Fin (n + 1)) : Continuous fun g : ArchimedeanGL₃ K n => (Fin.snoc (dd g w) 1 : Fin (n + 1) → ℝ) i :=
  Fin.lastCases (by simpa using continuous_const) (fun a => by simpa using continuous_iwasawaDiagonal w a) i
theorem continuous_iwasawaRoot (w a) : Continuous fun g : ArchimedeanGL₃ K n => rt g w a :=
  (snoc_cont w _).div (snoc_cont w _) fun g => (snoc_pos (iwasawaDiagonal_pos g w) _).ne'
theorem iwasawaDiagonal_unipotent_mul₂ {u : ArchimedeanGL₃ K n} (h : IsArchimedeanUnitriangular u) (g : ArchimedeanGL₃ K n) (w) : dd (u * g) w = dd g w := by
  rcases w with w | w
  · exact iwasawaDiagonal_unipotent_mul₃ (h.1 w) _
  · exact iwasawaDiagonal_unipotent_mul₃ (h.2 w) _
theorem rt_mul_of_inN {u : ArchimedeanGL₃ K n} (h : IsArchimedeanUnitriangular u) (g : ArchimedeanGL₃ K n) (w a) : rt (u * g) w a = rt g w a := by
  rw [iwasawaRoot_eq_ratio, iwasawaRoot_eq_ratio, iwasawaDiagonal_unipotent_mul₂ h]
theorem dd_tau_mul (y : ArchimedeanTorusIndex K n → ℝ) (g : ArchimedeanGL₃ K n) (w) : dd (τ y * g) w = fun a => ee (sl y w) a * dd g w a := by
  rcases w with w | w
  · exact funext fun a => dI_tD_mul _ _ _
  · exact funext fun a => dI_tD_mul _ _ _
def lp (g : ArchimedeanGL₃ K n) : ArchimedeanTorusIndex K n → ℝ := fun i => Real.log (rt g i.1 i.2)
theorem exp_lp (g : ArchimedeanGL₃ K n) (w a) : Real.exp (lp g (w, a)) = rt g w a := Real.exp_log (iwasawaRoot_pos g w a)
theorem lp_cont : Continuous (lp : ArchimedeanGL₃ K n → _) :=
  continuous_pi fun i => (continuous_iwasawaRoot i.1 i.2).log fun g => (iwasawaRoot_pos g _ _).ne'
theorem lp_N {u : ArchimedeanGL₃ K n} (h : IsArchimedeanUnitriangular u) (g : ArchimedeanGL₃ K n) : lp (u * g) = lp g := funext fun i => by simp only [lp, rt_mul_of_inN h]
theorem lp_τ (y : ArchimedeanTorusIndex K n → ℝ) (g : ArchimedeanGL₃ K n) : lp (τ y * g) = y + lp g := funext fun i => by
  simp only [lp, Pi.add_apply, iwasawaRoot_eq_ratio, dd_tau_mul, rootRatio_expTorusCoordinate_mul]
  rw [Real.log_mul (Real.exp_pos _).ne' (rootRatio_pos (iwasawaDiagonal_pos g _) _).ne', Real.log_exp]; rfl
variable (K n) in
def ArchimedeanMaximalCompact₄ : Set (ArchimedeanGL₃ K n) := {k | (∀ w, k.1 w ∈ MaximalCompactGL ℝ n) ∧ ∀ w, k.2 w ∈ MaximalCompactGL ℂ n}
theorem isCompact_archimedeanMaximalCompact₂ : IsCompact (ArchimedeanMaximalCompact₄ K n) := by
  have h : ∀ {𝕜 : Type} [RCLike 𝕜], IsCompact (MaximalCompactGL 𝕜 n : Set (G 𝕜 n)) := fun {𝕜} _ => AutomorphicRepresentationsGL.Loc.isCompact_unitaryMaximalCompact
  have := (isCompact_univ_pi fun _ : RP K => h (𝕜 := ℝ)).prod (isCompact_univ_pi fun _ : CP K => h (𝕜 := ℂ))
  convert this using 1
  ext k
  simp [ArchimedeanMaximalCompact₄, Set.mem_prod, Set.mem_pi]
theorem iwasawa_decomposition_archimedean (g : ArchimedeanGL₃ K n) : ∃ u : ArchimedeanGL₃ K n, IsArchimedeanUnitriangular u ∧ ∃ k ∈ ArchimedeanMaximalCompact₄ K n, g = u * τ (lp g) * k := by
  have e1 : ∀ w : RP K, sl (lp g) (.inl w) = lg (dI (g.1 w)) := fun w => rfl
  have e2 : ∀ w : CP K, sl (lp g) (.inr w) = lg (dI (g.2 w)) := fun w => rfl
  choose u1 h1 k1 m1 c1 using fun w : RP K => iwasawa_decomposition_rclike (g.1 w)
  choose u2 h2 k2 m2 c2 using fun w : CP K => iwasawa_decomposition_rclike (g.2 w)
  refine ⟨(u1, u2), ⟨h1, h2⟩, (k1, k2), ⟨m1, m2⟩, Prod.ext (funext fun w => ?_) (funext fun w => ?_)⟩
  · show g.1 w = u1 w * tD (sl (lp g) (.inl w)) * k1 w
    rw [e1]; exact c1 w
  · show g.2 w = u2 w * tD (sl (lp g) (.inr w)) * k2 w
    rw [e2]; exact c2 w
theorem archimedeanAbsDet_eq_prod (g : ArchimedeanGL₃ K n) : adI g = (∏ w, ‖(g.1 w).val.det‖) * ∏ w, ‖(g.2 w).val.det‖ ^ 2 := by
  rw [← RankinSelbergTheory.GodementJacquetArchimedean.stability_adI_eq_adI]; simp [RankinSelbergTheory.E5.adI]
theorem archimedeanAbsDet_eq_one_of_mem_compact {k : ArchimedeanGL₃ K n} (h : k ∈ ArchimedeanMaximalCompact₄ K n) : adI k = 1 := by
  have e {𝕜 : Type} [RCLike 𝕜] {x : G 𝕜 n} (hx : x ∈ MaximalCompactGL 𝕜 n) : ‖x.val.det‖ = 1 := by
    have := LocalHarmonicAnalysis.Lr.A.det_K (𝕜 := 𝕜) (n := n) ⟨x, hx⟩
    exact congrArg NNReal.toReal this
  rw [archimedeanAbsDet_eq_prod]
  simp [e (h.1 _), e (h.2 _)]
def S : ArchimedeanTorusIndex K n → ℝ
  | (.inl _, b) => b.val + 1
  | (.inr _, b) => 2 * (b.val + 1)
theorem one_le_S (i : ArchimedeanTorusIndex K n) : 1 ≤ S i := by
  obtain ⟨w | w, b⟩ := i
  · simp only [S]; have : (0 : ℝ) ≤ b.val := by positivity
    linarith
  · simp only [S]; have : (0 : ℝ) ≤ b.val := by positivity
    linarith
theorem archimedeanAbsDet_torus (y : ArchimedeanTorusIndex K n → ℝ) : adI (τ y) = Real.exp (∑ i, S i * y i) := by
  rw [archimedeanAbsDet_eq_prod, Fintype.sum_prod_type, Fintype.sum_sum_type, Real.exp_add, Real.exp_sum, Real.exp_sum]
  congr 1
  · exact Finset.prod_congr rfl fun w _ => norm_det_positiveTorusElement _
  · refine Finset.prod_congr rfl fun w _ => ?_
    show ‖(tD (sl y (.inr w)) : G ℂ n).val.det‖ ^ 2 = _
    rw [norm_det_positiveTorusElement, ← Real.exp_nat_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [S, sl]; push_cast; ring
theorem archimedeanAbsDet_eq_exp_logRoot (g : ArchimedeanGL₃ K n) : adI g = Real.exp (∑ i, S i * lp g i) := by
  obtain ⟨u, hu, k, hk, e⟩ := iwasawa_decomposition_archimedean g
  rw [← archimedeanAbsDet_torus]
  conv_lhs => rw [e]
  rw [mul_assoc, RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_unipotent_mul hu, RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_mul, archimedeanAbsDet_eq_one_of_mem_compact hk, mul_one]
end UnitaryConverseTheorem.UnfoldingMajorants.ArchimedeanIwasawaIntegral
end
end
section
open NumberField Matrix MeasureTheory Measure Multiplicative
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.UnfoldingMajorants.ArchimedeanIwasawaIntegral
open AutomorphicRepresentationsGL hiding WBC
open RankinSelbergTheory (ArchimedeanGL₃ adI ArchUnipotent)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (K n) in
abbrev LogarithmicTorus := Multiplicative (ArchimedeanTorusIndex K n → ℝ)
instance (priority := high) txM : MeasurableSpace (LogarithmicTorus K n) := borel _
instance txB : BorelSpace (LogarithmicTorus K n) := ⟨rfl⟩
theorem τ_conj {u : ArchimedeanGL₃ K n} (h : u ∈ ArchUnipotent K n) (y : ArchimedeanTorusIndex K n → ℝ) : τ y * u * τ (-y) ∈ ArchUnipotent K n :=
  RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff.2 ⟨fun w => uni_conj ((RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff.1 h).1 w) _, fun w => uni_conj ((RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff.1 h).2 w) _⟩
def cF (y : ArchimedeanTorusIndex K n → ℝ) (u : ArchUnipotent K n) : ArchUnipotent K n := ⟨τ y * u.1 * τ (-y), τ_conj u.2 y⟩
theorem continuous_torusConjUnipotent : Continuous fun x : (ArchimedeanTorusIndex K n → ℝ) × ArchUnipotent K n => cF x.1 x.2 :=
  Continuous.subtype_mk (((τ_cont.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul
    (τ_cont.comp (continuous_fst.neg))) _
theorem continuous_cF (y : ArchimedeanTorusIndex K n → ℝ) : Continuous (cF y) :=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
theorem cF_cF_eq_cF_add (y z : ArchimedeanTorusIndex K n → ℝ) (u : ArchUnipotent K n) : cF y (cF z u) = cF (y + z) u := Subtype.ext (by
  show τ y * (τ z * u.1 * τ (-z)) * τ (-y) = τ (y + z) * u.1 * τ (-(y + z))
  rw [neg_add_rev, τ_add, τ_add]; simp only [mul_assoc])
theorem cF_zero_apply (u : ArchUnipotent K n) : cF 0 u = u := Subtype.ext (by
  show τ 0 * u.1 * τ (-0) = u.1
  rw [neg_zero, τ_zero, one_mul, mul_one])
theorem cF_map_mul (y : ArchimedeanTorusIndex K n → ℝ) (a b : ArchUnipotent K n) : cF y (a * b) = cF y a * cF y b := Subtype.ext (by
  show τ y * (a.1 * b.1) * τ (-y) = (τ y * a.1 * τ (-y)) * (τ y * b.1 * τ (-y))
  rw [τ_neg]; simp only [mul_assoc, inv_mul_cancel_left])
def cj (y : ArchimedeanTorusIndex K n → ℝ) : ArchUnipotent K n ≃ₜ* ArchUnipotent K n where
  toFun := cF y
  invFun := cF (-y)
  left_inv u := by rw [cF_cF_eq_cF_add, neg_add_cancel, cF_zero_apply]
  right_inv u := by rw [cF_cF_eq_cF_add, add_neg_cancel, cF_zero_apply]
  map_mul' := cF_map_mul y
  continuous_toFun := continuous_cF y
  continuous_invFun := continuous_cF (-y)
theorem torusConjEquiv_apply (y : ArchimedeanTorusIndex K n → ℝ) (u) : cj y u = cF y u := rfl
def wt : LogarithmicTorus K n →* ℝ≥0 where
  toFun q := mulEquivHaarChar (cj (toAdd q))
  map_one' := by
    have : cj (toAdd (1 : LogarithmicTorus K n)) = ContinuousMulEquiv.refl _ := DFunLike.ext _ _ fun u => cF_zero_apply u
    rw [this, mulEquivHaarChar_refl]
  map_mul' a b := by
    have : cj (toAdd (a * b)) = (cj (toAdd b)).trans (cj (toAdd a)) := DFunLike.ext _ _ fun u => (cF_cF_eq_cF_add _ _ u).symm
    rw [this, mulEquivHaarChar_trans, mul_comm]
theorem wt_apply (y : ArchimedeanTorusIndex K n → ℝ) : wt (ofAdd y) = mulEquivHaarChar (cj y) := rfl
theorem wt_pos (q : LogarithmicTorus K n) : 0 < wt q := mulEquivHaarChar_pos _
theorem lintegral_torusConjUnipotent (l : Measure (ArchUnipotent K n)) [l.IsHaarMeasure] [l.Regular] (y : ArchimedeanTorusIndex K n → ℝ) {f : ArchUnipotent K n → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ u, f u ∂l = wt (ofAdd y) * ∫⁻ u, f (cF y u) ∂l := by
  conv_lhs => rw [← mulEquivHaarChar_smul_map l (cj y)]
  rw [lintegral_smul_measure, lintegral_map hf (show Measurable (cj y) from (continuous_cF y).measurable), ENNReal.smul_def, smul_eq_mul]
  rfl
theorem tor (l : Measure (ArchUnipotent K n)) [l.IsHaarMeasure] [l.Regular] (y : ArchimedeanTorusIndex K n → ℝ) (φ : ArchimedeanGL₃ K n → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ u : ArchUnipotent K n, φ ((τ y)⁻¹ * u.1 * τ y) ∂l = wt (ofAdd y) * ∫⁻ u : ArchUnipotent K n, φ u.1 ∂l := by
  have m : Measurable fun u : ArchUnipotent K n => φ ((τ y)⁻¹ * u.1 * τ y) :=
    hφ.comp (((continuous_const.mul continuous_subtype_val).mul continuous_const).measurable)
  rw [lintegral_torusConjUnipotent l y m]
  congr 2
  funext u
  simp [cF, τ_neg, mul_assoc]
theorem wt_meas : Measurable fun y : ArchimedeanTorusIndex K n → ℝ => (wt (ofAdd y) : ℝ≥0∞) := by
  let l : Measure (ArchUnipotent K n) := Measure.haar
  obtain ⟨C, cC, hC⟩ := exists_compact_mem_nhds (1 : ArchUnipotent K n)
  have mC : MeasurableSet C := cC.measurableSet
  let f : ArchUnipotent K n → ℝ≥0∞ := C.indicator 1
  have mf : Measurable f := measurable_one.indicator mC
  have c0 : l C ≠ 0 := (measure_pos_of_mem_nhds l hC).ne'
  have c1 : l C ≠ ∞ := cC.measure_lt_top.ne
  have k : ∀ y : ArchimedeanTorusIndex K n → ℝ, ∫⁻ u, f (cF (-y) u) ∂l = wt (ofAdd y) * l C := fun y => by
    rw [lintegral_torusConjUnipotent l y (f := fun u => f (cF (-y) u)) (mf.comp (continuous_cF _).measurable)]
    simp only [cF_cF_eq_cF_add, neg_add_cancel, cF_zero_apply]
    rw [lintegral_indicator_one mC]
  have m : Measurable fun y : ArchimedeanTorusIndex K n → ℝ => ∫⁻ u, f (cF (-y) u) ∂l :=
    Measurable.lintegral_prod_right' (f := fun x : (ArchimedeanTorusIndex K n → ℝ) × ArchUnipotent K n => f (cF (-x.1) x.2))
      (mf.comp (continuous_torusConjUnipotent.comp ((continuous_fst.neg).prodMk continuous_snd)).measurable)
  have e : (fun y : ArchimedeanTorusIndex K n → ℝ => (wt (ofAdd y) : ℝ≥0∞)) = fun y => (∫⁻ u, f (cF (-y) u) ∂l) / l C := funext fun y => by
    rw [k, ENNReal.mul_div_cancel_right c0 c1]
  rw [e]
  exact m.div_const _
def wA : (ArchimedeanTorusIndex K n → ℝ) →+ ℝ where
  toFun y := Real.log (wt (ofAdd y))
  map_zero' := by simp
  map_add' a b := by
    rw [ofAdd_add, map_mul, NNReal.coe_mul, Real.log_mul (NNReal.coe_pos.2 (wt_pos _)).ne' (NNReal.coe_pos.2 (wt_pos _)).ne']
theorem continuous_wA : Continuous (wA (K := K) (n := n)) := by
  refine AddMonoidHom.continuous_of_measurable _ (Real.measurable_log.comp ?_)
  exact ENNReal.measurable_toReal.comp wt_meas
theorem wt_form : ∃ L : ArchimedeanTorusIndex K n → ℝ, ∀ y, (wt (ofAdd y) : ℝ) = Real.exp (∑ i, L i * y i) := by
  let f := (wA (K := K) (n := n)).toRealLinearMap continuous_wA
  refine ⟨fun i => f fun j => if i = j then 1 else 0, fun y => ?_⟩
  have e : Real.log (wt (ofAdd y)) = f y := rfl
  have := LinearMap.pi_apply_eq_sum_univ (f : (ArchimedeanTorusIndex K n → ℝ) →ₗ[ℝ] ℝ) y
  rw [← Real.exp_log (NNReal.coe_pos.2 (wt_pos (ofAdd y))), e]
  congr 1
  refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
  simp [mul_comm]
theorem wt_cont : Continuous (wt : LogarithmicTorus K n → ℝ≥0) := by
  have e : (fun q : LogarithmicTorus K n => (wt q : ℝ)) = fun q => Real.exp (wA (toAdd q)) := funext fun q => by
    show _ = Real.exp (Real.log _)
    rw [ofAdd_toAdd, Real.exp_log (NNReal.coe_pos.2 (wt_pos q))]
  refine continuous_induced_rng.2 ?_
  show Continuous fun q : LogarithmicTorus K n => (wt q : ℝ)
  rw [e]
  exact Real.continuous_exp.comp (continuous_wA.comp continuous_toAdd)
end UnitaryConverseTheorem.UnfoldingMajorants.ArchimedeanIwasawaIntegral
end
end
section
open NumberField Matrix MeasureTheory Multiplicative
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.UnfoldingMajorants
namespace ArchimedeanIwasawaIntegral
open AutomorphicRepresentationsGL hiding WBC
open RankinSelbergTheory (ArchimedeanGL₃ adI ArchUnipotent IsSec)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def hh (c : ℝ) (M : ℕ) (t : ℝ) : ℝ := Real.exp (c * t) * ((1 + Real.exp t) ^ M)⁻¹
theorem hh_cont (c : ℝ) (M : ℕ) : Continuous (hh c M) := by
  have p : ∀ t : ℝ, (1 + Real.exp t) ^ M ≠ 0 := fun t => (pow_pos (by positivity) _).ne'
  unfold hh
  exact (by fun_prop : Continuous fun t : ℝ => Real.exp (c * t)).mul (Continuous.inv₀ (by fun_prop) p)
theorem integrable_expWeight_of_lt {c : ℝ} {M : ℕ} (h0 : 0 < c) (h1 : c < M) : Integrable (hh c M) := by
  have m : AEStronglyMeasurable (hh c M) volume := (hh_cont c M).aestronglyMeasurable
  have nn : ∀ t, ‖hh c M t‖ = hh c M t := fun t => Real.norm_of_nonneg (by unfold hh; positivity)
  have a : IntegrableOn (hh c M) (Set.Iic 0) := by
    refine (integrableOn_exp_mul_Iic h0 0).mono' m.restrict (ae_restrict_of_forall_mem measurableSet_Iic fun t ht => ?_)
    rw [nn]
    refine mul_le_of_le_one_right (Real.exp_pos _).le (inv_le_one_of_one_le₀ (one_le_pow₀ ?_))
    linarith [Real.exp_pos t]
  have b : IntegrableOn (hh c M) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a := c - M) (by linarith) 0).mono' m.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have e : Real.exp ((c - M) * t) = Real.exp (c * t) * (Real.exp t ^ M)⁻¹ := by
      rw [sub_mul, Real.exp_sub, Real.exp_nat_mul, div_eq_mul_inv]
    rw [nn, e]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (Real.exp_pos _) _)
      (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) M)) (Real.exp_pos _).le
  have := a.union b
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at this
theorem prod_form {ι : Type} [Fintype ι] (S L y : ι → ℝ) (A M : ℕ) (s : ℝ) :
    Real.exp (∑ i, S i * y i) ^ s * (∏ i, Real.exp (y i) ^ A * (1 + Real.exp (y i)) ^ M)⁻¹ =
      Real.exp (∑ i, L i * y i) * ∏ i, hh (s * S i - L i - A) M (y i) := by
  have e1 : ∏ i, Real.exp (y i) ^ A = Real.exp (A * ∑ i, y i) := by
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => (Real.exp_nat_mul _ _).symm
  have e2 : ∏ i, Real.exp ((s * S i - L i - A) * y i) =
      Real.exp (s * (∑ i, S i * y i) - (∑ i, L i * y i) - A * ∑ i, y i) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hh, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [e1, e2, mul_inv, ← Real.exp_mul, ← mul_assoc, ← mul_assoc, ← Real.exp_add]
  congr 1
  rw [← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring
theorem archimedeanMajorant_eq_modulus_mul_prod (A M : ℕ) (s : ℝ) {L : ArchimedeanTorusIndex K n → ℝ} (hL : ∀ y, (wt (ofAdd y) : ℝ) = Real.exp (∑ i, L i * y i)) (g : ArchimedeanGL₃ K n) :
    fA A M s g = (wt (ofAdd (lp g)) : ℝ) * ∏ i, hh (s * S i - L i - A) M (lp g i) := by
  have e : ∏ w, ∏ a, rt g w a ^ A * (1 + rt g w a) ^ M = ∏ i, Real.exp (lp g i) ^ A * (1 + Real.exp (lp g i)) ^ M := by
    rw [Fintype.prod_prod_type]
    simp only [exp_lp]
  rw [fA, e, archimedeanAbsDet_eq_exp_logRoot, hL, prod_form]
def hX : (ArchimedeanTorusIndex K n → ℝ) ≃ₜ LogarithmicTorus K n where
  toEquiv := Multiplicative.ofAdd
  continuous_toFun := continuous_ofAdd
  continuous_invFun := continuous_toAdd
instance : LocallyCompactSpace (LogarithmicTorus K n) := hX.isClosedEmbedding.locallyCompactSpace
instance : T2Space (LogarithmicTorus K n) := hX.symm.isEmbedding.t2Space
instance : SecondCountableTopology (LogarithmicTorus K n) := hX.symm.isEmbedding.secondCountableTopology
variable (K n) in
def mX : Measure (LogarithmicTorus K n) := (volume : Measure (ArchimedeanTorusIndex K n → ℝ)).map hX
theorem isHaarMeasure_mX : (mX K n).IsHaarMeasure := by
  have h1 : (mX K n).IsMulLeftInvariant := ⟨fun u => by
    obtain ⟨b, rfl⟩ := hX.surjective u
    rw [mX, Measure.map_map (measurable_const_mul _) hX.measurable,
      show (fun v => hX b * v) ∘ hX = hX ∘ (b + ·) from rfl,
      ← Measure.map_map hX.measurable (measurable_const_add b), map_add_left_eq_self]⟩
  have h2 : IsFiniteMeasureOnCompacts (mX K n) := MeasureTheory.Measure.IsFiniteMeasureOnCompacts.map _ hX
  have h3 : (mX K n).IsOpenPosMeasure := hX.continuous.isOpenPosMeasure_map hX.surjective
  exact {}
theorem F_int {c : ArchimedeanTorusIndex K n → ℝ} {M : ℕ} (h0 : ∀ i, 0 < c i) (h1 : ∀ i, c i < M) :
    Integrable (fun q : LogarithmicTorus K n => ((∏ i, hh (c i) M (toAdd q i) : ℝ) : ℂ)) (mX K n) := by
  rw [mX, hX.measurableEmbedding.integrable_map_iff]
  have := Integrable.fintype_prod (𝕜 := ℝ) (f := fun i => hh (c i) M) (μ := fun _ : ArchimedeanTorusIndex K n => (volume : Measure ℝ))
    fun i => integrable_expWeight_of_lt (h0 i) (h1 i)
  exact this.ofReal
end ArchimedeanIwasawaIntegral
open AutomorphicRepresentationsGL hiding WBC
open RankinSelbergTheory (ArchimedeanGL₃ adI ArchUnipotent IsSec)
open ArchimedeanIwasawaIntegral
theorem archimedeanMajorantIntegrable : ArchimedeanMajorantIntegrable₂ := by
  intro K _ _ n hn
  let l : Measure (ArchUnipotent K n) := Measure.haar
  have := RankinSelbergTheory.L1.archimedeanUnipotent_haar_isMulRightInvariant l
  obtain ⟨ν, sf, q⟩ := RankinSelbergTheory.L1.sec_gen_ex (N := ArchUnipotent K n) RankinSelbergTheory.L1.isClosed_archimedeanUnipotent Measure.haar l
  obtain ⟨L, hL⟩ := wt_form (K := K) (n := n)
  have := isHaarMeasure_mX (K := K) (n := n)
  obtain ⟨c, c0, P⟩ := RankinSelbergTheory.ArchimedeanUnfolding₂.push RankinSelbergTheory.L1.isClosed_archimedeanUnipotent q (p := fun g => (ofAdd (lp g) : LogarithmicTorus K n))
    (continuous_ofAdd.comp lp_cont) (fun u hu g => by simp only [lp_N (RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff.1 hu)]) wt wt_cont
    (fun q => ⟨τ (toAdd q), fun g => by simp only [lp_τ, ofAdd_add, ofAdd_toAdd], fun φ hφ => tor l _ φ hφ⟩)
    (fun C hC => ⟨(fun x : LogarithmicTorus K n × ArchimedeanGL₃ K n => τ (toAdd x.1) * x.2) '' (C ×ˢ ArchimedeanMaximalCompact₄ K n),
      (hC.prod isCompact_archimedeanMaximalCompact₂).image ((τ_cont.comp (continuous_toAdd.comp continuous_fst)).mul continuous_snd), fun g hg => by
        obtain ⟨u, hu, k, hk, e⟩ := iwasawa_decomposition_archimedean g
        exact ⟨u, RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff.2 hu, τ (lp g) * k, ⟨(ofAdd (lp g), k), ⟨hg, hk⟩, rfl⟩, by rw [← mul_assoc]; exact e⟩⟩)
    (mX K n)
  refine ⟨ν, ∑ i, |L i| + 1, ⟨sf, _, l, inferInstance, inferInstance, q⟩, fun A s h => ?_⟩
  have B0 : 0 ≤ ∑ i, |L i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ s := by
    have : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    linarith
  have c1 : ∀ i, 0 < s * S i - L i - A := fun i => by
    have a1 : s ≤ s * S i := le_mul_of_one_le_right hs (one_le_S i)
    have a2 : L i ≤ ∑ j, |L j| := (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |L j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ i, s * S i - L i - A < M := ⟨⌈∑ i, |s * S i - L i - A|⌉₊ + 1, fun i => by
    have a1 := (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |s * S j - L j - A|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    have a2 := Nat.le_ceil (∑ i, |s * S i - L i - A|)
    push_cast
    linarith⟩
  refine ⟨M, ?_, fun u hu g => by simp only [fA, rt_mul_of_inN hu, RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_unipotent_mul hu], ?_⟩
  · refine (RankinSelbergTheory.LocalIntegrandEulerProduct.continuous_archimedeanAbsDet₂.rpow_const fun g => .inl (RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos g).ne').mul (Continuous.inv₀
      (continuous_finsetProd _ fun w _ => continuous_finsetProd _ fun a _ =>
        ((continuous_iwasawaRoot w a).pow A).mul ((continuous_const.add (continuous_iwasawaRoot w a)).pow M)) fun g => ?_)
    exact (Finset.prod_pos fun w _ => Finset.prod_pos fun a _ => mul_pos (pow_pos (iwasawaRoot_pos g w a) _)
      (pow_pos (by linarith [iwasawaRoot_pos g w a]) _)).ne'
  · let F : LogarithmicTorus K n → ℂ := fun q => ((∏ i, hh (s * S i - L i - A) M (toAdd q i) : ℝ) : ℂ)
    have mF : Measurable F := by
      refine Complex.measurable_ofReal.comp (Continuous.measurable ?_)
      exact continuous_finsetProd _ fun i _ => (hh_cont _ _).comp ((continuous_apply i).comp continuous_toAdd)
    have e : (fun g : ArchimedeanGL₃ K n => (fA A M s g : ℂ)) = fun g => (wt (ofAdd (lp g) : LogarithmicTorus K n) : ℂ) * F (ofAdd (lp g)) := funext fun g => by
      rw [archimedeanMajorant_eq_modulus_mul_prod A M s hL, Complex.ofReal_mul]; rfl
    rw [e]
    exact (P F mF).2.2 (F_int c1 hM)
end UnitaryConverseTheorem.UnfoldingMajorants
end
end
