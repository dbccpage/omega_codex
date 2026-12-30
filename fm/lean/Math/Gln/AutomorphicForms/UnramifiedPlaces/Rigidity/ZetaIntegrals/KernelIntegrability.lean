import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.ZetaIntegrals.GodementJacquetKernels
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.KernelBounds

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.Steinberg (AdicGeneralLinear)
open GeneralLinearForms.Arcs (Bump intAt muAt)
open Grand.Jacquet (RealMat realMat)
open GeneralLinearForms.Arcs.LocalHaarMeasure GeneralLinearForms.Arcs.MatrixEulerProduct GeneralLinearForms.Main.Top
open RamanujanBound.Cusp (comp compArch)
open RamanujanBound.Change (detPos)
open Grand.Cusp (unitsOff mem_unitsOff isOpen_unitsOff eventually_unitsOff unitsOff_mono)
open Grand.Edge (power)
namespace Kern
variable {r : ℕ} {S T : Finset (Pl ℚ)} {B : BumpFunctionData r} {κ : ∀ v : Pl ℚ, AdicGeneralLinear v r → ℂ} {c : Coef} {h : G ℚ r}

theorem detPos_eq (g : G ℚ r) : detPos g = -lnd g := by rw [detPos, GaussianFoundations.Ideles.pos_mk, GaussianFoundations.Ideles.inorm_eq]; rfl
theorem exp_eq (s : ℂ) (g : G ℚ r) : cexp (s * lnd g) = power s g := by
  rw [power, detPos_eq]; congr 1; push_cast; ring
theorem mem_off : h ∈ unitsOff r T ↔ ∀ v ∉ T, gv v h ∈ KO v r := mem_unitsOff
theorem continuous_localComponent₈ (v : Pl ℚ) : Continuous (gv v : G ℚ r → AdicGeneralLinear v r) := (adelicAnalysis_aux_three_holds ℚ r).cont.2.2 v
theorem exists_off (S : Finset (Pl ℚ)) (h : G ℚ r) : ∃ T, h ∈ unitsOff r T ∧ S ⊆ T := ((eventually_unitsOff h).and (eventually_ge_atTop S)).exists

theorem lint_kerS {k : ∀ v : Pl ℚ, AdicGeneralLinear v r → ℂ} {W} (hk : ∀ v, Continuous (k v)) (hW : Continuous W) (T : Finset (Pl ℚ)) :
    ∫⁻ x, ‖kerS k W T x‖ₑ ∂.haar = (∫⁻ x, ‖kerS k W ∅ x‖ₑ ∂.haar) * ∏ v ∈ T, ∫⁻ x, ‖k v x‖ₑ ∂muAt r v := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert v T hv ih =>
    rw [Finset.prod_insert hv, mul_left_comm, ← ih, mul_comm, ← (split' (r := r) (v := v)).lintegral_comp (meas_kerS hk hW _).enorm,
      ← setLIntegral_eq_of_support_subset (f := fun x => ‖kerS k W T x‖ₑ) (s := comp v ⁻¹' RamanujanBound.Statement.maximalCompact r v),
      ← lintegral_prod_mul (meas_kerS hk hW _).enorm.aemeasurable (hk v).measurable.enorm.aemeasurable]
    · refine lintegral_congr_ae ?_
      filter_upwards [ae_K] with p hp
      rw [kerS_insert hv hp, enorm_mul]
    · intro y hy
      by_contra e
      refine hy ?_
      show ‖kerS k W T y‖ₑ = 0
      rw [kerS, Set.indicator_of_notMem (fun h => e (mem_unitsOff.1 h v hv)), enorm_zero]

theorem mass_le (hr : 1 ≤ r) (hB : Bump B) {s : ℂ} (hs : r < s.re) (n : ℕ) : ∃ D < ⊤, ∀ (k : ∀ v : Pl ℚ, AdicGeneralLinear v r → ℂ) (T : Finset (Pl ℚ)),
    (∫⁻ x, ‖kerS k (archimedeanZetaIntegrand B s) ∅ x‖ₑ ∂.haar) * (∏ v ∈ T, ∫⁻ x : AdicGeneralLinear v r, ‖one 1 x * absPow₂ s x‖ₑ ∂muAt r v) ^ n ≤ D := by
  have hM := (int_glob (T := ∅) (Ψ := fun v => Arcs.truncatedLocalMatrixCharacter v 0) (c := fun _ => 1) hr hB (fun _ => Arcs.FinitePlaceFourierBounds.isStep_localMatrixCharacter 0) (fun _ => norm_one.le)
    (fun _ _ => rfl) hs).2
  rw [hasFiniteIntegral_iff_enorm] at hM
  simp only [kerS_empty]
  set M := ∫⁻ x, ‖glob B (fun v => Arcs.truncatedLocalMatrixCharacter v 0) (fun _ => 1) s x‖ₑ ∂.haar
  generalize ha : (∫⁻ x, ‖Set.indicator _ (fun x : G ℚ r => B (realMat x.1) * power s x) x‖ₑ ∂.haar) = a
  have key (T : Finset (Pl ℚ)) : a * ∏ v ∈ T, ∫⁻ x : AdicGeneralLinear v r, ‖one 1 x * absPow₂ s x‖ₑ ∂muAt r v ≤ M := by
    have := lint_kerS (k := fun v => localZetaIntegrand₂ (Arcs.truncatedLocalMatrixCharacter v 0) 1 s) (fun v => continuous_kloc (Arcs.FinitePlaceFourierBounds.isStep_localMatrixCharacter 0)) (continuous_archimedeanZetaIntegrand (z := s) hB) T
    rw [kerS_empty, ha] at this
    simp only [localKernel_localMatrixCharacter_eq₂] at this
    rw [← this]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ unitsOff r T
    · rw [kerS, Set.indicator_of_mem hx, glob_eq (T := ∅) (fun _ _ => rfl) (Finset.empty_subset T) hx]
      simp only [localKernel_localMatrixCharacter_eq₂, le_refl]
    · rw [kerS, Set.indicator_of_notMem hx, enorm_zero]; exact zero_le
  have h1 : a ≠ ⊤ := ((le_of_eq (by simp)).trans ((key ∅)) |>.trans_lt hM).ne
  by_cases h0 : a = 0
  · exact ⟨0, by simp, fun _ _ => by simp [h0]⟩
  refine ⟨a * (M / a) ^ n, ENNReal.mul_lt_top h1.lt_top (ENNReal.pow_lt_top (ENNReal.div_lt_top hM.ne h0)), fun _ T => ?_⟩
  gcongr
  rw [ENNReal.le_div_iff_mul_le (.inl h0) (.inl h1), mul_comm]
  exact key T

section
variable (hκ : ∀ v ∉ S, κ v = kv v (c · v) (r + 1))
include hκ

theorem fin_eq (hT : S ⊆ T) (hh : h ∈ unitsOff r T) : ∏ᶠ v, κ v (gv v h) = ∏ v ∈ T, κ v (gv v h) := by
  refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
  by_contra e
  refine hv ?_
  simp only [hκ v fun d => e (hT d)]
  exact kv_eq_one_of_mem_KO _ _ _ (mem_off.1 hh v e)

theorem cont_all (hc : ∀ v ∈ S, Continuous (κ v)) (v : Pl ℚ) : Continuous (κ v) := by
  by_cases e : v ∈ S
  · exact hc v e
  · rw [hκ v e]; exact continuous_kv _ _

theorem cont_gl (hB : Bump B) (hc : ∀ v ∈ S, Continuous (κ v)) : Continuous fun h : G ℚ r => B (rm h) * ∏ᶠ v, κ v (gv v h) := by
  refine (hB.1.continuous.comp Arcs.CuspClassStability.continuous_realMat).mul (continuous_iff_continuousAt.2 fun x => ?_)
  obtain ⟨T, h1, h2⟩ := exists_off S x
  refine (continuous_finsetProd T fun v _ => (cont_all hκ hc v).comp (continuous_localComponent₈ v)).continuousAt.congr ?_
  filter_upwards [isOpen_unitsOff.mem_nhds h1] with y hy
  exact (fin_eq hκ h2 hy).symm

omit hκ in
theorem power_off (s : ℂ) (hh : h ∈ unitsOff r T) :
    power s h = power s (RamanujanBound.Cusp.Spectrum.archGL (compArch h) : G ℚ r) * ∏ v ∈ T, absPow₂ s (gv v h) := by
  rw [power_eq_prj T.nodup_toList (by simpa using hh), power_prj _ _ _ T.nodup_toList, Finset.toList_toFinset]
  simp only [absPow_eq_power]
  rfl

theorem gl_eq (s : ℂ) (hT : S ⊆ T) (hh : h ∈ unitsOff r T) :
    B (rm h) * (∏ᶠ v, κ v (gv v h)) * cexp (s * lnd h) = kerS (fun v x => κ v x * absPow₂ s x) (archimedeanZetaIntegrand B s) T h := by
  rw [kerS, Set.indicator_of_mem hh, fin_eq hκ hT hh, exp_eq, power_off s hh, Finset.prod_mul_distrib, archimedeanZetaIntegrand]
  change _ = B (rm h) * _ * ((∏ v ∈ T, κ v (gv v h)) * ∏ v ∈ T, absPow₂ s (gv v h))
  ring

theorem int_gl (hr : 1 ≤ r) (hB : Bump B) (hc : Disc S c) {s : ℂ} (hs : r < s.re)
    (hi : ∀ v ∈ S, Continuous (κ v) ∧ Integrable (fun x => κ v x * absPow₂ s x) (muAt r v)) :
    Integrable (fun h : G ℚ r => B (rm h) * (∏ᶠ v, κ v (gv v h)) * cexp (s * lnd h)) .haar := by
  have := countable_place (E := ℚ)
  have hp : Continuous fun h : G ℚ r => cexp (s * lnd h) := by simp only [exp_eq]; exact Grand.Edge.continuous_power s
  refine ⟨((cont_gl hκ hB fun v e => (hi v e).1).mul hp).aestronglyMeasurable, ?_⟩
  obtain ⟨D, hD, H⟩ := mass_le hr hB hs (r + 1)
  have hu : ⋃ T : Finset (Pl ℚ), ((unitsOff r (T ∪ S) : Subgroup (G ℚ r)) : Set (G ℚ r)) = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun x => (exists_off S x).imp fun T e => unitsOff_mono Finset.subset_union_left e.1
  rw [hasFiniteIntegral_iff_enorm, ← setLIntegral_univ, ← hu, setLIntegral_iUnion_of_directed _
    (Monotone.directed_le fun T T' e => unitsOff_mono (Finset.union_subset_union_left e))]
  refine lt_of_le_of_lt (iSup_le fun T => ?_) (ENNReal.mul_lt_top hD (ENNReal.prod_lt_top fun v e => (hi v e).2.2))
  rw [setLIntegral_congr_fun isOpen_unitsOff.measurableSet fun x hx => congrArg (‖·‖ₑ) (gl_eq hκ s Finset.subset_union_right hx)]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lint_kerS (k := fun v x => κ v x * absPow₂ s x) (fun v => (cont_all hκ (fun v e => (hi v e).1) v).mul (continuous_apow_kernel s)) (continuous_archimedeanZetaIntegrand hB),
    ← Finset.prod_sdiff (Finset.subset_union_right (s₁ := T) (s₂ := S)), ← mul_assoc]
  refine mul_le_mul' (le_trans (mul_le_mul' le_rfl ?_) (H _ ((T ∪ S) \ S))) le_rfl
  rw [← Finset.prod_pow]
  refine Finset.prod_le_prod fun v hv => ?_
  have e := (Finset.mem_sdiff.1 hv).2
  obtain ⟨h1, h2⟩ := kv_mass_le_pow (r := r) (v := v) (c := (c · v)) (fun l => hc l v e) hs.le (r + 1)
  simp only [hκ v e]
  rw [← ofReal_integral_norm_eq_lintegral_enorm h1, ← ofReal_integral_norm_eq_lintegral_enorm (one_int norm_one.le hs.le),
    ← ENNReal.ofReal_pow (integral_nonneg fun _ => norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h2

theorem gl_ne (hh : B (rm h) * ∏ᶠ v, κ v (gv v h) ≠ 0) (v : Pl ℚ) : κ v (gv v h) ≠ 0 := by
  obtain ⟨T, h1, h2⟩ := exists_off (insert v S) h
  rw [fin_eq hκ ((Finset.subset_insert _ _).trans h2) h1] at hh
  exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hh) v (h2 (Finset.mem_insert_self _ _))
end

def lf (S : Finset (Pl ℚ)) (K : Cut r) (c : Coef) (v : Pl ℚ) (x : AdicGeneralLinear v r) : ℂ := if v ∈ S then K.κ v x else kv v (c · v) (r + 1) x
variable {K : Cut r}
theorem ker_eq (S : Finset (Pl ℚ)) (K : Cut r) (c : Coef) (h : G ℚ r) : ker S K c h = K.B (rm h) * ∏ᶠ v, lf S K c v (gv v h) := rfl
theorem lf_eq_kv_of_notMem : ∀ v ∉ S, lf S K c v = kv v (c · v) (r + 1) := fun _ e => funext fun _ => ite_eq_right e
theorem lf_eq_kappa_of_mem : ∀ v ∈ S, lf S K c v = K.κ v := fun _ e => funext fun _ => ite_eq_left e

theorem ker_cont : Continuous (ker S K c) := cont_gl lf_eq_kv_of_notMem K.bump fun v e => by rw [lf_eq_kappa_of_mem v e]; exact (K.step v).1.continuous

theorem ker_int (hr : 1 ≤ r) (hc : Disc S c) {s : ℂ} (hs : r < s.re) : Integrable (fun h => ker S K c h * cexp (s * lnd h)) Measure.haar :=
  int_gl lf_eq_kv_of_notMem hr K.bump hc hs fun v e => by
    rw [lf_eq_kappa_of_mem v e]
    exact ⟨(K.step v).1.continuous, ((K.step v).1.continuous.mul (continuous_apow_kernel s)).integrable_of_hasCompactSupport (K.step v).2.mul_right⟩

theorem ker_ne (hh : ker S K c h ≠ 0) : K.B (rm h) ≠ 0 ∧ (∀ v ∈ S, K.κ v (gv v h) ≠ 0) ∧ ∀ v ∉ S, kv v (c · v) (r + 1) (gv v h) ≠ 0 :=
  ⟨left_ne_zero_of_mul hh, fun v e => lf_eq_kappa_of_mem (K := K) (c := c) v e ▸ gl_ne lf_eq_kv_of_notMem hh v, fun v e => lf_eq_kv_of_notMem (K := K) (c := c) v e ▸ gl_ne lf_eq_kv_of_notMem hh v⟩

theorem exists_scalar {v : Pl ℚ} {k : AdicGeneralLinear v r → ℂ} (hk : Step k) : ∃ z : AdicGeneralLinear v r, ∀ x, k x ≠ 0 → IsIntegralAt₂ (z * x) := by
  obtain ⟨R, hR⟩ := hk.2.isCompact.exists_bound_of_continuousOn (f := fun x : AdicGeneralLinear v r => (of.symm x.val : Arcs.Mv r v)) openEmb.continuous.continuousOn
  obtain ⟨N, h0, hN⟩ := GaussianFoundations.Ideles.exists_nat_small {v} (ε := fun _ => (|R| + 1)⁻¹) fun _ => by positivity
  refine ⟨Units.map (Matrix.scalar (Fin r)).toMonoidHom (Units.mk0 (N : v.adicCompletion ℚ) (Nat.cast_ne_zero.2 h0)), fun x hx i j => ?_⟩
  have h1 : ‖x.val i j‖ ≤ |R| + 1 :=
    (((norm_le_pi_norm _ j).trans (norm_le_pi_norm (of.symm x.val : Arcs.Mv r v) i)).trans (hR x (subset_tsupport _ hx))).trans
      ((le_abs_self R).trans (by linarith))
  have h2 := (hN v (Finset.mem_singleton_self v)).le
  change ‖(Matrix.diagonal (fun _ : Fin r => (N : v.adicCompletion ℚ)) * x.val : Matrix (Fin r) (Fin r) (v.adicCompletion ℚ)) i j‖ ≤ 1
  rw [diagonal_mul, norm_mul]
  exact (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))

variable (S K) in
theorem exists_shift : ∃ g : G ℚ r, ∀ c h, ker S K c h ≠ 0 → Arcs.KernelSupportBounds.Int' (g * h).val ∧ realMat (g * h).val ∈ tsupport K.B := by
  choose z hz using fun v => exists_scalar (K.step v)
  obtain ⟨g, h1, h2⟩ := (adelicAnalysis_aux_three_holds ℚ r).ex 1 (fun v => if v ∈ S then z v else 1)
    (S.eventually_cofinite_notMem.mono fun v e => by rw [ite_eq_right e]; exact one_mem _)
  refine ⟨g, fun c h hh => ⟨fun i j v => ?_, ?_⟩⟩
  · have : IsIntegralAt₂ (gv v (g * h)) := by
      rw [map_mul, h2]
      split_ifs with e
      · exact hz v _ ((ker_ne hh).2.1 v e)
      · rw [one_mul]; exact isIntegralAt_of_godementJacquetKernel_ne_zero _ _ _ ((ker_ne hh).2.2 v e)
    exact this i j
  · have : glInfiniteComponent (g * h) = glInfiniteComponent h := by rw [map_mul, h1, one_mul]
    rw [Arcs.KernelSupportBounds.real_congr (x := g * h) (y := h) this]
    exact subset_tsupport _ (ker_ne hh).1

theorem ker_low : ∃ C, ∀ h, ker S K c h ≠ 0 → lnd h ≤ C := by
  obtain ⟨g, hg⟩ := exists_shift S K
  obtain ⟨C, hC⟩ := Arcs.KernelSupportBounds.supp_low K.bump
  refine ⟨C + detPos g, fun h hh => ?_⟩
  have := hC _ (hg c h hh).1 (hg c h hh).2
  rw [RamanujanBound.Change.detPos_mul, detPos_eq h] at this
  linarith

theorem ker_cpt (t : ℝ) : ∃ Ω, IsCompact Ω ∧ ∀ h, ker S K c h ≠ 0 → t ≤ lnd h → h ∈ Ω := by
  obtain ⟨g, hg⟩ := exists_shift S K
  obtain ⟨Ω, h1, h2⟩ := Arcs.KernelSupportBounds.supp_compact K.bump (detPos g - t)
  refine ⟨_, h1.image (continuous_const_mul g⁻¹), fun h hh ht => ⟨g * h, h2 _ (hg c h hh).1 (hg c h hh).2 ?_, inv_mul_cancel_left _ _⟩⟩
  rw [RamanujanBound.Change.detPos_mul, detPos_eq h]
  linarith

theorem mem_maximalCompact_of_kernel_zero_ne_zero {v : Pl ℚ} {i : ℕ} {x : AdicGeneralLinear v r} (hx : kv v (fun _ => 0) i x ≠ 0) : x ∈ KO v r := by
  have h1 := isIntegralAt_of_godementJacquetKernel_ne_zero _ _ _ hx
  have h2 := kv_const_mul_coefficients (fun _ => 0) 0 i x
  simp only [mul_zero] at h2
  rw [h2] at hx
  have h3 : (ordDet x).toNat = 0 := by
    by_contra e
    exact left_ne_zero_of_mul hx (zero_pow e)
  exact mem_maximalCompact_iff_integral₂.2 ⟨h1, by have := ord_ge h1; omega⟩

theorem ker_zero_off (hh : ker S K 0 h ≠ 0) : h ∈ unitsOff r S := mem_off.2 fun v e => mem_maximalCompact_of_kernel_zero_ne_zero ((ker_ne hh).2.2 v e)

theorem ker_zero : HasCompactSupport (ker S K 0) := by
  obtain ⟨C, hC, H⟩ := Arcs.CuspClassStability.exists_compact K.bump
  obtain ⟨A, hA⟩ := hC.exists_bound_of_continuousOn (Grand.Edge.continuous_power (-1)).continuousOn
  choose M hM using fun v => (K.step v).2.isCompact.exists_bound_of_continuousOn (continuous_apow_kernel (-1)).continuousOn
  obtain ⟨Ω, h1, h2⟩ := ker_cpt (S := S) (K := K) (c := 0) (-(A * ∏ v ∈ S, M v))
  refine HasCompactSupport.intro h1 fun h hh => ?_
  by_contra e
  refine hh (h2 h e ?_)
  have a := hA _ (H _ (Arcs.CuspClassStability.archGL_mem ∅ (compArch h)) (by
    rw [Arcs.KernelSupportBounds.real_congr (y := h) (RamanujanBound.Cusp.Spectrum.compArch_archGL _)]; exact (ker_ne e).1))
  have b : ‖power (-1) h‖ ≤ A * ∏ v ∈ S, M v := by
    rw [power_off _ (ker_zero_off e), norm_mul, norm_prod]
    exact mul_le_mul a (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v d => hM v _ (subset_tsupport _ ((ker_ne e).2.1 v d)))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans a)
  rw [Grand.Edge.norm_power, detPos_eq, neg_re, one_re, neg_neg, one_mul] at b
  linarith [Real.add_one_le_exp (-lnd h)]

end Kern
open Kern in
theorem s_ker : St_ker := fun _ hr _ _ _ hc => ⟨ker_cont, ker_zero, ker_low, ker_cpt, fun _ hs => ker_int hr hc (by linarith)⟩

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
