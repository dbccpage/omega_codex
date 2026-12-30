import Mathlib
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.SimpleSupercuspidalType
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.SimpleSupercuspidals
section
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.TelescopingIntegrals
section step
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
theorem telescoping_geometric_sum (u : G) (Z : ℂ) (g : G → ℂ) (m : ℕ) (y : G) :
    g y = ∑ j ∈ Finset.range m, Z ^ j * (g (u ^ j * y) - Z * g (u * (u ^ j * y))) + Z ^ m * g (u ^ m * y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ' u m, mul_assoc u]
    linear_combination ih
theorem step (u : G) (Z : ℂ) (hZ : ‖Z‖ < 1) (g : G → ℂ) (hg : Measurable g)
    (h0 : Integrable (fun y => g y - Z * g (u * y)) μ) (hv : ∀ y, ∃ M : ℕ, g (u ^ M * y) = 0) :
    Integrable g μ ∧ (1 - Z) * ∫ y, g y ∂μ = ∫ y, (g y - Z * g (u * y)) ∂μ := by
  set g0 : G → ℂ := fun y => g y - Z * g (u * y) with hg0
  have m0 : Measurable g0 := hg.sub ((hg.comp (measurable_const_mul u)).const_mul Z)
  have bd : ∀ y, ‖g y‖ₑ ≤ ∑' j : ℕ, ‖Z‖ₑ ^ j * ‖g0 (u ^ j * y)‖ₑ := fun y => by
    obtain ⟨M, hM⟩ := hv y
    have e := telescoping_geometric_sum u Z g M y
    rw [hM, mul_zero, add_zero] at e
    rw [e]
    refine (enorm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_) (ENNReal.sum_le_tsum _))
    rw [enorm_mul, enorm_pow]
  have hZe : ‖Z‖ₑ < 1 := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_lt_one.2 hZ
  have fin : ∫⁻ y, ‖g y‖ₑ ∂μ < ⊤ := by
    calc ∫⁻ y, ‖g y‖ₑ ∂μ ≤ ∫⁻ y, ∑' j : ℕ, ‖Z‖ₑ ^ j * ‖g0 (u ^ j * y)‖ₑ ∂μ := lintegral_mono bd
      _ = ∑' j : ℕ, ‖Z‖ₑ ^ j * ∫⁻ y, ‖g0 y‖ₑ ∂μ := by
        have mj : ∀ j : ℕ, Measurable fun y => ‖g0 (u ^ j * y)‖ₑ := fun j =>
          (m0.comp (measurable_const_mul _)).enorm
        rw [lintegral_tsum fun j => ((mj j).const_mul _).aemeasurable]
        refine tsum_congr fun j => ?_
        rw [lintegral_const_mul _ (mj j)]
        congr 1
        exact lintegral_mul_left_eq_self (fun y => ‖g0 y‖ₑ) (u ^ j)
      _ = (1 - ‖Z‖ₑ)⁻¹ * ∫⁻ y, ‖g0 y‖ₑ ∂μ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hZe)) h0.2
  have ig : Integrable g μ := ⟨hg.aestronglyMeasurable, fin⟩
  refine ⟨ig, ?_⟩
  have ig' : Integrable (fun y => g (u * y)) μ := ig.comp_mul_left u
  rw [integral_sub ig (ig'.const_mul Z), integral_const_mul, integral_mul_left_eq_self g u]
  ring
end step
section coset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsMulLeftInvariant]
theorem coset_int (U : Subgroup G) (hUo : IsOpen (U : Set G)) (hUc : IsCompact (U : Set G)) [IsFiniteMeasureOnCompacts μ]
    (B : G → ℂ) (hB : HasCompactSupport B) (hi : ∀ u ∈ U, ∀ x, B (x * u) = B x) :
    ∃ T : Finset (G ⧸ U), ∀ H : G → ℂ, (∀ u ∈ U, ∀ x, H (x * u) = H x) →
      Integrable (fun y => B y * H y) μ ∧
      ∫ y, B y * H y ∂μ = μ.real (U : Set G) * ∑ c ∈ T, B c.out * H c.out := by
  have : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology hUo
  have hK : (QuotientGroup.mk '' tsupport B : Set (G ⧸ U)).Finite :=
    (hB.isCompact.image QuotientGroup.continuous_mk).finite_of_discrete
  refine ⟨hK.toFinset, fun H hH => ?_⟩
  set S : G ⧸ U → Set G := fun c => (fun y => c.out⁻¹ * y) ⁻¹' (U : Set G) with hS
  have memS : ∀ c y, y ∈ S c ↔ (y : G ⧸ U) = c := fun c y => by
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    rw [eq_comm, QuotientGroup.eq]; rfl
  have oS : ∀ c, IsOpen (S c) := fun c => hUo.preimage (continuous_const.mul continuous_id)
  have vS : ∀ c, μ (S c) = μ U := fun c => measure_preimage_mul μ _ _
  have fS : ∀ c, μ (S c) < ⊤ := fun c => by rw [vS]; exact hUc.measure_lt_top
  have cl : ∀ (A : G → ℂ), (∀ u ∈ U, ∀ x, A (x * u) = A x) → ∀ y : G, A ((y : G ⧸ U).out) = A y := fun A hA y => by
    have : y⁻¹ * (y : G ⧸ U).out ∈ U := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    have e := hA _ this y
    rw [← e]; congr 1; group
  have key : (fun y => B y * H y) = fun y => ∑ c ∈ hK.toFinset, (B c.out * H c.out) * (S c).indicator (fun _ => (1 : ℂ)) y := by
    funext y
    by_cases hy : (y : G ⧸ U) ∈ hK.toFinset
    · rw [Finset.sum_eq_single_of_mem _ hy]
      · rw [Set.indicator_of_mem ((memS _ _).2 rfl), mul_one, cl B hi, cl H hH]
      · intro c _ hc
        rw [Set.indicator_of_notMem (fun h => hc ((memS _ _).1 h).symm), mul_zero]
    · have : B y = 0 := by
        by_contra h
        exact hy (hK.mem_toFinset.2 ⟨y, subset_tsupport _ h, rfl⟩)
      rw [Finset.sum_eq_zero, this, zero_mul]
      intro c hc
      rw [Set.indicator_of_notMem (fun h => hy (((memS _ _).1 h) ▸ hc)), mul_zero]
  have ii : ∀ c, Integrable ((S c).indicator (fun _ => (1 : ℂ))) μ := fun c =>
    (integrable_indicator_iff (oS c).measurableSet).2 (integrableOn_const (fS c).ne)
  rw [key]
  refine ⟨integrable_finsetSum _ fun c _ => (ii c).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun c _ => (ii c).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_const_mul, integral_indicator_const _ (oS c).measurableSet, Measure.real, vS, Measure.real]
  simp [mul_comm]
end coset
end DedekindConjecture.TelescopingIntegrals
end
end
section
open NumberField Matrix MeasureTheory Polynomial Filter Topology
open scoped Classical
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer (dg diagonalGL_val diagonalGL_mul₂ diagonalGL_comm₂ det_diagonalGL₂)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.TelescopingIntegrals
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
def e1 (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ) : Fin n → Fv F v := fun _ => 1
def eI (v : Pl F) (I : Finset (Fin n)) : Fin n → (Fv F v)ˣ := fun j => if j ∈ I then (SymplecticTransfer.unif v)⁻¹ else 1
def AlternatingSubsetSum (Φ : (Fin n → Fv F v) → ℂ) (S : Finset (Fin n)) (y : GLv (Fin n) v) : ℂ :=
  ∑ I ∈ S.powerset, (-1) ^ I.card * Φ (e1 F v n ᵥ* (dg (eI v I) * y).val)
def gS (f : GLv (Fin n) v → ℂ) (Φ : (Fin n → Fv F v) → ℂ) (D : GLv (Fin n) v) (s : ℂ) (S : Finset (Fin n))
    (y : GLv (Fin n) v) : ℂ := f (y⁻¹ * D * y) * AlternatingSubsetSum Φ S y * (‖y.val.det‖ : ℂ) ^ s
theorem ones_vecMul_diag_mul (t : Fin n → (Fv F v)ˣ) (y : GLv (Fin n) v) :
    e1 F v n ᵥ* (dg t * y).val = (fun i => (t i).val) ᵥ* y.val := by
  rw [Units.val_mul, ← Matrix.vecMul_vecMul, diagonalGL_val]
  congr 1
  ext i
  simp [vecMul_diagonal, e1]
theorem eI_insert_of_notMem {a : Fin n} {I : Finset (Fin n)} (h : a ∉ I) : eI v (insert a I) = eI v I * eI v {a} := by
  funext j
  by_cases e : j = a
  · subst e; simp [eI, h]
  · simp [eI, e]
theorem Wf_insert (Φ : (Fin n → Fv F v) → ℂ) {a : Fin n} {S : Finset (Fin n)} (h : a ∉ S) (y : GLv (Fin n) v) :
    AlternatingSubsetSum Φ (insert a S) y = AlternatingSubsetSum Φ S y - AlternatingSubsetSum Φ S (dg (eI v {a}) * y) := by
  unfold AlternatingSubsetSum
  rw [Finset.sum_powerset_insert h, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun I hI => ?_
  have hI' : a ∉ I := fun e => h (Finset.mem_powerset.1 hI e)
  rw [Finset.card_insert_of_notMem hI', eI_insert_of_notMem hI', diagonalGL_mul₂, mul_assoc, pow_succ]
  ring
theorem norm_det_u (a : Fin n) : ‖(dg (eI v {a})).val.det‖ = SymplecticTransfer.qv v := by
  rw [det_diagonalGL₂, norm_prod, Finset.prod_eq_single a]
  · simp [eI, SymplecticTransfer.norm_unif, inv_inv]
  · intro b _ hb; simp [eI, hb]
  · simp
theorem one_lt_placeNorm₃ (v : Pl F) : 1 < SymplecticTransfer.qv v := SymplecticTransfer.one_lt_residueCard₇ v
theorem cpow_q (s : ℂ) : ((SymplecticTransfer.qv v : ℂ) ^ (-s)) * (SymplecticTransfer.qv v : ℂ) ^ s = 1 := by
  have : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans (one_lt_placeNorm₃ v)).ne'
  rw [← Complex.cpow_add _ _ this]; simp
theorem gS_insert_eq_sub (f : GLv (Fin n) v → ℂ) (Φ : (Fin n → Fv F v) → ℂ) (l : Fin n → (Fv F v)ˣ) (s : ℂ) {a : Fin n}
    {S : Finset (Fin n)} (h : a ∉ S) (y : GLv (Fin n) v) :
    gS f Φ (dg l) s (insert a S) y = gS f Φ (dg l) s S y - (SymplecticTransfer.qv v : ℂ) ^ (-s) * gS f Φ (dg l) s S (dg (eI v {a}) * y) := by
  unfold gS
  rw [Wf_insert Φ h]
  have e1' : (dg (eI v {a}) * y)⁻¹ * dg l * (dg (eI v {a}) * y) = y⁻¹ * dg l * y := by
    have e0 : (dg (eI v {a}))⁻¹ * dg l * dg (eI v {a}) = dg l := by
      rw [mul_assoc, diagonalGL_comm₂ l, inv_mul_cancel_left]
    calc _ = y⁻¹ * ((dg (eI v {a}))⁻¹ * dg l * dg (eI v {a})) * y := by group
      _ = _ := by rw [e0]
  have e2 : (‖(dg (eI v {a}) * y).val.det‖ : ℂ) ^ s = (SymplecticTransfer.qv v : ℂ) ^ s * (‖y.val.det‖ : ℂ) ^ s := by
    rw [Units.val_mul, Matrix.det_mul, norm_mul, norm_det_u, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (zero_lt_one.trans (one_lt_placeNorm₃ v)).le (norm_nonneg _)]
  rw [e1', e2]
  linear_combination (f (y⁻¹ * dg l * y) * AlternatingSubsetSum Φ S (dg (eI v {a}) * y) * (‖y.val.det‖ : ℂ) ^ s) * cpow_q (v := v) s
theorem coord_le (c : Fin n → Fv F v) (y : GLv (Fin n) v) (i : Fin n) :
    ‖c i‖ ≤ ‖c ᵥ* y.val‖ * ∑ j, ‖(y⁻¹).val j i‖ := by
  have e : c = (c ᵥ* y.val) ᵥ* (y⁻¹).val := by
    rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
  have g : ∀ z : Fin n → Fv F v, ‖(z ᵥ* (y⁻¹).val) i‖ ≤ ‖z‖ * ∑ j, ‖(y⁻¹).val j i‖ := fun z => by
    simp only [Matrix.vecMul, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm z j) (norm_nonneg _)
  conv_lhs => rw [e]
  exact g _
theorem schwartzBruhat_support_bounded {Φ : (Fin n → Fv F v) → ℂ} (hΦ : Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v) : ∃ R : ℝ, 0 ≤ R ∧ ∀ z, Φ z ≠ 0 → ‖z‖ ≤ R := by
  obtain ⟨c, hc⟩ := hΦ.2.isCompact.isBounded.exists_norm_le
  exact ⟨max c 0, le_max_right _ _, fun z h => (hc z (subset_tsupport _ h)).trans (le_max_left _ _)⟩
theorem diag_pow₂ (t : Fin n → (Fv F v)ˣ) (M : ℕ) : dg t ^ M = dg (t ^ M) := by
  induction M with
  | zero => simp
  | succ M ih => rw [pow_succ, ih, ← diagonalGL_mul₂, pow_succ]
theorem vanish {Φ : (Fin n → Fv F v) → ℂ} (hΦ : Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v) {a : Fin n} {S : Finset (Fin n)} (h : a ∉ S)
    (y : GLv (Fin n) v) : ∃ M : ℕ, AlternatingSubsetSum Φ S (dg (eI v {a}) ^ M * y) = 0 := by
  obtain ⟨R, hR0, hR⟩ := schwartzBruhat_support_bounded hΦ
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (R * ∑ j, ‖(y⁻¹).val j a‖) (one_lt_placeNorm₃ v)
  refine ⟨M, Finset.sum_eq_zero fun I hI => ?_⟩
  have hI' : a ∉ I := fun e => h (Finset.mem_powerset.1 hI e)
  by_contra hne
  have h0 : Φ (e1 F v n ᵥ* (dg (eI v I) * (dg (eI v {a}) ^ M * y)).val) ≠ 0 := right_ne_zero_of_mul hne
  rw [diag_pow₂, ← mul_assoc, ← diagonalGL_mul₂, ones_vecMul_diag_mul] at h0
  have h1 := coord_le (fun i => ((eI v I * eI v {a} ^ M) i).val) y a
  have h2 : ‖((eI v I * eI v {a} ^ M) a).val‖ = SymplecticTransfer.qv v ^ M := by
    simp [eI, hI', SymplecticTransfer.norm_unif]
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_right (hR _ h0)
    (Finset.sum_nonneg (s := Finset.univ) (f := fun j => ‖(y⁻¹).val j a‖) fun j _ => norm_nonneg _)
  linarith
section meas
variable [MeasurableSpace (GLv (Fin n) v)] [SimpleTraceFormula.LG (GLv (Fin n) v)]
theorem cont_Wf {Φ : (Fin n → Fv F v) → ℂ} (hΦ : Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v) (S : Finset (Fin n)) :
    Continuous (AlternatingSubsetSum Φ S : GLv (Fin n) v → ℂ) := by
  unfold AlternatingSubsetSum
  refine continuous_finsetSum _ fun I _ => continuous_const.mul (hΦ.1.continuous.comp ?_)
  exact continuous_const.matrix_vecMul (Units.continuous_val.comp (continuous_const.mul continuous_id))
theorem cont_conj {f : GLv (Fin n) v → ℂ} (hf : Continuous f) (D : GLv (Fin n) v) :
    Continuous fun y : GLv (Fin n) v => f (y⁻¹ * D * y) :=
  hf.comp ((continuous_inv.mul continuous_const).mul continuous_id)
theorem cont_det (s : ℂ) : Continuous fun y : GLv (Fin n) v => (‖y.val.det‖ : ℂ) ^ s := by
  refine Continuous.cpow (Complex.continuous_ofReal.comp (Units.continuous_val.matrix_det.norm))
    continuous_const fun y => ?_
  refine Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 ?_)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 y.isUnit).ne_zero
theorem continuous_subsetIntegrand {f : GLv (Fin n) v → ℂ} (hf : Continuous f) {Φ : (Fin n → Fv F v) → ℂ} (hΦ : Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v)
    (D : GLv (Fin n) v) (s : ℂ) (S : Finset (Fin n)) : Continuous (gS f Φ D s S) :=
  ((cont_conj hf D).mul (cont_Wf hΦ S)).mul (cont_det s)
theorem norm_Z {s : ℂ} (hs : 0 < s.re) : ‖(SymplecticTransfer.qv v : ℂ) ^ (-s)‖ < 1 := by
  have h1 := one_lt_placeNorm₃ v
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  exact Real.rpow_lt_one_of_one_lt_of_neg h1 (by simpa using hs)
theorem tel (μ : Measure (GLv (Fin n) v)) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] {f : GLv (Fin n) v → ℂ} (hf : Continuous f)
    {Φ : (Fin n → Fv F v) → ℂ} (hΦ : Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v) (l : Fin n → (Fv F v)ˣ) {s : ℂ} (hs : 0 < s.re)
    (A : Finset (Fin n)) : ∀ S, Disjoint S A → Integrable (gS f Φ (dg l) s (S ∪ A)) μ →
      Integrable (gS f Φ (dg l) s S) μ ∧
      (1 - (SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ A.card * ∫ y, gS f Φ (dg l) s S y ∂μ = ∫ y, gS f Φ (dg l) s (S ∪ A) y ∂μ := by
  induction A using Finset.induction_on with
  | empty => intro S _ h; simpa using h
  | insert a A ha ih =>
    intro S hd hi
    have haS : a ∉ S := fun e => Finset.disjoint_left.1 hd e (Finset.mem_insert_self _ _)
    have hu : S ∪ insert a A = insert a S ∪ A := by
      rw [Finset.union_insert, Finset.insert_union]
    have hd' : Disjoint (insert a S) A := by
      rw [Finset.disjoint_insert_left]
      exact ⟨ha, hd.mono_right (Finset.subset_insert _ _)⟩
    rw [hu] at hi ⊢
    obtain ⟨i1, e1⟩ := ih (insert a S) hd' hi
    have eq : (fun y => gS f Φ (dg l) s S y - (SymplecticTransfer.qv v : ℂ) ^ (-s) * gS f Φ (dg l) s S (dg (eI v {a}) * y)) =
        gS f Φ (dg l) s (insert a S) := by
      funext y; rw [gS_insert_eq_sub f Φ l s haS]
    have st := DedekindConjecture.TelescopingIntegrals.step μ (dg (eI v {a})) _ (norm_Z hs) (gS f Φ (dg l) s S) (continuous_subsetIntegrand hf hΦ _ s S).measurable
      (by rw [eq]; exact i1) (fun y => by
        obtain ⟨M, hM⟩ := vanish hΦ haS y
        exact ⟨M, by simp [gS, hM]⟩)
    rw [eq] at st
    refine ⟨st.1, ?_⟩
    rw [Finset.card_insert_of_notMem ha, pow_succ, mul_assoc, st.2, e1]
end meas
end DedekindConjecture.TelescopingIntegrals
end
end
section
open NumberField Matrix MeasureTheory Polynomial Filter Topology
open scoped Classical
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer (dg diagonalGL_val diagonalGL_mul₂ diagonalGL_comm₂ det_diagonalGL₂ diagonalGL_inv₃)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.TelescopingIntegrals
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem schwartzBruhat_uniformly_locallyConstant {Φ : (Fin n → Fv F v) → ℂ} (hΦ : Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z z', ‖z - z'‖ ≤ δ → Φ z = Φ z' := by
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (c := fun w : ℂ => Φ ⁻¹' {w}) hΦ.2.isCompact
    (fun w => hΦ.1.isOpen_fiber w) (fun z _ => Set.mem_iUnion.2 ⟨Φ z, rfl⟩)
  have key : ∀ z ∈ tsupport Φ, ∀ z', dist z' z < δ → Φ z' = Φ z := fun z hz z' h => by
    obtain ⟨w, hw⟩ := hL z hz
    have a : Φ z = w := hw (Metric.mem_ball_self hδ)
    have b : Φ z' = w := hw (Metric.mem_ball.2 h)
    rw [a, b]
  refine ⟨δ / 2, half_pos hδ, fun z z' h => ?_⟩
  have h' : dist z z' < δ := by rw [dist_eq_norm]; linarith
  by_cases hz : z ∈ tsupport Φ
  · exact (key z hz z' (by rwa [dist_comm])).symm
  by_cases hz' : z' ∈ tsupport Φ
  · exact key z' hz' z h'
  rw [image_eq_zero_of_notMem_tsupport hz, image_eq_zero_of_notMem_tsupport hz']
theorem exists_diag_of_mem_centralizer (l : Fin n → (Fv F v)ˣ) (hl : Function.Injective fun i => (l i).val) (a : GLv (Fin n) v)
    (ha : a ∈ SimpleTraceFormula.ElementCentralizer (dg l)) : ∃ t, a = dg t := by
  have e : dg l * a = a * dg l := (Subgroup.mem_centralizer_iff.1 ha (dg l) rfl)
  have e' : diagonal (fun i => (l i).val) * a.val = a.val * diagonal fun i => (l i).val := by
    simpa [diagonalGL_val] using congrArg Units.val e
  have d0 : ∀ i j, i ≠ j → a.val i j = 0 := fun i j hij => by
    have := congrFun (congrFun e' i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at this
    have h2 : (l i).val - (l j).val ≠ 0 := sub_ne_zero.2 fun h => hij (hl h)
    have h3 : ((l i).val - (l j).val) * a.val i j = 0 := by rw [sub_mul, this, mul_comm, sub_self]
    exact (mul_eq_zero.1 h3).resolve_left h2
  have dd : a.val = diagonal fun i => a.val i i := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · rw [d0 i j h, Matrix.diagonal_apply_ne _ h]
  have hdet : a.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 a.isUnit).ne_zero
  have nz : ∀ i, a.val i i ≠ 0 := fun i h => hdet (by
    rw [dd, Matrix.det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) h)
  refine ⟨fun i => Units.mk0 _ (nz i), Units.ext ?_⟩
  rw [diagonalGL_val]
  simpa using dd
theorem cpt_bd {C : Set (GLv (Fin n) v)} (hC : IsCompact C) : ∃ b : ℝ, 0 ≤ b ∧ ∀ q ∈ C, ∀ i j,
    ‖q.val i j‖ ≤ b ∧ ‖(q⁻¹).val i j‖ ≤ b := by
  have c1 : ∀ i j, Continuous fun y : GLv (Fin n) v => ‖y.val i j‖ := fun i j =>
    (Units.continuous_val.matrix_elem i j).norm
  have c2 : ∀ i j, Continuous fun y : GLv (Fin n) v => ‖(y⁻¹).val i j‖ := fun i j =>
    ((Units.continuous_val.comp continuous_inv).matrix_elem i j).norm
  have c : Continuous fun y : GLv (Fin n) v => ∑ i, ∑ j, (‖y.val i j‖ + ‖(y⁻¹).val i j‖) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (c1 i j).add (c2 i j)
  obtain ⟨b, hb⟩ := hC.exists_bound_of_continuousOn c.continuousOn
  refine ⟨|b|, abs_nonneg _, fun q hq i j => ?_⟩
  have h := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans ((hb q hq).trans (le_abs_self b)))
  have n1 : ∀ (i j : Fin n), 0 ≤ ‖q.val i j‖ + ‖(q⁻¹).val i j‖ := fun i j => by positivity
  have h1 : ‖q.val i j‖ + ‖(q⁻¹).val i j‖ ≤ ∑ i, ∑ j, (‖q.val i j‖ + ‖(q⁻¹).val i j‖) :=
    (Finset.single_le_sum (f := fun j => ‖q.val i j‖ + ‖(q⁻¹).val i j‖) (fun j _ => n1 i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, (‖q.val i j‖ + ‖(q⁻¹).val i j‖))
        (fun i _ => Finset.sum_nonneg fun j _ => n1 i j) (Finset.mem_univ i))
  have p1 := norm_nonneg (q.val i j)
  have p2 := norm_nonneg ((q⁻¹).val i j)
  constructor <;> linarith
theorem box_cpt (R : ℝ) : IsCompact {g : GLv (Fin n) v | ∀ i j, ‖g.val i j‖ ≤ R ∧ ‖(g⁻¹).val i j‖ ≤ R} := by
  have m : IsCompact {M : Matrix (Fin n) (Fin n) (Fv F v) | ∀ i j, ‖M i j‖ ≤ R} := by
    have := isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n =>
      isCompact_closedBall (0 : Fv F v) R
    have e : {M : Matrix (Fin n) (Fin n) (Fv F v) | ∀ i j, ‖M i j‖ ≤ R} =
        (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : Fv F v) R) :=
      Set.ext fun g => ⟨fun h i _ j _ => by simpa using h i j, fun h i j => by simpa using h i trivial j trivial⟩
    rw [e]; exact this
  convert (SymplecticTransfer.gl_closedEmb (ι := Fin n) (A := Fv F v)).isCompact_preimage (m.prod m) using 1
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod]
  exact ⟨fun h => ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩, fun h i j => ⟨h.1 i j, h.2 i j⟩⟩
theorem sum_le_card_mul₂ {b : ℝ} (x : Fin n → ℝ) (h : ∀ j, x j ≤ b) : ∑ j, x j ≤ n * b := by
  have := Finset.sum_le_card_nsmul Finset.univ x b fun j _ => h j
  simpa using this
theorem charpoly_diag₂ (l : Fin n → (Fv F v)ˣ) : (dg l).val.charpoly = ∏ i, (X - C (l i).val) := by
  rw [diagonalGL_val, Matrix.charpoly_diagonal]
theorem one_le_norm_subsetUnit (I : Finset (Fin n)) (i : Fin n) : 1 ≤ ‖(eI v I i).val‖ := by
  unfold eI
  split_ifs
  · simpa [SymplecticTransfer.norm_unif] using (one_lt_placeNorm₃ v).le
  · simp
end DedekindConjecture.TelescopingIntegrals
end
end
section
open NumberField Matrix MeasureTheory Polynomial Filter Topology
open scoped Classical
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer (dg diagonalGL_val diagonalGL_mul₂ diagonalGL_comm₂ det_diagonalGL₂ diagonalGL_inv₃)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.TelescopingIntegrals
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem upper {Φ : (Fin n → Fv F v) → ℂ} {R b : ℝ} (hR0 : 0 ≤ R) (hR : ∀ z, Φ z ≠ 0 → ‖z‖ ≤ R) {q : GLv (Fin n) v}
    (hq : ∀ i j, ‖(q⁻¹).val i j‖ ≤ b) {S : Finset (Fin n)} {t : Fin n → (Fv F v)ˣ} (hW : AlternatingSubsetSum Φ S (dg t * q) ≠ 0) (i : Fin n) :
    ‖(t i).val‖ ≤ R * (n * b) := by
  obtain ⟨I, hI, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hW
  have h0 := right_ne_zero_of_mul hne
  rw [← mul_assoc, ← diagonalGL_mul₂, ones_vecMul_diag_mul] at h0
  have h1 := coord_le (fun i => ((eI v I * t) i).val) q i
  have h2 : ‖(t i).val‖ ≤ ‖((eI v I * t) i).val‖ := by
    rw [Pi.mul_apply, Units.val_mul, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_norm_subsetUnit I i)
  have h3 : ∑ j, ‖(q⁻¹).val j i‖ ≤ n * b := sum_le_card_mul₂ _ fun j => hq j i
  exact h2.trans (h1.trans (mul_le_mul (hR _ h0) h3 (Finset.sum_nonneg fun _ _ => norm_nonneg _) hR0))
theorem lower {Φ : (Fin n → Fv F v) → ℂ} {δ b : ℝ} (hδ : ∀ z z', ‖z - z'‖ ≤ δ → Φ z = Φ z') {q : GLv (Fin n) v}
    (hb : 0 ≤ b) (hq : ∀ i j, ‖q.val i j‖ ≤ b) (t : Fin n → (Fv F v)ˣ) (a : Fin n) (hδ0 : 0 ≤ δ)
    (h : ‖(t a).val‖ * ((1 + SymplecticTransfer.qv v) * b) ≤ δ) : AlternatingSubsetSum Φ Finset.univ (dg t * q) = 0 := by
  have e : (Finset.univ : Finset (Fin n)) = insert a (Finset.univ.erase a) := (Finset.insert_erase (Finset.mem_univ a)).symm
  rw [e, Wf_insert Φ (Finset.notMem_erase a _), sub_eq_zero]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hI' : a ∉ I := fun e => (Finset.notMem_erase a _) (Finset.mem_powerset.1 hI e)
  congr 1
  have e1' : dg (eI v I) * (dg t * q) = dg (eI v I * t) * q := by rw [diagonalGL_mul₂, mul_assoc]
  have e2' : dg (eI v I) * (dg (eI v {a}) * (dg t * q)) = dg (eI v I * (eI v {a} * t)) * q := by
    rw [diagonalGL_mul₂, diagonalGL_mul₂, mul_assoc, mul_assoc]
  rw [e1', e2', ones_vecMul_diag_mul, ones_vecMul_diag_mul]
  apply hδ
  rw [← Matrix.sub_vecMul]
  refine (pi_norm_le_iff_of_nonneg hδ0).2 fun j => ?_
  have hv : ∀ i, i ≠ a → ((fun i => ((eI v I * t) i).val) - fun i => ((eI v I * (eI v {a} * t)) i).val) i = 0 := fun i hi => by
    simp [eI, hi]
  have hva : ((fun i => ((eI v I * t) i).val) - fun i => ((eI v I * (eI v {a} * t)) i).val) a =
      (t a).val - ((SymplecticTransfer.unif v)⁻¹).val * (t a).val := by
    simp [eI, hI']
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single a (fun i _ hi => by rw [hv i hi, zero_mul]) (by simp), hva, norm_mul]
  refine le_trans ?_ h
  have hq1 : ‖(t a).val - ((SymplecticTransfer.unif v)⁻¹).val * (t a).val‖ ≤ ‖(t a).val‖ * (1 + SymplecticTransfer.qv v) := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv, SymplecticTransfer.norm_unif, inv_inv]; ring
  have := one_lt_placeNorm₃ v
  calc _ ≤ (‖(t a).val‖ * (1 + SymplecticTransfer.qv v)) * b := mul_le_mul hq1 (hq a j) (norm_nonneg _) (by positivity)
    _ = _ := by ring
theorem hasCompactSupport_alternatingSubsetSum (hn : 0 < n) (l : Fin n → (Fv F v)ˣ) (hl : Function.Injective fun i => (l i).val)
    {f : GLv (Fin n) v → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) {Φ : (Fin n → Fv F v) → ℂ} (hΦ : Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v) :
    HasCompactSupport fun y : GLv (Fin n) v => f (y⁻¹ * dg l * y) * AlternatingSubsetSum Φ Finset.univ y := by
  have sep : (dg l).val.charpoly.Separable := by
    rw [charpoly_diag₂]; exact (separable_prod_X_sub_C_iff).2 hl
  obtain ⟨C, hC, hCy⟩ := ((SimpleTraceFormula.conjugationProperFinitePlace_holds F v n hn).1 (dg l) sep).1 (tsupport f) hf.2.isCompact
  obtain ⟨b, hb0, hb⟩ := cpt_bd hC
  obtain ⟨R, hR0, hR⟩ := schwartzBruhat_support_bounded hΦ
  obtain ⟨δ, hδ0, hδ⟩ := schwartzBruhat_uniformly_locallyConstant hΦ
  have hq1 := one_lt_placeNorm₃ v
  set E : ℝ := (1 + SymplecticTransfer.qv v) * (b + 1) with hE
  have hE0 : 0 < E := by positivity
  have t2 : T2Space (GLv (Fin n) v) := (SymplecticTransfer.gl_closedEmb (ι := Fin n) (A := Fv F v)).isEmbedding.t2Space
  have r1 : R1Space (GLv (Fin n) v) := T2Space.r1Space
  refine HasCompactSupport.intro (box_cpt (max (R * (n * b) * b) (b * (E / δ)))) fun y hy => ?_
  by_contra hne
  apply hy
  have hf0 := left_ne_zero_of_mul hne
  have hW := right_ne_zero_of_mul hne
  obtain ⟨a, q, hq, e⟩ := hCy y (subset_tsupport _ hf0)
  obtain ⟨t, ht⟩ := exists_diag_of_mem_centralizer l hl a.1 a.2
  have ey : y = dg t * q := by rw [e, ← ht]; rfl
  clear e
  subst ey
  have up := upper hR0 hR (fun i j => (hb q hq i j).2) hW
  have lo : ∀ i, δ / E ≤ ‖(t i).val‖ := fun i => by
    by_contra hlt
    rw [not_le, lt_div_iff₀ hE0] at hlt
    refine hW (lower hδ hb0 (fun i j => (hb q hq i j).1) t i hδ0.le ?_)
    refine le_trans ?_ hlt.le
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [hE]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hlo : 0 < δ / E := by positivity
  intro i j
  constructor
  · rw [Units.val_mul, diagonalGL_val, Matrix.diagonal_mul, norm_mul]
    exact le_max_of_le_left (mul_le_mul (up i) (hb q hq i j).1 (norm_nonneg _) (mul_nonneg hR0 (by positivity)))
  · rw [_root_.mul_inv_rev, ← diagonalGL_inv₃, Units.val_mul, diagonalGL_val, Matrix.mul_diagonal, norm_mul]
    refine le_max_of_le_right (mul_le_mul (hb q hq i j).2 ?_ (norm_nonneg _) hb0)
    rw [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv]
    have := inv_anti₀ hlo (lo j)
    rwa [inv_div] at this
end DedekindConjecture.TelescopingIntegrals
end
end
section
open NumberField Matrix MeasureTheory Polynomial Filter Topology
open scoped Classical
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer (dg diagonalGL_val diagonalGL_mul₂ diagonalGL_comm₂ det_diagonalGL₂ diagonalGL_inv₃)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.TelescopingIntegrals
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem alg_sum {ι : Type} (T : Finset ι) (g : ι → ℂ) (h : ∀ i ∈ T, IsAlgebraic ℚ (g i)) :
    IsAlgebraic ℚ (∑ i ∈ T, g i) := by
  induction T using Finset.induction_on with
  | empty => simpa using isAlgebraic_zero
  | insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem alg_Wf {Φ : (Fin n → Fv F v) → ℂ} (h : ∀ x, IsAlgebraic ℚ (Φ x)) (S : Finset (Fin n)) (y : GLv (Fin n) v) :
    IsAlgebraic ℚ (AlternatingSubsetSum Φ S y) :=
  alg_sum _ _ fun I _ => ((isAlgebraic_one.neg).pow _).mul (h _)
theorem lc_sum {X : Type} [TopologicalSpace X] {ι : Type} (T : Finset ι) (g : ι → X → ℂ) (h : ∀ i ∈ T, IsLocallyConstant (g i)) :
    IsLocallyConstant fun x => ∑ i ∈ T, g i x := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsLocallyConstant.const 0
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem det_cpow (k : ℤ) (s : ℂ) : (((SymplecticTransfer.qv v ^ k : ℝ)) : ℂ) ^ s = ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ (-k) := by
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have c0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
  have p0 : ((SymplecticTransfer.qv v ^ k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (zpow_pos q0 k).ne'
  rw [Complex.cpow_def_of_ne_zero p0, Complex.cpow_def_of_ne_zero c0, ← Complex.exp_int_mul,
    ← Complex.ofReal_log (zpow_pos q0 k).le, ← Complex.ofReal_log q0.le, Real.log_zpow]
  congr 1
  push_cast
  ring
section meas
variable [MeasurableSpace (GLv (Fin n) v)] [SimpleTraceFormula.LG (GLv (Fin n) v)]
theorem core (μ : Measure (GLv (Fin n) v)) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] (hn : 0 < n) (l : Fin n → (Fv F v)ˣ)
    (hl : Function.Injective fun i => (l i).val) {f : GLv (Fin n) v → ℂ} (hf : IsLocallyConstantCompactSupport₂ f)
    (hfa : ∀ x, IsAlgebraic ℚ (f x)) {Φ : (Fin n → Fv F v) → ℂ} (hΦ : Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v) (hΦa : ∀ x, IsAlgebraic ℚ (Φ x)) :
    ∃ (c : ℝ) (j : ℤ) (P : ℂ[X]), 0 < c ∧ (∀ i, IsAlgebraic ℚ (P.coeff i)) ∧ ∀ s : ℂ, 0 < s.re →
      Integrable (gS f Φ (dg l) s ∅) μ ∧ (1 - (SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ n * ∫ y, gS f Φ (dg l) s ∅ y ∂μ =
        c * ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ j * P.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) := by
  set B : GLv (Fin n) v → ℂ := fun y => f (y⁻¹ * dg l * y) * AlternatingSubsetSum Φ Finset.univ y with hBd
  have hB : HasCompactSupport B := hasCompactSupport_alternatingSubsetSum hn l hl hf hΦ
  have cj : Continuous fun y : GLv (Fin n) v => y⁻¹ * dg l * y := (continuous_inv.mul continuous_const).mul continuous_id
  have hBl : IsLocallyConstant B := by
    refine (hf.1.comp_continuous cj).mul (lc_sum _ _ fun I _ => (IsLocallyConstant.const _).mul (hΦ.1.comp_continuous ?_))
    exact continuous_const.matrix_vecMul (Units.continuous_val.comp (continuous_const.mul continuous_id))
  obtain ⟨K, hKo, hKc, hKi⟩ := (SimpleTraceFormula.operatorDatum _ μ SimpleTraceFormula.lGrp_GLv).1 B ⟨hBl, hB⟩
  set U : Subgroup (GLv (Fin n) v) := K ⊓ SymplecticTransfer.IntegralGLSubgroup v (Fin n) with hU
  have hUo : IsOpen (U : Set (GLv (Fin n) v)) := hKo.inter SymplecticTransfer.integralGLSubgroup_open
  have hUc : IsCompact (U : Set (GLv (Fin n) v)) := hKc.inter_right SymplecticTransfer.integralGLSubgroup_compact.isClosed
  obtain ⟨T, hT⟩ := coset_int μ U hUo hUc B hB fun u hu x => (hKi u hu.1 x).2
  choose κ hκ using fun y : GLv (Fin n) v => SymplecticTransfer.exists_norm_zpow ((Matrix.isUnit_iff_isUnit_det _).1 y.isUnit).ne_zero
  set N : ℤ := ∑ c ∈ T, |κ c.out| with hN
  have hNk : ∀ c ∈ T, κ c.out ≤ N := fun c hc => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun c => |κ (Quotient.out c)|) (fun _ _ => abs_nonneg _) hc)
  set P : ℂ[X] := ∑ c ∈ T, Polynomial.C (B c.out) * Polynomial.X ^ (N - κ c.out).toNat with hP
  have hBa : ∀ y, IsAlgebraic ℚ (B y) := fun y => (hfa _).mul (alg_Wf hΦa _ _)
  refine ⟨μ.real (U : Set (GLv (Fin n) v)), -N, P, ?_, fun i => ?_, fun s hs => ?_⟩
  · exact ENNReal.toReal_pos (hUo.measure_pos μ ⟨1, one_mem U⟩).ne' hUc.measure_lt_top.ne
  · rw [hP, Polynomial.finsetSum_coeff]
    refine alg_sum _ _ fun c _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · exact hBa _
    · exact isAlgebraic_zero
  have hH : ∀ u ∈ U, ∀ x : GLv (Fin n) v, (‖(x * u).val.det‖ : ℂ) ^ s = (‖x.val.det‖ : ℂ) ^ s := fun u hu x => by
    have : ‖u.val.det‖ = 1 := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hu.2).2
    rw [Units.val_mul, Matrix.det_mul, norm_mul, this, mul_one]
  obtain ⟨i1, e1⟩ := hT (fun y => (‖y.val.det‖ : ℂ) ^ s) hH
  have eg : gS f Φ (dg l) s Finset.univ = fun y => B y * (‖y.val.det‖ : ℂ) ^ s := rfl
  obtain ⟨i2, e2⟩ := tel μ hf.1.continuous hΦ l hs Finset.univ ∅ (Finset.disjoint_empty_left _) (by
    rw [Finset.empty_union, eg]; exact i1)
  refine ⟨i2, ?_⟩
  rw [Finset.card_univ, Fintype.card_fin, Finset.empty_union, eg] at e2
  have hZ : (SymplecticTransfer.qv v : ℂ) ^ (-s) ≠ 0 := left_ne_zero_of_mul_eq_one (cpow_q (v := v) s)
  have eP : P.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ∑ c ∈ T, B c.out * ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ (N - κ c.out) := by
    rw [hP, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← zpow_natCast,
      Int.toNat_of_nonneg (sub_nonneg.2 (hNk c hc))]
  rw [e2, e1, eP, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hκ c.out, det_cpow, mul_left_comm (((SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ (-N)), ← zpow_add₀ hZ]
  congr 2
  ring
end meas
end DedekindConjecture.TelescopingIntegrals
end
end
section
open NumberField Matrix MeasureTheory Polynomial Filter Topology
open scoped Classical
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer (dg diagonalGL_val diagonalGL_mul₂ diagonalGL_comm₂ det_diagonalGL₂ diagonalGL_inv₃)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.TelescopingIntegrals
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem red (hn : 0 < n) (γ : GLv (Fin n) v) (ξ : Fin n → Fv F v) (l : Fin n → Fv F v) (hl : Function.Injective l)
    (hc : γ.val.charpoly = ∏ i, (X - C (l i))) (hcyc : (cyc γ.val ξ).det ≠ 0) :
    ∃ (l' : Fin n → (Fv F v)ˣ) (b : GLv (Fin n) v), (Function.Injective fun i => (l' i).val) ∧
      b⁻¹ * dg l' * b = γ ∧ e1 F v n ᵥ* b.val = ξ := by
  have nz : ∀ i, l i ≠ 0 := fun i h => by
    have h0 : γ.val.charpoly.eval 0 = 0 := by
      rw [hc, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])
    rw [Matrix.eval_charpoly] at h0
    have hdet : γ.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 γ.isUnit).ne_zero
    simp [Matrix.det_neg, hdet] at h0
  set l' : Fin n → (Fv F v)ˣ := fun i => Units.mk0 _ (nz i) with hl'
  have il : Function.Injective fun i => (l' i).val := hl
  have sep : (dg l').val.charpoly.Separable := by
    rw [charpoly_diag₂]; exact (separable_prod_X_sub_C_iff).2 il
  have ce : γ.val.charpoly = (dg l').val.charpoly := by rw [charpoly_diag₂, hc]; rfl
  obtain ⟨c, hcj⟩ := isConj_iff.1 (((SimpleTraceFormula.conjugationProperFinitePlace_holds F v n hn).1 (dg l') sep).2.2.2 γ ce)
  set η : Fin n → Fv F v := ξ ᵥ* c.val with hη
  have row : ∀ i : ℕ, ξ ᵥ* γ.val ^ i = (η ᵥ* (dg l').val ^ i) ᵥ* (c⁻¹).val := fun i => by
    have : γ ^ i = c * dg l' ^ i * c⁻¹ := by rw [← hcj, conj_pow]
    have e : γ.val ^ i = c.val * (dg l').val ^ i * (c⁻¹).val := by
      rw [← Units.val_pow_eq_pow_val, this, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]
    rw [e, hη, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc]
  have cy : cyc γ.val ξ = cyc (dg l').val η * (c⁻¹).val := by
    refine Matrix.ext fun i j => ?_
    change (ξ ᵥ* γ.val ^ i.val) j = _
    rw [row]
    rfl
  have cd : (cyc (dg l').val η).det ≠ 0 := fun h => hcyc (by rw [cy, Matrix.det_mul, h, zero_mul])
  have nη : ∀ j, η j ≠ 0 := fun j h => cd (Matrix.det_eq_zero_of_column_eq_zero j fun i => by
    simp only [cyc, Matrix.of_apply, diagonalGL_val, Matrix.diagonal_pow, Matrix.vecMul_diagonal, h, zero_mul])
  refine ⟨l', dg (fun j => Units.mk0 _ (nη j)) * c⁻¹, il, ?_, ?_⟩
  · have e0 : (dg fun j => Units.mk0 _ (nη j))⁻¹ * dg l' * dg (fun j => Units.mk0 _ (nη j)) = dg l' := by
      rw [mul_assoc, diagonalGL_comm₂ l', inv_mul_cancel_left]
    calc _ = c * ((dg fun j => Units.mk0 _ (nη j))⁻¹ * dg l' * dg (fun j => Units.mk0 _ (nη j))) * c⁻¹ := by group
      _ = γ := by rw [e0, hcj]
  · rw [ones_vecMul_diag_mul]
    change η ᵥ* (c⁻¹).val = ξ
    rw [hη, Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
theorem Wf_empty (Φ : (Fin n → Fv F v) → ℂ) (y : GLv (Fin n) v) : AlternatingSubsetSum Φ ∅ y = Φ (e1 F v n ᵥ* y.val) := by
  have : eI v (∅ : Finset (Fin n)) = 1 := by funext j; simp [eI]
  simp [AlternatingSubsetSum, this]
theorem orbitalIntegrand_eq (f : GLv (Fin n) v → ℂ) (Φ : (Fin n → Fv F v) → ℂ) {γ b D : GLv (Fin n) v} {ξ : Fin n → Fv F v} {k : ℤ}
    (h1 : b⁻¹ * D * b = γ) (h2 : e1 F v n ᵥ* b.val = ξ) (hk : ‖b.val.det‖ = SymplecticTransfer.qv v ^ k) (s : ℂ) (x : GLv (Fin n) v) :
    oI f Φ γ ξ s x = ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ k * gS f Φ D s ∅ (b * x) := by
  have hZ : (SymplecticTransfer.qv v : ℂ) ^ (-s) ≠ 0 := left_ne_zero_of_mul_eq_one (cpow_q (v := v) s)
  have e1' : (b * x)⁻¹ * D * (b * x) = x⁻¹ * γ * x := by rw [← h1]; group
  have e2 : e1 F v n ᵥ* (b * x).val = ξ ᵥ* x.val := by
    rw [Units.val_mul, ← Matrix.vecMul_vecMul, h2]
  have e3 : (‖(b * x).val.det‖ : ℂ) ^ s = ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ (-k) * (‖x.val.det‖ : ℂ) ^ s := by
    rw [Units.val_mul, Matrix.det_mul, norm_mul, hk, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (zpow_pos (SymplecticTransfer.residueCard_pos₃ v) k).le (norm_nonneg _), det_cpow]
  unfold oI gS
  rw [Wf_empty, e1', e2, e3, _root_.zpow_neg]
  field_simp
end DedekindConjecture.TelescopingIntegrals
namespace DedekindConjecture
theorem locR : SplitOrbitalIntegralRationality := by
  intro F _ _ v n _ _ μ _ hn f Φ γ ξ hf hfa hΦ hΦa ⟨l, hl, hc⟩ hcyc
  obtain ⟨l', b, il, h1, h2⟩ := TelescopingIntegrals.red hn γ ξ l hl hc hcyc
  obtain ⟨c, j, P, hc0, hP, hm⟩ := TelescopingIntegrals.core μ hn l' il hf hfa hΦ hΦa
  obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow ((Matrix.isUnit_iff_isUnit_det _).1 b.isUnit).ne_zero
  refine ⟨c, k + j, P, hc0, hP, fun s hs => ?_⟩
  obtain ⟨i1, e1⟩ := hm s hs
  have hZ : (SymplecticTransfer.qv v : ℂ) ^ (-s) ≠ 0 := left_ne_zero_of_mul_eq_one (TelescopingIntegrals.cpow_q (v := v) s)
  have eq : oI f Φ γ ξ s = fun x => ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ k * TelescopingIntegrals.gS f Φ (SymplecticTransfer.dg l') s ∅ (b * x) :=
    funext (TelescopingIntegrals.orbitalIntegrand_eq f Φ h1 h2 hk s)
  rw [eq]
  refine ⟨(i1.comp_mul_left b).const_mul _, ?_⟩
  rw [integral_const_mul, integral_mul_left_eq_self (TelescopingIntegrals.gS f Φ (SymplecticTransfer.dg l') s ∅) b, zpow_add₀ hZ, mul_left_comm, e1]
  ring
end DedekindConjecture
end
end
section
open scoped Topology ENNReal ComplexConjugate Classical
open NumberField MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.SimpleSupercuspidalPlace
open SymplecticTransfer SimpleTraceFormula SimpleTraceFormula.SimpleSupercuspidal
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {r : ℝ} [V : Val (Fv F v) n r]
theorem I_of {a : GLv (Fin n) v} (h1 : a ∈ IntegralGLSubgroup v (Fin n)) (h2 : B r 0 a.val) : a ∈ I (Fv F v) n r := by
  obtain ⟨-, -, i1, -⟩ := iwahoriBruhat F v n (unif v) (norm_unif v)
  have iw : ∀ a ∈ AutomorphicRepresentationsGL.Iw v n, B r 0 a.val := fun a ha => B.mem_iwahoriOrder_of_norm (mem_integralGLSubgroup.1 ((i1 a).1 ha).1).1 ((i1 a).1 ha).2
  have ha : a ∈ AutomorphicRepresentationsGL.Iw v n := (i1 a).2 ⟨h1, fun _ _ h => h2.low h⟩
  exact ⟨h2, iw _ (inv_mem ha)⟩
theorem I_integralGLSubgroup {a : GLv (Fin n) v} (h : a ∈ I (Fv F v) n r) : a ∈ IntegralGLSubgroup v (Fin n) := mem_integralGLSubgroup.2 ⟨h.1.int, h.2.int⟩
theorem I_eq : I (Fv F v) n r = AutomorphicRepresentationsGL.Iw v n := by
  obtain ⟨-, -, i1, -⟩ := iwahoriBruhat F v n (unif v) (norm_unif v)
  ext a
  refine ⟨fun h => (i1 a).2 ⟨I_integralGLSubgroup h, fun _ _ l => h.1.low l⟩, fun h => I_of ((i1 a).1 h).1 ?_⟩
  exact B.mem_iwahoriOrder_of_norm (mem_integralGLSubgroup.1 ((i1 a).1 h).1).1 ((i1 a).1 h).2
theorem B_one_Sm : B r 1 (SuperdiagonalOnesMatrix n : M (Fv F v) n) := fun i j => by
  simp only [SuperdiagonalOnesMatrix, of_apply]
  split_ifs with e
  · rw [norm_one, show (j : ℤ) - i - 1 = 0 by omega, zpow_zero]
  · simpa using (zpow_pos (r0 (V := V)) _).le
theorem B_two_Rm_Pn (hn : 2 ≤ n) (l : Fin n → Fv F v) (hl : ∀ i, ‖l i - 1‖ < 1) : B r 2 (CompanionLastRowMatrix n (Pn l) : M (Fv F v) n) := fun i j => by
  simp only [CompanionLastRowMatrix, of_apply]
  split_ifs with e
  · rw [norm_neg]
    have h0 : (0 : ℝ) ≤ r ^ (-(n : ℤ)) := (zpow_pos (r0 (V := V)) _).le
    have h1 : r ^ (-(n : ℤ)) ≤ 1 := by rw [← zpow_zero r, rle (V := V)]; omega
    refine (coeff_le Finset.univ (fun i => l i - 1) h0 h1 (fun i => small (V := V) (hl i)) j).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, ← zpow_natCast, ← _root_.zpow_mul, rle (V := V)]
    have := j.2
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = j + m + 1 := ⟨n - j - 1, by omega⟩
    rw [show n - (j : ℕ) = m + 1 by omega]
    have h2 : (i : ℤ) = n - 1 := by omega
    have h3 : (n : ℤ) = j + m + 1 := by exact_mod_cast hm
    rw [h2]; push_cast
    have h4 : (2 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  · simpa using (zpow_pos (r0 (V := V)) _).le
def IsUnipotentCompanionForm (r : ℝ) (g : GLv (Fin n) v) : Prop := ∃ R : M (Fv F v) n, g.val = 1 + (SuperdiagonalOnesMatrix n + R) ∧ B r 2 R ∧
  ∀ i j : Fin n, (i : ℕ) + 1 ≠ n → R i j = 0
theorem ex_comp (hn : 2 ≤ n) {γ : GLv (Fin n) v} {ξ : Fin n → Fv F v} (hs : DedekindConjecture.Spl γ) (hd : (cyc γ.val ξ).det ≠ 0) :
    ∃ H : GLv (Fin n) v, H.val = cyc (γ.val - 1) ξ ∧ IsUnipotentCompanionForm r (H * γ * H⁻¹) ∧ ‖(H * γ * H⁻¹).val.det‖ = 1 := by
  obtain ⟨l, -, hl, hc⟩ := hs
  have h0 := det_cyc γ.val ξ hd
  let H : GLv (Fin n) v := GeneralLinearGroup.mkOfDetNeZero _ h0
  have hH : H.val = cyc (γ.val - 1) ξ := rfl
  have e2 : H.val * (H⁻¹).val = 1 := Units.mul_inv H
  have e1 := comp_form γ.val ξ l hc
  rw [← hH] at e1
  refine ⟨H, hH, ⟨CompanionLastRowMatrix n (Pn l), ?_, B_two_Rm_Pn hn l hl, fun i j e => by simp [CompanionLastRowMatrix, e]⟩, ?_⟩
  · simp only [Units.val_mul]
    calc H.val * γ.val * (H⁻¹).val = H.val * (γ.val - 1) * (H⁻¹).val + H.val * (H⁻¹).val := by noncomm_ring
      _ = 1 + (SuperdiagonalOnesMatrix n + CompanionLastRowMatrix n (Pn l)) := by rw [← e1, mul_assoc, e2, mul_one, add_comm]
  · have e3 : H.val.det * (H⁻¹).val.det = 1 := by rw [← det_mul, e2, det_one]
    simp only [Units.val_mul, det_mul]
    rw [mul_right_comm, e3, one_mul, det_eq_sign_charpoly_coeff, hc, coeff_zero_eq_eval_zero, eval_prod, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
    exact Finset.prod_eq_one fun i _ => by simpa using norm_eq_one_of_norm_sub_one_lt_one₁₀ (hl i)
theorem mem_J {g : GLv (Fin n) v} (hc : IsUnipotentCompanionForm r g) (hd : ‖g.val.det‖ = 1) : g ∈ J (Fv F v) n r := by
  obtain ⟨R, e, hR, -⟩ := hc
  have hC : B r 1 (SuperdiagonalOnesMatrix n + R) := B_one_Sm.add (hR.mono (by omega))
  have h0 : B r 0 g.val := by rw [e]; exact B.one.add (hC.mono (by omega))
  exact ⟨I_of (mem_integralGL_iff_norm_det.2 ⟨h0.int, hd⟩) h0, 1, by simp, by simpa [e] using hC⟩
theorem filtration_pow {m : ℤ} {a : M (Fv F v) n} (h : B r m a) (j : ℕ) : B r (m * j) (a ^ j) := by
  induction j with
  | zero => simpa using B.one
  | succ j ih => rw [pow_succ]; convert ih.mul h using 1; push_cast; ring
theorem companion_pow_row_zero (hn : 0 < n) {R : M (Fv F v) n} (hR : ∀ i j : Fin n, (i : ℕ) + 1 ≠ n → R i j = 0) (i : ℕ) (hi : i < n) (j : Fin n) :
    ((SuperdiagonalOnesMatrix n + R : M (Fv F v) n) ^ i) ⟨0, hn⟩ j = if (j : ℕ) = i then 1 else 0 := by
  induction i generalizing j with
  | zero => simp [one_apply, Fin.ext_iff, eq_comm]
  | succ i ih =>
    rw [pow_succ, mul_apply, Finset.sum_eq_single ⟨i, by omega⟩]
    · rw [ih (by omega), if_pos rfl, one_mul, Matrix.add_apply, hR _ _ (by simp; omega), add_zero]; simp [SuperdiagonalOnesMatrix]
    · intro b _ hb
      rw [ih (by omega) b, if_neg fun c => hb (Fin.ext c), zero_mul]
    · simp
theorem row_eq (hn : 0 < n) {R K Y : M (Fv F v) n} (hR : ∀ i j : Fin n, (i : ℕ) + 1 ≠ n → R i j = 0)
    (h : K * Y = (SuperdiagonalOnesMatrix n + R) * K) (i j : Fin n) : K i j = (K * Y ^ (i : ℕ)) ⟨0, hn⟩ j := by
  rw [(show SemiconjBy K Y (SuperdiagonalOnesMatrix n + R) from h).pow_right i |>.eq, mul_apply,
    Finset.sum_eq_single i]
  · rw [companion_pow_row_zero hn hR _ i.2, if_pos rfl, one_mul]
  · intro b _ hb; rw [companion_pow_row_zero hn hR _ i.2, if_neg fun c => hb (Fin.ext c), zero_mul]
  · simp
theorem k_conj (g k : GLv (Fin n) v) : k.val * ((k⁻¹ * g * k).val - 1) = (g.val - 1) * k.val := by
  simp only [Units.val_mul, mul_sub, sub_mul, mul_one, one_mul]
  rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
theorem int_k (hn : 0 < n) {g k : GLv (Fin n) v} (hc : IsUnipotentCompanionForm r g) (hK : k⁻¹ * g * k ∈ IntegralGLSubgroup v (Fin n))
    (h0 : ∀ j, ‖k.val ⟨0, hn⟩ j‖ ≤ 1) : IsIntegralMatrix₃ v k.val := by
  obtain ⟨R, e, hR, hz⟩ := hc
  have hk := k_conj g k
  rw [e, add_sub_cancel_left] at hk
  have hY : IsIntegralMatrix₃ v ((k⁻¹ * g * k).val - 1) := fun i j =>
    norm_sub_le_of_le_local ((mem_integralGLSubgroup.1 hK).1 i j) (IsIntegralMatrix₃.one (v := v) i j)
  have hP : ∀ i : ℕ, IsIntegralMatrix₃ v (((k⁻¹ * g * k).val - 1) ^ i) := fun i => by
    induction i with
    | zero => simpa using IsIntegralMatrix₃.one (v := v)
    | succ i ih => rw [pow_succ]; exact ih.mul hY
  intro i j
  rw [row_eq hn hz hk i j, mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun l _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (h0 l) (norm_nonneg _) (hP _ l j)
end DedekindConjecture.SimpleSupercuspidalPlace
end
end
section
open scoped Topology ENNReal ComplexConjugate Classical
open NumberField MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.SimpleSupercuspidalPlace
open SymplecticTransfer SimpleTraceFormula SimpleTraceFormula.SimpleSupercuspidal
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {r : ℝ} [V : Val (Fv F v) n r]
theorem supp {g k : GLv (Fin n) v} (hc : IsUnipotentCompanionForm r g) (hk : k ∈ IntegralGLSubgroup v (Fin n)) (ha : k⁻¹ * g * k ∈ J (Fv F v) n r) :
    k ∈ I (Fv F v) n r := by
  have hn := V.hn
  obtain ⟨R, e, hR, hz⟩ := hc
  obtain ⟨-, s, hs, hN⟩ := ha
  have hkc := k_conj g k
  rw [e, add_sub_cancel_left] at hkc
  generalize hY : (k⁻¹ * g * k).val - 1 = Y at hkc
  have eN : (k⁻¹ * g * k).val - s • 1 = Y - (s - 1) • 1 := by rw [← hY, sub_smul, one_smul]; abel
  rw [eN] at hN
  generalize hu : s - 1 = u at hN
  have hu1 : ‖u‖ ≤ 1 := by rw [← hu]; exact norm_sub_le_of_le_local hs.le norm_one.le
  have hY0 : B r 0 Y := by
    have := (hN.mono (m' := 0) (by omega)).add (B.one.iwahoriFiltration_smul_of_norm_le_one hu1)
    simpa using this
  have hC : B r 1 (SuperdiagonalOnesMatrix n + R) := B_one_Sm.add (hR.mono (by omega))
  have hp : ∀ j : ℕ, B r 1 (Y ^ j - (u ^ j) • 1) := fun j => by
    induction j with
    | zero => simpa using B.zero
    | succ j ih =>
      have := (ih.mul' hY0 (e := 1) (by omega)).add (hN.iwahoriFiltration_smul_of_norm_le_one (c := u ^ j) (by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu1))
      convert this using 1
      simp only [pow_succ, sub_mul, smul_sub, smul_smul, smul_mul_assoc, one_mul, mul_smul_comm]
      abel
  have hCn := filtration_pow hC n
  have e3 : Y ^ n = (k⁻¹).val * (SuperdiagonalOnesMatrix n + R) ^ n * k.val := by
    rw [mul_assoc, ← ((show SemiconjBy k.val Y (SuperdiagonalOnesMatrix n + R) from hkc).pow_right n).eq, ← mul_assoc, Units.inv_mul, one_mul]
  have e4 : ‖(Y ^ n) ⟨0, hn⟩ ⟨0, hn⟩‖ < 1 := by
    have h1 : ∀ i j, ‖((SuperdiagonalOnesMatrix n + R : M (Fv F v) n) ^ n) i j‖ ≤ r ^ (-1 : ℤ) := fun i j =>
      (hCn i j).trans ((rle (V := V)).2 (by have := i.2; have := j.2; omega))
    rw [e3]
    refine (nmul (nmul (mem_integralGLSubgroup.1 hk).2 h1) (mem_integralGLSubgroup.1 hk).1 _ _).trans_lt ?_
    simpa using (rlt (V := V) (x := -1) (y := 0)).2 (by simp)
  have e5 : ‖u ^ n‖ < 1 := by
    have h2 := (hp n).dlt ⟨0, hn⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h2
    rw [show u ^ n = (Y ^ n) ⟨0, hn⟩ ⟨0, hn⟩ + -((Y ^ n) ⟨0, hn⟩ ⟨0, hn⟩ - u ^ n) by ring]
    exact norm_add_lt_of_lt_local e4 (by rwa [norm_neg])
  have e6 : ‖u‖ < 1 := by
    by_contra c
    rw [norm_pow, le_antisymm hu1 (not_lt.1 c), one_pow] at e5
    exact lt_irrefl _ e5
  have hY1 : B r 1 Y := by
    have := hN.add (B.smul (m := 1) (small1 (V := V) e6) B.one (by simp))
    simpa using this
  refine I_of hk fun i j => ?_
  rw [row_eq hn hz hkc i j, mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_pos (r0 (V := V)) _).le fun l _ => ?_
  rw [norm_mul]
  refine (mul_le_mul ((mem_integralGLSubgroup.1 hk).1 _ _) (filtration_pow hY1 i l j) (norm_nonneg _) zero_le_one).trans ?_
  rw [one_mul, rle (V := V)]
  have := l.2
  omega
theorem conj_J {g k : GLv (Fin n) v} (hc : IsUnipotentCompanionForm r g) (hd : ‖g.val.det‖ = 1) (hk : k ∈ I (Fv F v) n r) :
    k⁻¹ * g * k ∈ J (Fv F v) n r := by
  simpa using conj_mem_iwahoriUnits (d := 0) (x := k⁻¹) hk.2 (by simpa using hk.1) (mem_J hc hd)
variable (hn : 2 ≤ n)
include hn
def ia (i : Fin (n - 1)) : Fin n := ⟨i, by have := i.2; omega⟩
def ib (i : Fin (n - 1)) : Fin n := ⟨i + 1, by have := i.2; omega⟩
variable (D : Dat (Fv F v) n r)
theorem sig (i : Fin (n - 1)) : D.σ (ia hn i) = ib hn i :=
  Fin.ext (by rw [D.hσ]; simp only [ia, ib]; exact Nat.mod_eq_of_lt (by have := i.2; omega))
theorem gam (i : Fin (n - 1)) : ‖D.γ (ia hn i)‖ = 1 := by
  rw [D.hγ, sig]
  simp only [ia, ib]
  rw [show (((i : ℕ) + 1 : ℕ) : ℤ) - (i : ℕ) - 1 = 0 by push_cast; ring, zpow_zero]
theorem datum_gamma_ne_zero (i : Fin (n - 1)) : D.γ (ia hn i) ≠ 0 := norm_ne_zero_iff.1 (by rw [gam]; exact one_ne_zero)
theorem shiftMatrix_eq_sum_elementary : (SuperdiagonalOnesMatrix n : M (Fv F v) n) = ∑ i : Fin (n - 1), D.X (ia hn i) (D.γ (ia hn i))⁻¹ := by
  have e : ∀ i, D.X (ia hn i) (D.γ (ia hn i))⁻¹ = single (ia hn i) (ib hn i) 1 := fun i => by
    rw [Dat.X, sig, inv_mul_cancel₀ (datum_gamma_ne_zero hn D i)]
  simp only [e]
  refine Matrix.ext fun p q => ?_
  rw [Matrix.sum_apply]
  simp only [SuperdiagonalOnesMatrix, of_apply, single_apply]
  by_cases hq : (q : ℕ) = p + 1
  · rw [if_pos hq, Finset.sum_eq_single (⟨p, by have := q.2; omega⟩ : Fin (n - 1))]
    · rw [if_pos ⟨Fin.ext rfl, Fin.ext hq.symm⟩]
    · intro b _ hb
      rw [if_neg fun c => hb (Fin.ext (show (b : ℕ) = p from congrArg Fin.val c.1))]
    · simp
  · rw [if_neg hq]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg fun c => hq ?_]
    have h1 := congrArg Fin.val c.1
    have h2 := congrArg Fin.val c.2
    simp only [ia, ib] at h1 h2
    omega
omit hn in
theorem L_sum {ι : Type} (s : Finset ι) (f : ι → M (Fv F v) n) : D.L (∑ i ∈ s, f i) = ∏ i ∈ s, D.L (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using D.L_two B.zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, D.L_add, ih]
theorem chi_val {g k : GLv (Fin n) v} (hc : IsUnipotentCompanionForm r g) (hk : k ∈ I (Fv F v) n r) : D.χ (k⁻¹ * g * k) =
    ∏ i : Fin (n - 1), D.ψ ((k⁻¹).val (ia hn i) (ia hn i) * (D.γ (ia hn i))⁻¹ * k.val (ib hn i) (ib hn i)) := by
  obtain ⟨R, e, hR, hz⟩ := hc
  have e1 : (k⁻¹ * g * k).val - 1 = (k⁻¹).val * SuperdiagonalOnesMatrix n * k.val + (k⁻¹).val * R * k.val := by
    simp only [Units.val_mul, e, mul_add, add_mul, mul_one]
    rw [Units.inv_mul]; abel
  have h2 : B r 2 ((k⁻¹).val * R * k.val) := (hk.2.mul hR).mul' hk.1 (by omega)
  have hB : B r 1 ((k⁻¹ * g * k).val - 1) := by
    rw [e1]; exact ((hk.2.mul B_one_Sm).mul' hk.1 (by omega)).add (h2.mono (by omega))
  rw [D.chi_one hB, e1, D.L_add, D.L_two h2, mul_one, shiftMatrix_eq_sum_elementary hn D, Finset.mul_sum, Finset.sum_mul, L_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [D.LF hk.2 hk.1 (ia hn i) (by rw [norm_inv, gam, inv_one]), sig]
end DedekindConjecture.SimpleSupercuspidalPlace
end
end
section
open scoped Topology ENNReal ComplexConjugate Classical
open NumberField MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.SimpleSupercuspidalPlace
open SymplecticTransfer SimpleTraceFormula SimpleTraceFormula.SimpleSupercuspidal
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {r : ℝ} [V : Val (Fv F v) n r]
def dd (c : Fin (n - 1) → (Fv F v)ˣ) (j : Fin n) : (Fv F v)ˣ := ∏ m : Fin (n - 1), if (m : ℕ) < j then c m else 1
theorem diagEntry_succ_eq_mul (hn : 2 ≤ n) (c : Fin (n - 1) → (Fv F v)ˣ) (i : Fin (n - 1)) : dd c (ib hn i) = dd c (ia hn i) * c i := by
  have e : ∀ m : Fin (n - 1), (if (m : ℕ) < ib hn i then c m else 1) =
      (if (m : ℕ) < ia hn i then c m else 1) * (if m = i then c m else 1) := fun m => by
    have a1 : ((ib hn i : Fin n) : ℕ) = i + 1 := rfl
    have a2 : ((ia hn i : Fin n) : ℕ) = i := rfl
    rw [a1, a2]
    by_cases h1 : (m : ℕ) < i
    · rw [if_pos (show (m : ℕ) < i + 1 by omega), if_pos h1, if_neg (fun c => by rw [c] at h1; exact lt_irrefl _ h1), mul_one]
    · by_cases h2 : m = i
      · rw [if_pos (show (m : ℕ) < i + 1 by rw [h2]; omega), if_neg h1, if_pos h2, one_mul]
      · have h3 : (m : ℕ) ≠ i := fun c => h2 (Fin.ext c)
        rw [if_neg (show ¬ (m : ℕ) < i + 1 by omega), if_neg h1, if_neg h2, one_mul]
  simp only [dd, e, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
theorem norm_dd_eq_one {c : Fin (n - 1) → (Fv F v)ˣ} (hc : ∀ m, ‖(c m).val‖ = 1) (j : Fin n) : ‖(dd c j).val‖ = 1 := by
  simp only [dd, Units.coe_prod, norm_prod]
  refine Finset.prod_eq_one fun m _ => ?_
  split_ifs <;> simp [hc]
def dl (c : Fin (n - 1) → (Fv F v)ˣ) : GLv (Fin n) v := dg (dd c)
theorem dl_mem_I_of_norm_eq_one {c : Fin (n - 1) → (Fv F v)ˣ} (hc : ∀ m, ‖(c m).val‖ = 1) : dl c ∈ I (Fv F v) n r :=
  ⟨B.diag fun i => by simp [norm_dd_eq_one hc], B.diag fun i => by
    have := norm_dd_eq_one hc i
    simp [this]⟩
theorem diagElement_mul_apply_diag (c : Fin (n - 1) → (Fv F v)ˣ) (k : GLv (Fin n) v) (p : Fin n) :
    (dl c * k).val p p = (dd c p).val * k.val p p := by
  rw [Units.val_mul, show (dl c).val = diagonal _ from rfl, diagonal_mul]
theorem inv_diagElement_mul_apply_diag (c : Fin (n - 1) → (Fv F v)ˣ) (k : GLv (Fin n) v) (p : Fin n) :
    ((dl c * k)⁻¹).val p p = (k⁻¹).val p p * ((dd c p)⁻¹).val := by
  rw [_root_.mul_inv_rev, Units.val_mul, show ((dl c)⁻¹).val = diagonal _ from rfl, mul_diagonal]
variable (hn : 2 ≤ n) (D : Dat (Fv F v) n r)
def yk (k : GLv (Fin n) v) (i : Fin (n - 1)) : Fv F v :=
  (k⁻¹).val (ia hn i) (ia hn i) * (D.γ (ia hn i))⁻¹ * k.val (ib hn i) (ib hn i)
theorem norm_yk_eq_one {k : GLv (Fin n) v} (hk : k ∈ I (Fv F v) n r) (i : Fin (n - 1)) : ‖yk hn D k i‖ = 1 := by
  rw [yk, norm_mul, norm_mul, norm_inv, gam, (dunit hk.2 hk.1 (Units.inv_mul k) _).1,
    (dunit hk.1 hk.2 (Units.mul_inv k) _).1]
  simp
theorem character_conj_diagElement_eq_prod {g k : GLv (Fin n) v} (hc : IsUnipotentCompanionForm r g) (hk : k ∈ I (Fv F v) n r) {c : Fin (n - 1) → (Fv F v)ˣ}
    (hcn : ∀ m, ‖(c m).val‖ = 1) : D.χ ((dl c * k)⁻¹ * g * (dl c * k)) = ∏ i, D.ψ ((c i).val * yk hn D k i) := by
  rw [chi_val hn D hc (mul_mem (dl_mem_I_of_norm_eq_one hcn) hk)]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  rw [diagElement_mul_apply_diag, inv_diagElement_mul_apply_diag, diagEntry_succ_eq_mul, yk, Units.val_mul]
  have h := Units.inv_mul (dd c (ia hn i))
  generalize (dd c (ia hn i)).val = a at h ⊢
  generalize ((dd c (ia hn i))⁻¹).val = a' at h ⊢
  linear_combination ((k⁻¹).val (ia hn i) (ia hn i) * (D.γ (ia hn i))⁻¹ * (c i).val * k.val (ib hn i) (ib hn i)) * h
theorem sum_c {U : Finset (Fv F v)ˣ} (hU : ∀ y : Fv F v, ‖y‖ = 1 → ∑ u ∈ U, D.ψ (u.val * y) = -1)
    {y : Fin (n - 1) → Fv F v} (hy : ∀ i, ‖y i‖ = 1) :
    ∑ c ∈ Fintype.piFinset (fun _ : Fin (n - 1) => U), ∏ i, D.ψ ((c i).val * y i) = (-1) ^ (n - 1) := by
  rw [← Finset.prod_univ_sum (fun _ => U) (fun i u => D.ψ (u.val * y i))]
  simp [hU _ (hy _)]
variable [MeasurableSpace (GLv (Fin n) v)] [LG (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ]
def ConjugationAverage (t : SimpleSupercuspidalType v n) (g : GLv (Fin n) v) : ℂ :=
  ∫ k, (IntegralGLSubgroup v (Fin n) : Set (GLv (Fin n) v)).indicator (fun k => t.f 0 (k⁻¹ * g * k)) k ∂μ
omit hn in
theorem conjugationAverage_conj (t : SimpleSupercuspidalType v n) {δ : GLv (Fin n) v} (hδ : δ ∈ IntegralGLSubgroup v (Fin n)) (g : GLv (Fin n) v) :
    ConjugationAverage μ t (δ⁻¹ * g * δ) = ConjugationAverage μ t g := by
  unfold ConjugationAverage
  rw [← integral_mul_left_eq_self (μ := μ) (fun k => (IntegralGLSubgroup v (Fin n) : Set (GLv (Fin n) v)).indicator
    (fun k => t.f 0 (k⁻¹ * g * k)) k) δ]
  congr 1
  funext k
  by_cases hk : k ∈ IntegralGLSubgroup v (Fin n)
  · rw [Set.indicator_of_mem (show k ∈ (IntegralGLSubgroup v (Fin n) : Set _) from hk),
      Set.indicator_of_mem (show δ * k ∈ (IntegralGLSubgroup v (Fin n) : Set _) from mul_mem hδ hk)]
    congr 1; group
  · have : δ * k ∉ IntegralGLSubgroup v (Fin n) := fun h => hk (by simpa using mul_mem (inv_mem hδ) h)
    rw [Set.indicator_of_notMem (show k ∉ (IntegralGLSubgroup v (Fin n) : Set _) from hk),
      Set.indicator_of_notMem (show δ * k ∉ (IntegralGLSubgroup v (Fin n) : Set _) from this)]
omit hn in
theorem integrable_indicator_conj (t : SimpleSupercuspidalType v n) (g : GLv (Fin n) v) :
    Integrable ((IntegralGLSubgroup v (Fin n) : Set (GLv (Fin n) v)).indicator (fun k => t.f 0 (k⁻¹ * g * k))) μ := by
  refine (integrable_indicator_iff integralGLSubgroup_compact.measurableSet).2
    (ContinuousOn.integrableOn_compact integralGLSubgroup_compact (Continuous.continuousOn ?_))
  have h : Continuous (t.f 0) := (SimpleSupercuspidal.NormalisedCharacterType.testFunction_locallyConstant_compactSupport t.ty 0).1.continuous
  exact h.comp ((continuous_inv.mul continuous_const).mul continuous_id)
omit hn in
theorem f_eq {t : SimpleSupercuspidalType v n} (hJ : t.J = J (Fv F v) n r) (hχ : t.χ = D.χ) (x : GLv (Fin n) v) :
    t.f 0 x = if x ∈ J (Fv F v) n r then conj (D.χ x) else 0 := by
  simp [SimpleSupercuspidalType.f, hJ, hχ]
theorem I_real : μ.real (I (Fv F v) n r : Set (GLv (Fin n) v)) ≠ 0 := by
  obtain ⟨h1, h2, -, -⟩ := iwahoriBruhat F v n (unif v) (norm_unif v)
  rw [I_eq (V := V)]
  exact (ENNReal.toReal_pos (h1.measure_pos μ ⟨1, one_mem _⟩).ne' h2.measure_lt_top.ne).ne'
include hn in
theorem conjugationAverage_ne_zero {t : SimpleSupercuspidalType v n} (hJ : t.J = J (Fv F v) n r) (hχ : t.χ = D.χ) {g : GLv (Fin n) v} (hc : IsUnipotentCompanionForm r g)
    (hd : ‖g.val.det‖ = 1) : ConjugationAverage μ t g ≠ 0 := by
  obtain ⟨U, hU1, hU2⟩ := exists_units_characterSum_eq_neg_one D hn
  have hcn : ∀ c ∈ Fintype.piFinset (fun _ : Fin (n - 1) => U), ∀ m, ‖(c m).val‖ = 1 := fun c hc m =>
    hU1 _ (Fintype.mem_piFinset.1 hc m)
  have e0 : ∀ (c : Fin (n - 1) → (Fv F v)ˣ) (k : GLv (Fin n) v), k⁻¹ * ((dl c)⁻¹ * g * dl c) * k = (dl c * k)⁻¹ * g * (dl c * k) :=
    fun c k => by group
  have pt : ∀ k, ∑ c ∈ Fintype.piFinset (fun _ : Fin (n - 1) => U), (IntegralGLSubgroup v (Fin n) : Set (GLv (Fin n) v)).indicator
      (fun k => t.f 0 (k⁻¹ * ((dl c)⁻¹ * g * dl c) * k)) k =
      (I (Fv F v) n r : Set (GLv (Fin n) v)).indicator (fun _ => (-1 : ℂ) ^ (n - 1)) k := fun k => by
    by_cases hk : k ∈ IntegralGLSubgroup v (Fin n)
    · simp only [Set.indicator_of_mem (show k ∈ (IntegralGLSubgroup v (Fin n) : Set _) from hk), e0]
      by_cases hI : k ∈ I (Fv F v) n r
      · rw [Set.indicator_of_mem (show k ∈ (I (Fv F v) n r : Set _) from hI)]
        have : ∀ c ∈ Fintype.piFinset (fun _ : Fin (n - 1) => U), t.f 0 ((dl c * k)⁻¹ * g * (dl c * k)) =
            conj (∏ i, D.ψ ((c i).val * yk hn D k i)) := fun c h => by
          rw [f_eq D hJ hχ, if_pos (conj_J hc hd (mul_mem (dl_mem_I_of_norm_eq_one (hcn c h)) hI)), character_conj_diagElement_eq_prod hn D hc hI (hcn c h)]
        rw [Finset.sum_congr rfl this, ← map_sum, sum_c D hU2 (norm_yk_eq_one hn D hI)]
        simp
      · rw [Set.indicator_of_notMem (show k ∉ (I (Fv F v) n r : Set _) from hI)]
        refine Finset.sum_eq_zero fun c h => ?_
        rw [f_eq D hJ hχ, if_neg fun hh => hI ?_]
        have hd' : dl c ∈ I (Fv F v) n r := dl_mem_I_of_norm_eq_one (hcn c h)
        have h1 := supp hc (mul_mem (I_integralGLSubgroup hd') hk) hh
        simpa using mul_mem (inv_mem hd') h1
    · have h1 : k ∉ (I (Fv F v) n r : Set _) := fun h => hk (I_integralGLSubgroup h)
      simp only [Set.indicator_of_notMem (show k ∉ (IntegralGLSubgroup v (Fin n) : Set _) from hk), Set.indicator_of_notMem h1,
        Finset.sum_const_zero]
  have s1 : ∑ c ∈ Fintype.piFinset (fun _ : Fin (n - 1) => U), ConjugationAverage μ t ((dl c)⁻¹ * g * dl c) =
      (μ.real (I (Fv F v) n r : Set (GLv (Fin n) v)) : ℂ) * (-1) ^ (n - 1) := by
    unfold ConjugationAverage
    rw [← integral_finsetSum _ fun c _ => integrable_indicator_conj μ t _]
    simp only [pt]
    obtain ⟨h1, -, -, -⟩ := iwahoriBruhat F v n (unif v) (norm_unif v)
    rw [integral_indicator_const _ (by rw [I_eq (V := V)]; exact h1.measurableSet), Complex.real_smul]
  rw [Finset.sum_congr rfl fun c h => conjugationAverage_conj μ t (I_integralGLSubgroup (dl_mem_I_of_norm_eq_one (V := V) (hcn c h))) g, Finset.sum_const, nsmul_eq_mul] at s1
  intro h0
  rw [h0, mul_zero] at s1
  have := (mul_eq_zero.1 s1.symm).resolve_right (pow_ne_zero _ (by norm_num))
  exact I_real μ (Complex.ofReal_eq_zero.1 this)
end DedekindConjecture.SimpleSupercuspidalPlace
end
end
section
open scoped Topology ENNReal ComplexConjugate Classical
open NumberField MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.SimpleSupercuspidalPlace
open SymplecticTransfer SimpleTraceFormula SimpleTraceFormula.SimpleSupercuspidal
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {r : ℝ} [V : Val (Fv F v) n r]
theorem vec_tr (hn0 : 0 < n) {H γ : GLv (Fin n) v} {ξ : Fin n → Fv F v} (hH : H.val = cyc (γ.val - 1) ξ)
    (k : GLv (Fin n) v) : ξ ᵥ* (H⁻¹ * k).val = k.val ⟨0, hn0⟩ := by
  have e : H.val * (H⁻¹ * k).val = k.val := by rw [Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
  have e0 : H.val ⟨0, hn0⟩ = ξ := by
    rw [hH]
    change ξ ᵥ* (γ.val - 1) ^ 0 = ξ
    simp
  funext j
  conv_rhs => rw [← e, mul_apply]
  simp only [e0]
  rfl
theorem oI_inv_mul_eq_det_norm_mul (hn0 : 0 < n) {H γ : GLv (Fin n) v} {ξ : Fin n → Fv F v} (hH : H.val = cyc (γ.val - 1) ξ)
    (f : GLv (Fin n) v → ℂ) (Φ : (Fin n → Fv F v) → ℂ) (s : ℂ) (k : GLv (Fin n) v) :
    oI f Φ γ ξ s (H⁻¹ * k) = ((‖H.val.det‖⁻¹ : ℝ) : ℂ) ^ s *
      (f (k⁻¹ * (H * γ * H⁻¹) * k) * Φ (k.val ⟨0, hn0⟩) * ((‖k.val.det‖ : ℝ) : ℂ) ^ s) := by
  unfold oI
  have e1 : (H⁻¹ * k)⁻¹ * γ * (H⁻¹ * k) = k⁻¹ * (H * γ * H⁻¹) * k := by group
  have e2 : ‖(H⁻¹).val.det‖ = ‖H.val.det‖⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← norm_mul, ← det_mul, Units.inv_mul, det_one, norm_one]
  rw [e1, vec_tr hn0 hH, Units.val_mul, det_mul, norm_mul, e2, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by positivity) (norm_nonneg _)]
  ring
theorem cpow_lim (a : ℂ) {d : ℝ} (h0 : 0 < d) (h1 : d < 1) :
    Tendsto (fun s : ℝ => a * (d : ℂ) ^ (s : ℂ)) atTop (𝓝 0) := by
  have e : ∀ s : ℝ, (d : ℂ) ^ (s : ℂ) = ((d ^ s : ℝ) : ℂ) := fun s => (Complex.ofReal_cpow h0.le s).symm
  simp only [e]
  have := tendsto_rpow_atTop_of_base_lt_one d (by linarith) h1
  have h2 := ((Complex.continuous_ofReal.tendsto 0).comp this).const_mul a
  simpa using h2
theorem cpow_le {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1) {s : ℝ} (hs : 1 ≤ s) : ‖(d : ℂ) ^ (s : ℂ)‖ ≤ ‖(d : ℂ) ^ (1 : ℂ)‖ := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos h0, Complex.norm_cpow_eq_rpow_re_of_pos h0]
  simpa using Real.rpow_le_rpow_of_exponent_ge h0 h1 hs
theorem det_pos (k : GLv (Fin n) v) : 0 < ‖k.val.det‖ := norm_pos_iff.2 fun c => by
  have := congrArg det (Units.mul_inv k)
  rw [det_mul, c, zero_mul, det_one] at this
  exact zero_ne_one this
variable [MeasurableSpace (GLv (Fin n) v)] [LG (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ]
variable (hn : 2 ≤ n) (D : Dat (Fv F v) n r)
include hn in
theorem core {t : SimpleSupercuspidalType v n} (hJ : t.J = J (Fv F v) n r) (hχ : t.χ = D.χ)
    {γ : GLv (Fin n) v} {ξ : Fin n → Fv F v} (hs : DedekindConjecture.Spl γ) (hd : (cyc γ.val ξ).det ≠ 0)
    (hI : ∀ s : ℂ, 0 < s.re → Integrable (oI (t.f 0) (integralVectorIndicator n v) γ ξ s) μ) :
    ∃ s : ℂ, 0 < s.re ∧ ∫ x, oI (t.f 0) (integralVectorIndicator n v) γ ξ s x ∂μ ≠ 0 := by
  have hn0 : 0 < n := by omega
  obtain ⟨H, hH, hc, hdet⟩ := ex_comp (r := r) hn hs hd
  by_contra hne
  push Not at hne
  generalize hg : H * γ * H⁻¹ = g at hc hdet
  let Ψ : GLv (Fin n) v → ℂ := fun k => t.f 0 (k⁻¹ * g * k) * integralVectorIndicator n v (k.val ⟨0, hn0⟩)
  let G : ℂ → GLv (Fin n) v → ℂ := fun s k => Ψ k * ((‖k.val.det‖ : ℝ) : ℂ) ^ s
  have hA : (0 : ℝ) < ‖H.val.det‖⁻¹ := inv_pos.2 (det_pos H)
  have cs : ∀ s : ℂ, ((‖H.val.det‖⁻¹ : ℝ) : ℂ) ^ s ≠ 0 := fun s => by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun c => (Complex.ofReal_ne_zero.2 hA.ne') c.1
  have tr : ∀ s k, oI (t.f 0) (integralVectorIndicator n v) γ ξ s (H⁻¹ * k) = ((‖H.val.det‖⁻¹ : ℝ) : ℂ) ^ s * G s k := fun s k => by
    rw [oI_inv_mul_eq_det_norm_mul hn0 hH, hg]
  have Gint : ∀ s : ℂ, 0 < s.re → Integrable (G s) μ := fun s h => by
    have := ((hI s h).comp_mul_left H⁻¹).const_mul (((‖H.val.det‖⁻¹ : ℝ) : ℂ) ^ s)⁻¹
    refine this.congr (ae_of_all _ fun k => ?_)
    simp only [tr]
    rw [inv_mul_cancel_left₀ (cs s)]
  have Gz : ∀ s : ℂ, 0 < s.re → ∫ k, G s k ∂μ = 0 := fun s h => by
    have := hne s h
    rw [← integral_mul_left_eq_self _ H⁻¹] at this
    simp only [tr] at this
    rw [integral_const_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (cs s)
  have hf : ∀ x, t.f 0 x ≠ 0 → x ∈ J (Fv F v) n r := fun x h => by
    by_contra c
    exact h (by rw [f_eq D hJ hχ, if_neg c])
  have hΦ : ∀ x, integralVectorIndicator n v x ≠ 0 → ‖x‖ ≤ 1 := fun x h => by
    by_contra c
    exact h (by simp [integralVectorIndicator, c])
  have hsup : ∀ k, Ψ k ≠ 0 → IsIntegralMatrix₃ v k.val ∧ integralVectorIndicator n v (k.val ⟨0, hn0⟩) = 1 := fun k h => by
    have h1 := hf _ (left_ne_zero_of_mul h)
    have h2 := hΦ _ (right_ne_zero_of_mul h)
    refine ⟨int_k hn0 hc (I_integralGLSubgroup h1.1) fun j => (norm_le_pi_norm _ j).trans h2, by simp [integralVectorIndicator, h2]⟩
  have hKΦ : ∀ k ∈ IntegralGLSubgroup v (Fin n), integralVectorIndicator n v (k.val ⟨0, hn0⟩) = 1 := fun k h => by
    have : ‖k.val ⟨0, hn0⟩‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (mem_integralGLSubgroup.1 h).1 _ j
    simp [integralVectorIndicator, this]
  let L : GLv (Fin n) v → ℂ := (IntegralGLSubgroup v (Fin n) : Set (GLv (Fin n) v)).indicator fun k => t.f 0 (k⁻¹ * g * k)
  have lim : ∀ k, Tendsto (fun s : ℝ => G s k) atTop (𝓝 (L k)) := fun k => by
    by_cases h : Ψ k = 0
    · have : L k = 0 := by
        by_cases hk : k ∈ IntegralGLSubgroup v (Fin n)
        · simp only [L, Set.indicator_of_mem (show k ∈ (IntegralGLSubgroup v (Fin n) : Set _) from hk)]
          simpa [Ψ, hKΦ k hk] using h
        · simp only [L, Set.indicator_of_notMem (show k ∉ (IntegralGLSubgroup v (Fin n) : Set _) from hk)]
      simp only [G, h, zero_mul, this]
      exact tendsto_const_nhds
    · obtain ⟨h1, h2⟩ := hsup k h
      rcases h1.det.lt_or_eq with h3 | h3
      · have : L k = 0 := by
          have hk : k ∉ IntegralGLSubgroup v (Fin n) := fun c => h3.ne (norm_det_integralGLSubgroup c)
          simp only [L, Set.indicator_of_notMem (show k ∉ (IntegralGLSubgroup v (Fin n) : Set _) from hk)]
        rw [this]
        exact cpow_lim _ (det_pos k) h3
      · have hk : k ∈ IntegralGLSubgroup v (Fin n) := mem_integralGL_iff_norm_det.2 ⟨h1, h3⟩
        have : L k = Ψ k := by
          simp only [L, Set.indicator_of_mem (show k ∈ (IntegralGLSubgroup v (Fin n) : Set _) from hk), Ψ, h2, mul_one]
        rw [this]
        simp only [G, h3, Complex.ofReal_one, Complex.one_cpow, mul_one]
        exact tendsto_const_nhds
  have T := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop) (F := fun s : ℝ => G s) (f := L)
    (fun k => ‖G 1 k‖)
    ((eventually_gt_atTop (0 : ℝ)).mono fun s h => (Gint s (by simpa using h)).aestronglyMeasurable)
    ((eventually_ge_atTop (1 : ℝ)).mono fun s h => ae_of_all _ fun k => by
      by_cases h0 : Ψ k = 0
      · simp [G, h0]
      · simp only [G, norm_mul]
        exact mul_le_mul_of_nonneg_left (cpow_le (det_pos k) (hsup k h0).1.det h) (norm_nonneg _))
    (Gint 1 (by simp)).norm (ae_of_all _ lim)
  have Z : ∫ k, L k ∂μ = 0 := by
    refine tendsto_nhds_unique T ?_
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s h => (Gz s (by simpa using h)).symm)
  exact conjugationAverage_ne_zero hn D μ hJ hχ hc hdet Z
end DedekindConjecture.SimpleSupercuspidalPlace
end
end
section
open scoped Topology ENNReal ComplexConjugate Classical
open NumberField MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (SimpleSupercuspidalType LG IsTwoSidedHaarMeasure)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
def LocalLowestTermTypeFirst : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ), 2 ≤ n → ∃ t : SimpleSupercuspidalType v n,
  (∀ x, IsAlgebraic ℚ (t.f 0 x)) ∧ ∀ [MeasurableSpace (GLv (Fin n) v)] [LG (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v))
    [IsTwoSidedHaarMeasure μ] (γ : GLv (Fin n) v) (ξ : Fin n → Fv F v), Spl γ → (cyc γ.val ξ).det ≠ 0 →
    (∀ s : ℂ, 0 < s.re → Integrable (oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) γ ξ s) μ) →
    ∃ s : ℂ, 0 < s.re ∧ ∫ x, oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) γ ξ s x ∂μ ≠ 0
theorem localLowestTermTypeFirst_holds : LocalLowestTermTypeFirst := by
  intro F _ _ v n hn
  have hn0 : 0 < n := by omega
  obtain ⟨r, V, hq⟩ := SimpleSupercuspidalPlace.setup (F := F) (v := v) hn0
  obtain ⟨D⟩ := SimpleTraceFormula.SimpleSupercuspidal.ex_dat (SimpleSupercuspidalPlace.unif_r V hq)
  obtain ⟨t, hJ, hχ⟩ := SimpleSupercuspidalPlace.ex_t hn0 hq D
  exact ⟨t, SimpleSupercuspidalPlace.alg_f D t hχ, fun μ _ γ ξ hs hd hI => SimpleSupercuspidalPlace.core μ hn D hJ hχ hs hd hI⟩
theorem localLowestTerm_holds : LocalLowestTerm := by
  intro F _ _ v n _ _ μ _ hn0 hn
  obtain ⟨t, h1, h2⟩ := localLowestTermTypeFirst_holds F v n hn
  exact ⟨t, h1, fun γ ξ hs hd hI => h2 μ γ ξ hs hd hI⟩
namespace SimpleSupercuspidalPlace
theorem root_alg {P : ℂ[X]} (h0 : P ≠ 0) (hP : ∀ i, IsAlgebraic ℚ (P.coeff i)) {z : ℂ} (hz : P.eval z = 0) :
    IsAlgebraic ℚ z := by
  have hl : P ∈ lifts (algebraMap (algebraicClosure ℚ ℂ) ℂ) := (lifts_iff_coeff_lifts _).2 fun i =>
    ⟨⟨P.coeff i, mem_algebraicClosure_iff.2 (hP i)⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := (mem_lifts _).1 hl
  have Q0 : Q ≠ 0 := by
    rintro rfl
    exact h0 (by simpa using hQ.symm)
  have hA : IsAlgebraic (algebraicClosure ℚ ℂ) z := ⟨Q, Q0, by rw [aeval_def, ← eval_map, hQ, hz]⟩
  haveI : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ) := ⟨fun x =>
    IntermediateField.isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 x.2)⟩
  exact hA.restrictScalars ℚ
end SimpleSupercuspidalPlace
theorem locP (hR : SplitOrbitalIntegralRationality) : LocalCuspidalFunctionPlace := by
  intro F _ _ v n hn
  obtain ⟨t, h1, h2⟩ := localLowestTermTypeFirst_holds F v n hn
  refine ⟨t, ?_⟩
  intro _ _ μ _ γ ξ hs hd
  have halg : ∀ x, IsAlgebraic ℚ (SymplecticTransfer.integralVectorIndicator n v x) := fun x => by
    simp only [SymplecticTransfer.integralVectorIndicator]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  obtain ⟨l, hl1, -, hl2⟩ := id hs
  obtain ⟨c, j, P, hc, hP, h⟩ := hR F v n μ (by omega) (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) γ ξ (SimpleTraceFormula.SimpleSupercuspidal.NormalisedCharacterType.testFunction_locallyConstant_compactSupport t.ty 0) h1
    SymplecticTransfer.integralIndicator_mem_schwartzBruhat halg ⟨l, hl1, hl2⟩ hd
  have hI : ∀ s : ℂ, 0 < s.re → Integrable (oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) γ ξ s) μ := fun s h' => (h s h').1
  have q1 : (1 : ℝ) < SymplecticTransfer.qv v := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hz0 : ∀ s : ℂ, (SymplecticTransfer.qv v : ℂ) ^ (-s) ≠ 0 := fun s => by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun c => q0 c.1
  have hz1 : ∀ s : ℂ, 0 < s.re → 1 - (SymplecticTransfer.qv v : ℂ) ^ (-s) ≠ 0 := fun s h' e => by
    have e1 : (SymplecticTransfer.qv v : ℂ) ^ (-s) = 1 := (sub_eq_zero.1 e).symm
    have e2 := Complex.norm_cpow_eq_rpow_re_of_pos (x := SymplecticTransfer.qv v) (by linarith) (-s)
    rw [e1, norm_one] at e2
    have := Real.rpow_lt_one_of_one_lt_of_neg q1 (show (-s).re < 0 by simpa using h')
    linarith
  have key : ∀ s : ℂ, 0 < s.re → ∫ x, oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) γ ξ s x ∂μ =
      c * ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ j * P.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) / (1 - (SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ n := fun s h' =>
    eq_div_of_mul_eq (pow_ne_zero _ (hz1 s h')) (by rw [mul_comm]; exact (h s h').2)
  refine ⟨hI, ?_, ?_⟩
  · refine DifferentiableOn.congr (fun s h' => DifferentiableAt.differentiableWithinAt ?_) key
    have dz : DifferentiableAt ℂ (fun s : ℂ => (SymplecticTransfer.qv v : ℂ) ^ (-s)) s := differentiableAt_id.neg.const_cpow (Or.inl q0)
    have d1 := ((differentiableAt_const (c : ℂ)).mul (dz.zpow (m := j) (Or.inl (hz0 s)))).mul
      (DifferentiableAt.comp s (P.differentiable.differentiableAt) dz)
    exact d1.div (((differentiableAt_const 1).sub dz).pow n) (pow_ne_zero _ (hz1 s h'))
  · intro s h' ht h0
    have P0 : P ≠ 0 := by
      rintro rfl
      obtain ⟨s', a, b⟩ := h2 μ γ ξ hs hd hI
      exact b (by rw [key s' a]; simp)
    have e := (h s h').2
    rw [h0, mul_zero] at e
    have c0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    have e' : P.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = 0 :=
      (mul_eq_zero.1 e.symm).resolve_left (mul_ne_zero c0 (zpow_ne_zero _ (hz0 s)))
    exact ht (SimpleSupercuspidalPlace.root_alg P0 hP e')
end DedekindConjecture
end
end
