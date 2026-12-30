import Gln.ArtinConjecture.GaloisFields.Statements.Periods.ProductMeasureFubini
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.GeneralLinear
noncomputable section
namespace ArtinSoluble.X.A12.Loc.Inert
open MeasureTheory Filter Topology
open scoped ENNReal

theorem integral_map {X Y : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure X) [SFinite μ] {π : X → Y} (c : Continuous π) (f : Y → ℂ) : ∫ y, f y ∂μ.map π = ∫ x, f (π x) ∂μ := by
  by_cases h : AEStronglyMeasurable f (μ.map π); exact MeasureTheory.integral_map c.aemeasurable h
  rw [integral_non_aestronglyMeasurable h, integral_non_aestronglyMeasurable]
  rintro ⟨g, mg, e⟩
  obtain ⟨T, ae, mT, e⟩ := Eventually.exists_measurable_mem e
  have := mT.standardBorel
  have m := ((c.measurable.comp (measurable_subtype_coe (p := (· ∈ T)))).measurable_comp_iff_restrict (g := f)).1 (by
    rw [show f ∘ π ∘ Subtype.val = fun x : T => g x from funext fun x => e x x.2]; exact mg.measurable.comp measurable_subtype_coe)
  obtain ⟨k, mk, e⟩ := StronglyMeasurable.exists_eq_measurable_comp (f := Subtype.val) m.stronglyMeasurable
  refine h ⟨k, mk, (absolutelyContinuous_toFinite μ).map c.measurable (by_contra fun n => ?_)⟩
  obtain ⟨K, le, cK, lt⟩ := mT.exists_isCompact_diff_lt (measure_ne_top μ.toFinite _) n
  refine lt.not_ge ((measure_mono (t := (π '' K)ᶜ) (Set.compl_subset_compl.2 ?_)).trans ?_)
  · rintro _ ⟨x, m, rfl⟩; exact congrFun e ⟨_, ⟨x, le m⟩, rfl⟩
  rw [Measure.map_apply c.measurable (cK.image c).measurableSet.compl]
  exact measure_mono_ae ((toFinite_absolutelyContinuous μ).ae_le (mem_of_superset ae fun x m n => ⟨m, fun k => n ⟨x, k, rfl⟩⟩))

variable {K : Type} [NormedField K] (σ : K →+* K) {m : ℕ}
local notation "𝐌" => Matrix (Fin (m + 1)) (Fin (m + 1)) K
local notation "𝐆" => GL (Fin (m + 1)) K

def pi (y : 𝐆) : 𝐌 := (y⁻¹).1 * y.1.map σ
def act (y : 𝐆) (s : 𝐌) : 𝐌 := y.1⁻¹ * s * y.1.map σ
def fix (m : ℕ) : Subgroup (GL (Fin (m + 1)) K) := (Matrix.GeneralLinearGroup.map σ).eqLocus (.id _)

def Nrm [MeasurableSpace (Matrix (Fin (m + 1)) (Fin (m + 1)) K)] (P : Measure 𝐌) : Prop :=
  (P ≠ 0 ∧ IsFiniteMeasureOnCompacts P ∧ (∀ᵐ s ∂P, s * s.map σ = 1) ∧ ∀ y, P.map (act σ y) = P) ∧ P {s | s * s.map σ = 1 ∧ ∀ i j, ‖s i j‖ ≤ 1} = 1

variable {σ}

theorem act_act (x y : 𝐆) (s) : act σ y (act σ x s) = act σ (x * y) s := by simp [act, Matrix.mul_inv_rev, mul_assoc]
theorem act_one (s : 𝐌) : act σ 1 s = s := by simp [act]
theorem act_pi (x y : 𝐆) : act σ y (pi σ x) = pi σ (x * y) := by simp [act, pi, mul_assoc]

theorem pi_eq {x y : 𝐆} : pi σ y = pi σ x ↔ y * x⁻¹ ∈ fix σ m := by
  show (y⁻¹ * y.map σ).1 = (x⁻¹ * x.map σ).1 ↔ (y * x⁻¹).map σ = y * x⁻¹
  rw [Units.val_inj, map_mul, map_inv, mul_inv_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul, mul_assoc]

theorem pi_mul (t : fix σ m) (y : 𝐆) : pi σ (t.1 * y) = pi σ y := pi_eq.2 (by simp)

theorem pi_scalar (u : Kˣ) (y : 𝐆) : pi σ (Matrix.GeneralLinearGroup.scalar _ u * y) = (σ u / u) • pi σ y := by
  rw [pi, Units.inv_mul_eq_iff_eq_mul, pi, Matrix.mul_smul, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]
  ext; simp [← mul_assoc]

theorem pi_on (inv : ∀ z, σ (σ z) = z) (y : 𝐆) : pi σ y * (pi σ y).map σ = 1 := by
  have : (y.map σ).map σ = y := by ext; exact inv _
  exact congrArg Units.val (show y⁻¹ * y.map σ * (y⁻¹ * y.map σ).map σ = 1 by simp [this])

local instance instPolishSpaceMatrixFinHAddNatOfNat [ProperSpace K] : PolishSpace 𝐌 := inferInstanceAs (PolishSpace (Fin (m + 1) → Fin (m + 1) → K))
local instance instLocallyCompactSpaceMatrixFinHAddNatOfNat [ProperSpace K] : LocallyCompactSpace 𝐌 := inferInstanceAs (LocallyCompactSpace (Fin (m + 1) → Fin (m + 1) → K))
local instance instPolishSpaceGeneralLinearGroupFinHAddNatOfNat [ProperSpace K] : PolishSpace 𝐆 :=
  have := (MulOpposite.opHomeomorph (M := 𝐌)).symm.isClosedEmbedding.polishSpace
  Units.isClosedEmbedding_embedProduct.polishSpace

open Matrix in
theorem char_one {F : Type} [Field F] [CharZero F] (χ : GL (Fin (m + 1)) F →* NNReal) (h : ∀ z, (∀ y, z * y = y * z) → χ z = 1) (y) : χ y = 1 := by
  let D : (Fin (m + 1) → Fˣ) →* GL (Fin (m + 1)) F := (Units.map (diagonalRingHom (Fin (m + 1)) F).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom
  have hD : ∀ d, (D d).1 = diagonal fun i => (d i).1 := fun _ => rfl
  have ne := fun y => ((Group.isUnit y).map χ).ne_zero
  have cj : ∀ p a b, p * a = b * p → χ a = χ b := fun p a b e => mul_left_cancel₀ (ne p) (by rw [← χ.map_mul, e, χ.map_mul, mul_comm])
  have dia : ∀ d, χ (D d) = 1 := fun d => by
    have a : ∀ j, χ (D d) = χ (D fun i => d (i + j)) := fun j => cj (.mkOfDetNeZero ((Equiv.addRight j).permMatrix F) (by simp)) _ _ (by
      ext a b; by_cases e : a + j = b <;> simp [hD, e])
    have b : ∏ j, (fun i => d (i + j)) = fun _ => ∏ j, d j := funext fun i => by rw [Finset.prod_apply]; exact Equiv.prod_comp (Equiv.addLeft i) d
    have := map_prod (χ.comp D) (fun j i => d (i + j)) .univ
    simp only [MonoidHom.comp_apply, ← a, b, Fin.prod_const] at this
    exact (pow_eq_one_iff_of_nonneg (by positivity) m.succ_ne_zero).1 (this.symm.trans (h _ fun y => by ext; simp [hD, mul_comm]))
  refine diagonal_transvection_induction_of_det_ne_zero (fun A => ∀ y : GL (Fin (m + 1)) F, y.1 = A → χ y = 1) y.1 y.det_ne_zero ?_ ?_ ?_ y rfl
  · intro d n y e
    rw [det_diagonal, Finset.prod_ne_zero_iff] at n
    rw [show y = D fun i => .mk0 (d i) (n i (Finset.mem_univ i)) from Units.ext e, dia]
  · intro ⟨i, j, n, c⟩ y e
    refine (mul_eq_left₀ (ne y)).1 ((χ.map_mul y y).symm.trans (cj (D (Pi.mulSingle i (.mk0 2 two_ne_zero))) _ _ (Units.ext ?_)).symm)
    simp only [Units.val_mul, e, TransvectionStruct.toMatrix_mk, transvection_mul_transvection_same _ _ n, hD]
    simp only [transvection, mul_add, add_mul, mul_one, one_mul, add_right_inj]
    ext a b; simp only [diagonal_mul, mul_diagonal, single_apply]; split_ifs with k
    · obtain ⟨rfl, rfl⟩ := k; simp [n.symm, two_mul]
    · simp
  · intro A B a b p q y e
    rw [show y = GeneralLinearGroup.mkOfDetNeZero A a * .mkOfDetNeZero B b from Units.ext e, χ.map_mul, p _ rfl, q _ rfl, one_mul]

theorem unimod {G F : Type} [Field F] [CharZero F] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (f : GL (Fin (m + 1)) F →* G) (s : Function.Surjective f) :
    μ.IsMulRightInvariant ∧ μ.IsInvInvariant := by
  have : μ.IsMulRightInvariant := ⟨s.forall.2 fun y => by
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul, show Measure.modularCharacterFun (f y) = 1 from
      char_one (Measure.modularCharacter.comp f) (fun z h => ?_) y, one_smul]
    have e : ∀ x, x * f z = f z * x := s.forall.2 fun x => by rw [← map_mul, ← h, map_mul]
    exact (Measure.modularCharacterFun_eq_haarScalarFactor μ (f z)).trans (by simp [e, map_mul_left_eq_self])⟩
  exact ⟨this, SymplecticTransfer.haar_inv_of_right μ⟩

variable (c : Continuous σ) (inv : ∀ z, σ (σ z) = z) (δ : ∃ d ≠ 0, σ d = -d)
include c

theorem cont_pi : Continuous (pi σ (m := m)) := Units.continuous_coe_inv.mul (Units.continuous_val.matrix_map c)

theorem cont_act : Continuous fun p : 𝐆 × 𝐌 => act σ p.1 p.2 := by
  simp only [act, ← Matrix.coe_units_inv]
  exact (Units.continuous_coe_inv.fst'.mul continuous_snd).mul (Units.continuous_val.matrix_map c).fst'

theorem closed_fix : IsClosed (fix σ m : Set 𝐆) := isClosed_eq (Continuous.units_map _ (continuous_id.matrix_map c)) continuous_id

include inv

theorem norm_le (u : K) : ‖σ u / u‖ ≤ 1 := not_lt.1 fun l => l.not_gt <| tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 <| by
  simpa [Function.comp_def, inv] using (c.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((norm_inv (σ u / u)).trans_lt (inv_lt_one_of_one_lt₀ l)))

variable [CharZero K]
include δ

theorem h90 (s : 𝐌) : ∃ y : 𝐆, ∀ U ∈ 𝓝 y, ∀ᶠ t in 𝓝 s, t * t.map σ = 1 → ∃ x ∈ U, pi σ x = t := by
  obtain ⟨l, y, e⟩ : ∃ l : K, IsUnit (σ l • (1 : 𝐌) + l • s.map σ) := by
    obtain ⟨d, d0, hd⟩ := δ
    have ne : ∀ n : ℕ, n + d ≠ 0 := fun n e => d0 (by have := congrArg σ e; simp only [map_add, map_natCast, hd, map_zero] at this; linear_combination (e - this) / 2)
    obtain ⟨_, ⟨n, rfl⟩, h⟩ := (Set.infinite_range_of_injective (f := fun n : ℕ => (d - n) / (n + d)) fun a b e => Nat.cast_injective (R := K)
      (mul_left_cancel₀ d0 (by linear_combination -((div_eq_div_iff (ne a) (ne b)).1 e) / 2))).exists_notMem_finite (s.map σ).finite_spectrum
    refine ⟨n + d, ?_⟩
    convert ((spectrum.notMem_iff.1 h).smul (Units.mk0 _ (ne n))).neg using 1
    simp only [Units.smul_mk0, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, mul_div_cancel₀ _ (ne n), map_add, map_natCast, hd]; module
  have co : Continuous fun t : 𝐌 => σ l • (1 : 𝐌) + l • t.map σ := continuous_const.add ((continuous_id.matrix_map c).const_smul l)
  have em : IsEmbedding (Units.val : 𝐆 → 𝐌) := Units.isEmbedding_val_mk' (f := Inv.inv) (fun A u => (continuousAt_matrix_inv A (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (A.isUnit_iff_isUnit_det.1 u).ne_zero)).continuousWithinAt) (by simp)
  refine ⟨y, fun U h => ?_⟩
  rw [em.nhds_eq_comap, e] at h
  obtain ⟨V, h, le⟩ := h
  filter_upwards [co.tendsto s h, (co.matrix_det.tendsto s).eventually_ne ((Matrix.isUnit_iff_isUnit_det _).1 ⟨y, e⟩).ne_zero] with t a b h
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ b, le a, (Units.inv_mul_eq_iff_eq_mul _).2 ?_⟩
  show (σ l • (1 : 𝐌) + l • t.map σ).map σ = (σ l • 1 + l • t.map σ) * t
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_eq_one_comm.1 h, one_mul]
  ext i j; by_cases e : i = j <;> simp [e, inv, add_comm]

variable [ProperSpace K] [MeasurableSpace (Matrix (Fin (m + 1)) (Fin (m + 1)) K)] [BorelSpace (Matrix (Fin (m + 1)) (Fin (m + 1)) K)]
  [MeasurableSpace (GL (Fin (m + 1)) K)] [BorelSpace (GL (Fin (m + 1)) K)]

theorem unique (P R : Measure 𝐌) [SigmaFinite P] [SigmaFinite R] (ac : P ≪ R) (hP : ∀ y, P.map (act σ y) = P) (hR : ∀ y, R.map (act σ y) = R)
    (hS : ∀ᵐ s ∂ R, s * s.map σ = 1) : ∃ k : ℝ≥0∞, P = k • R := by
  have md := P.measurable_rnDeriv R
  have ca := fun y : 𝐆 => (cont_act c).comp (Continuous.prodMk_right y)
  have h : ∀ᵐ y : 𝐆 ∂ Measure.haar, ∀ᵐ s ∂ R, P.rnDeriv R (act σ y s) = P.rnDeriv R s := .of_forall fun y => by
    have : MeasurableEmbedding (act σ y) := (Homeomorph.mk ⟨act σ y, act σ y⁻¹, fun _ => by simp [act_act, act_one], fun _ => by simp [act_act, act_one]⟩
      (ca y) (ca y⁻¹)).measurableEmbedding
    have := this.rnDeriv_map P R
    rwa [hP, hR] at this
  refine ⟨essSup (fun y : 𝐆 => P.rnDeriv R (pi σ y)) .haar, (P.withDensity_rnDeriv_eq R ac).symm.trans ((withDensity_congr_ae ?_).trans (withDensity_const _))⟩
  rw [Measure.ae_ae_comm (p := fun y s => P.rnDeriv R (act σ y s) = P.rnDeriv R s)
    (by exact measurableSet_eq_fun (md.comp (cont_act c).measurable) (md.comp measurable_snd))] at h
  filter_upwards [h, hS] with s h hS
  obtain ⟨x, -, rfl⟩ := ((h90 c inv δ s).choose_spec _ univ_mem).self_of_nhds hS
  simp only [act_pi] at h
  exact ((essSup_congr_ae ((eventually_mul_left_iff _ x (p := fun y => P.rnDeriv R (pi σ y) = P.rnDeriv R (pi σ x))).1 h)).trans (essSup_const _ (NeZero.ne _))).symm

theorem exists_cut [IsUltrametricDist K] (hw : ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut) (μ : Measure 𝐆) [μ.IsHaarMeasure] : ∃ β : 𝐆 → ℝ, Continuous β ∧ (∀ y, 0 ≤ β y) ∧
    (∃ ν : Measure (fix σ m), SFinite ν ∧ ∀ y, ∫⁻ t, .ofReal (β (t.1 * y)) ∂ν = 1 ∧ ∫⁻ t, .ofReal (β (t.1⁻¹ * y)) ∂ν = 1) ∧
    (∀ C, IsCompact C → ∃ C', IsCompact C' ∧ ∀ y, β y ≠ 0 → pi σ y ∈ C → y ∈ C') ∧ (∃ P : Measure 𝐌, Nrm σ P) ∧
    ∀ P : Measure 𝐌, Nrm σ P → ∃ κ : ℂ, ∀ f : 𝐌 → ℂ, ∫ y, β y * f (pi σ y) ∂μ = κ * ∫ s, f s ∂P := by
  have : LocallyCompactSpace (fix σ m) := (closed_fix c).locallyCompactSpace
  have : SecondCountableTopology (fix σ m) := IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨ν, _⟩ : ∃ ν : Measure (fix σ m), ν.IsHaarMeasure := ⟨.haar, inferInstance⟩
  have := (unimod μ (.id _) fun y => ⟨y, rfl⟩).1
  have := (unimod ν ((Matrix.GeneralLinearGroup.map (σ.eqLocusField (.id K)).subtype).codRestrict (fix σ m) fun y => Units.ext (Matrix.ext fun i j => (y.1 i j).2))
    fun t => ⟨.mkOfDetNeZero (.of fun i j => ⟨t.1.1 i j, congrArg (fun y : 𝐆 => y.1 i j) t.2⟩) ((map_ne_zero (Subfield.subtype _)).1 (by
      rw [RingHom.map_det]; exact t.1.det_ne_zero)), Subtype.ext (Units.ext rfl)⟩).2
  obtain ⟨β, cβ, β0, mean, cp, weil, -⟩ := hw 𝐆 (fix σ m) μ ν (closed_fix c) ‹_› ‹_› this
  have pr : ∀ C, IsCompact C → ∃ C', IsCompact C' ∧ ∀ y, β y ≠ 0 → pi σ y ∈ C → y ∈ C' := fun C h => by
    refine h.induction_on ⟨∅, isCompact_empty, fun _ _ => id⟩ (fun _ _ le ⟨C, a, b⟩ => ⟨C, a, fun y n m => b y n (le m)⟩)
      (fun _ _ ⟨_, a, b⟩ ⟨_, a', b'⟩ => ⟨_, a.union a', fun y n => Or.imp (b y n) (b' y n)⟩) fun s _ => ?_
    obtain ⟨y, h⟩ := h90 c inv δ s
    obtain ⟨U, a, b⟩ := exists_compact_mem_nhds y
    exact ⟨_, nhdsWithin_le_nhds (h U b), _, cp U a, fun y n h => let ⟨x, m, e⟩ := h (pi_on inv y); subset_closure ⟨n, ⟨_, pi_eq.1 e.symm⟩, x, m, by simp⟩⟩
  refine ⟨β, cβ, β0, ⟨ν, inferInstance, fun y => ⟨mean y, (lintegral_inv_eq_self fun t : fix σ m => .ofReal (β (t.1 * y))).trans (mean y)⟩⟩, pr, ?_⟩
  have cπ := cont_pi (m := m) c
  have mβ := cβ.measurable.ennreal_ofReal
  have ma : ∀ y : 𝐆, Measurable (act σ y) := fun y => ((cont_act c).comp (Continuous.prodMk_right y)).measurable
  obtain ⟨R, hR⟩ : ∃ R, R = (μ.withDensity fun y => .ofReal (β y)).map (pi σ) := ⟨_, rfl⟩
  have int : ∀ f, Measurable f → ∫⁻ s, f s ∂ R = ∫⁻ y, .ofReal (β y) * f (pi σ y) ∂μ := fun f h => by
    rw [hR, lintegral_map h cπ.measurable]; exact lintegral_withDensity_eq_lintegral_mul _ mβ (h.comp cπ.measurable)
  have iv : ∀ x, R.map (act σ x) = R := fun x => Measure.ext_of_lintegral _ fun f h => by
    rw [lintegral_map h (ma x), int f h, int (fun s => f (act σ x s)) (h.comp (ma x)), ← lintegral_mul_right_eq_self _ x⁻¹]
    simp only [act_pi, inv_mul_cancel_right]
    refine (weil _ (by fun_prop)).trans (lintegral_congr fun y => ?_)
    simp only [pi_mul, mul_assoc]
    rw [lintegral_mul_const _ (by fun_prop), mean, one_mul]
  have hS : ∀ᵐ s ∂ R, s * s.map σ = 1 := hR ▸ (ae_map_iff cπ.aemeasurable
    (isClosed_eq (continuous_id.mul (continuous_id.matrix_map c)) continuous_const).measurableSet).2 (.of_forall (pi_on inv))
  have : IsFiniteMeasureOnCompacts R := ⟨fun C h => by
    obtain ⟨C', a, b⟩ := pr C h
    have := IsLocallyFiniteMeasure.withDensity_ofReal (μ := μ) cβ
    rw [hR, Measure.map_apply cπ.measurable h.measurableSet]
    exact (measure_mono_ae ((ae_withDensity_iff mβ).2 (.of_forall fun y n => b y fun e => n (by simp [e])))).trans_lt a.measure_lt_top⟩
  refine ⟨?_, fun P ⟨⟨_, _, on', iv'⟩, one⟩ => ?_⟩
  · let O : Set 𝐌 := (Metric.closedBall (0 : K) 1).matrix
    have op : IsOpen O := (IsUltrametricDist.isOpen_closedBall (0 : K) one_ne_zero).matrix
    have n0 : R O ≠ 0 := by
      obtain ⟨t, n⟩ : ∃ t : fix σ m, ENNReal.ofReal (β (t * 1)) ≠ 0 := not_forall.1 fun h => by have := mean 1; simp only [h] at this; simp at this
      rw [hR, Measure.map_apply cπ.measurable op.measurableSet, Ne, withDensity_apply_eq_zero mβ]
      refine ((isOpen_ne.preimage (ENNReal.continuous_ofReal.comp cβ)).inter (op.preimage cπ)).measure_ne_zero μ ⟨t * 1, n, fun i j => ?_⟩
      rw [pi_mul]; by_cases e : i = j <;> simp [pi, e]
    have one : ((R O)⁻¹ • R) {s | s * s.map σ = 1 ∧ ∀ i j, ‖s i j‖ ≤ 1} = 1 := by
      refine Eq.trans (congrArg ((R O)⁻¹ * ·) (measure_congr (eventuallyEq_set.2 (hS.mono fun s h => ?_))))
        (ENNReal.inv_mul_cancel n0 (isCompact_closedBall (0 : K) 1).matrix.measure_ne_top)
      simp [h, O, Set.mem_matrix]
    exact ⟨_, ⟨fun e => by simp [e] at one, .smul R (ENNReal.inv_ne_top.2 n0), Measure.ae_smul_measure hS _, fun y => by rw [Measure.map_smul, iv]
                                                                                                                         all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim | (apply MeasureTheory.MemLp.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim))⟩, one⟩
  have sum : ∀ y, (R + P).map (act σ y) = R + P := fun y => by rw [Measure.map_add _ _ (ma y), iv, iv']
  obtain ⟨a, ea⟩ := unique c inv δ R _ (.add_right .rfl _) iv sum (ae_add_measure_iff.2 ⟨hS, on'⟩)
  obtain ⟨b, eb⟩ := unique c inv δ P _ (.add_right' .rfl _) iv' sum (ae_add_measure_iff.2 ⟨hS, on'⟩)
  generalize R + P = T at ea eb
  obtain ⟨d, e⟩ : ∃ d, b * d = 1 := by rw [eb] at one; exact ⟨_, one⟩
  refine ⟨(a * d).toReal, fun f => ?_⟩
  rw [← Complex.real_smul, ← integral_smul_measure, eb, smul_smul, mul_assoc, mul_comm d, e, mul_one, ← ea, hR, integral_map _ cπ,
    integral_withDensity_eq_integral_toReal_smul mβ (by simp)]
  simp [β0]

end ArtinSoluble.X.A12.Loc.Inert
