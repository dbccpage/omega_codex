import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.Folding
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerGauge.CompactTranslation
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EntryBoundsBallVolumes

variable {x : LocalCorrespondence.LF}

instance borelK : BorelSpace x.K := ⟨rfl⟩

def EB {α β : Type*} (M : Matrix α β x.K) (R : ℝ) : Prop := ∀ i j, ‖M i j‖ ≤ R

theorem EB.mono {α β : Type*} {M : Matrix α β x.K} {R R' : ℝ} (h : EB M R) (hR : R ≤ R') : EB M R' :=
  fun i j => (h i j).trans hR

theorem EB.mul {α β γ : Type*} [Fintype β] {A : Matrix α β x.K} {B : Matrix β γ x.K} {R R' : ℝ}
    (hA : EB A R) (hB : EB B R') (h0 : 0 ≤ R) (h0' : 0 ≤ R') : EB (A * B) (R * R') := fun i j => by
  rw [Matrix.mul_apply]
  refine SymplecticTransfer.norm_sum_le_of_le_local _ _ (mul_nonneg h0 h0') fun a _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hA i a) (hB a j) (norm_nonneg _) h0

theorem EB.of_cpt {α : Type*} [Fintype α] {S : Set (Matrix α α x.K)} (h : IsCompact S) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ M ∈ S, EB M R := by
  obtain ⟨B, hB⟩ := h.exists_bound_of_continuousOn
    (f := fun M : Matrix α α x.K => ∑ i, ∑ j, ‖M i j‖) (by fun_prop)
  refine ⟨max B 1, le_max_right _ _, fun M hM i j => le_trans ?_ (le_max_left _ _)⟩
  refine le_trans ?_ ((Real.le_norm_self _).trans (hB M hM))
  refine le_trans ?_ (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg (M a b)) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun b => ‖M i b‖) (fun b _ => norm_nonneg _) (Finset.mem_univ j)

variable {n : ℕ}

def BoundedWithBoundedInverseSet (x : LocalCorrespondence.LF) (n : ℕ) (R : ℝ) : Set (Matrix (Fin n) (Fin n) x.K) :=
  {s | EB s R ∧ ∃ t, EB t R ∧ s * t = 1}

theorem isCompact_entryBoundedSet (R : ℝ) : IsCompact (BoundedWithBoundedInverseSet x n R) := by
  let box : Set (Matrix (Fin n) (Fin n) x.K) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : x.K) R
  have hb : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hc : IsClosed {p : Matrix (Fin n) (Fin n) x.K × Matrix (Fin n) (Fin n) x.K | p.1 * p.2 = 1} :=
    isClosed_eq (continuous_fst.matrix_mul continuous_snd) continuous_const
  have h := ((hb.prod hb).inter_right hc).image continuous_fst
  convert h using 1
  ext s
  have mem : ∀ M : Matrix (Fin n) (Fin n) x.K, M ∈ box ↔ EB M R := fun M => by
    exact ⟨fun h i j => mem_closedBall_zero_iff.1 (h i trivial j trivial), fun h i _ j _ => mem_closedBall_zero_iff.2 (h i j)⟩
  constructor
  · rintro ⟨h1, t, h2, h3⟩
    exact ⟨(s, t), ⟨⟨(mem s).2 h1, (mem t).2 h2⟩, h3⟩, rfl⟩
  · rintro ⟨⟨s', t⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨(mem _).1 h1, t, (mem _).1 h2, h3⟩

theorem exists_bound_on_entryBoundedSet {V : Set (Matrix (Fin n) (Fin n) x.K)} (hV : V ∈ 𝓝 1) (f : Matrix (Fin n) (Fin n) x.K → ℂ)
    (hf : ∀ s g₁ g₂, g₁ ∈ V → g₂ ∈ V → IsUnit g₁.det → IsUnit g₂.det → f (g₁⁻¹ * s * g₂) = f s)
    (R : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ BoundedWithBoundedInverseSet x n R, ‖f s‖ ≤ B := by
  have hc : ContinuousOn f (BoundedWithBoundedInverseSet x n R) := fun s₀ hs => by
    obtain ⟨-, t, -, ht⟩ := hs
    have ht' : t * s₀ = 1 := mul_eq_one_comm.1 ht
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ∀ᶠ s in 𝓝 s₀, t * s ∈ V :=
      ((continuous_const.matrix_mul continuous_id).continuousAt.preimage_mem_nhds (by simpa [ht'] using hV))
    have h2 : ∀ᶠ s in 𝓝 s₀, (t * s).det ≠ 0 :=
      ((continuous_const.matrix_mul continuous_id).matrix_det).continuousAt.eventually_ne (by simp [ht'])
    refine (continuousAt_const (y := f s₀)).congr ?_
    filter_upwards [h1, h2] with s ha hb
    have := hf s₀ 1 (t * s) (mem_of_mem_nhds hV) ha (by simp) (isUnit_iff_ne_zero.2 hb)
    rw [inv_one, one_mul, ← mul_assoc, ht, one_mul] at this
    exact this.symm
  obtain ⟨B, hB⟩ := (isCompact_entryBoundedSet R).exists_bound_of_continuousOn hc
  exact ⟨max B 0, le_max_right _ _, fun s hs => (hB s hs).trans (le_max_left _ _)⟩

theorem one_lt_q (x : LocalCorrespondence.LF) : (1 : ℝ) < x.q := SymplecticTransfer.one_lt_residueCard₇ x.v

theorem norm_uniformizer_zpow₃ (D : LocalCorrespondence.Ms x) (z : ℤ) : ‖(D.ϖ ^ z).val‖ = (x.q : ℝ) ^ (-z) := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, ArtinGaloisProofs.GaugeRightTranslation.norm_pi, _root_.inv_zpow']
  rfl

theorem EB_one_and_EB_inv_one_of_mem_KO {m : ℕ} {g : x.G m} (h : g ∈ RamanujanSelberg.KO x.v m) : EB g.val 1 ∧ EB (g⁻¹).val 1 := by
  rw [ArtinGaloisProofs.GaugeRightTranslation.maximalCompact_eq_integralGL₅] at h
  exact SymplecticTransfer.mem_integralGLSubgroup.1 h

theorem ball_pow (μ : Measure x.K) [μ.IsAddHaarMeasure] (D : LocalCorrespondence.Ms x) : ∃ C B : ℝ, 0 ≤ C ∧ 1 ≤ B ∧
    ∀ l : ℕ, μ.real (Metric.closedBall 0 ((x.q : ℝ) ^ l)) ≤ C * B ^ l := by
  have hq : (0 : ℝ) < x.q := zero_lt_one.trans (one_lt_q x)
  let m : x.K ≃+ x.K :=
    { toFun := fun a => D.ϖ.val * a
      invFun := fun a => D.ϖ⁻¹.val * a
      left_inv := fun a => by simp
      right_inv := fun a => by simp
      map_add' := mul_add _ }
  have hm : Continuous m := continuous_const.mul continuous_id
  have hm' : Continuous m.symm := continuous_const.mul continuous_id
  have : (μ.map m).IsAddHaarMeasure := m.isAddHaarMeasure_map μ hm hm'
  set c := Measure.addHaarScalarFactor (μ.map m) μ with hc
  have e : μ.map m = c • μ := Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨μ.real (Metric.closedBall 0 1), max (c : ℝ) 1, measureReal_nonneg, le_max_right _ _, fun l => ?_⟩
  induction l with
  | zero => simp
  | succ l ih =>
    have hs : m ⁻¹' Metric.closedBall 0 ((x.q : ℝ) ^ l) = Metric.closedBall 0 ((x.q : ℝ) ^ (l + 1)) := by
      ext a
      simp only [Set.mem_preimage, mem_closedBall_zero_iff]
      show ‖D.ϖ.val * a‖ ≤ _ ↔ _
      rw [norm_mul, ArtinGaloisProofs.GaugeRightTranslation.norm_pi, inv_mul_le_iff₀ (SymplecticTransfer.residueCard_pos₃ x.v), pow_succ']
      rfl
    have h2 : μ.real (Metric.closedBall 0 ((x.q : ℝ) ^ (l + 1))) = c * μ.real (Metric.closedBall 0 ((x.q : ℝ) ^ l)) := by
      rw [← hs, ← map_measureReal_apply hm.measurable Metric.isClosed_closedBall.measurableSet, e]
      rw [measureReal_def, measureReal_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul]
      rfl
    rw [h2, pow_succ']
    calc (c : ℝ) * μ.real (Metric.closedBall 0 ((x.q : ℝ) ^ l))
        ≤ max (c : ℝ) 1 * (μ.real (Metric.closedBall 0 1) * max (c : ℝ) 1 ^ l) :=
          mul_le_mul (le_max_left _ _) ih measureReal_nonneg (zero_le_one.trans (le_max_right _ _))
      _ = _ := by ring

theorem box_pow {ι : Type*} [Fintype ι] (μ : Measure x.K) [μ.IsAddHaarMeasure] (D : LocalCorrespondence.Ms x) :
    ∃ C B : ℝ, 0 ≤ C ∧ 1 ≤ B ∧ ∀ l : ℕ,
      (Measure.pi fun _ : ι => μ) (Metric.closedBall 0 ((x.q : ℝ) ^ l)) ≠ ⊤ ∧
      (Measure.pi fun _ : ι => μ).real (Metric.closedBall 0 ((x.q : ℝ) ^ l)) ≤ C * B ^ l := by
  obtain ⟨C, B, hC, hB, h⟩ := ball_pow μ D
  refine ⟨C ^ Fintype.card ι, B ^ Fintype.card ι, pow_nonneg hC _, one_le_pow₀ hB, fun l => ?_⟩
  refine ⟨(isCompact_closedBall _ _).measure_lt_top.ne, ?_⟩
  have hq : (0 : ℝ) ≤ (x.q : ℝ) ^ l := pow_nonneg (zero_le_one.trans (one_lt_q x).le) _
  rw [measureReal_def, closedBall_pi _ hq, Measure.pi_pi, ENNReal.toReal_prod, ← pow_mul, mul_comm _ l,
    pow_mul, ← mul_pow]
  exact (Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun i _ => h l).trans (le_of_eq (by simp))

theorem norm_int_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℂ) {S : Set α}
    (hS : MeasurableSet S) (hfin : μ S ≠ ⊤) {C : ℝ} (h : ∀ a, f a ≠ 0 → a ∈ S) (hC : ∀ a ∈ S, ‖f a‖ ≤ C) :
    ‖∫ a, f a ∂μ‖ ≤ C * μ.real S := by
  have e : ∫ a, f a ∂μ = ∫ a in S, f a ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => by_contra fun hn => ha (h a hn)).symm
  rw [e]
  exact norm_setIntegral_le_of_norm_le_const hfin.lt_top hC

end ArtinGaloisProofs.EntryBoundsBallVolumes
