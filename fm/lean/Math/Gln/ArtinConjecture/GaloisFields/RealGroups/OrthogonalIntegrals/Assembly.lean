import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.GenericityKirillov
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a5_l2asm2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {N : ℕ}

instance instBorelSpaceSubtypeMatrixFinRealMemSubmonoidOrthogonalGroup : BorelSpace (Matrix.orthogonalGroup (Fin N) ℝ) := ⟨rfl⟩

theorem leftInv {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] : μ.IsMulLeftInvariant := by
  haveI : IsProbabilityMeasure μ.inv := ⟨by rw [Measure.inv_apply]; simp⟩
  have key : μ = μ.inv := by
    ext E hE
    have hm : MeasurableSet ((fun p : G × G => p.1 * p.2) ⁻¹' E) := measurable_mul hE
    have h1 := Measure.prod_apply (μ := μ) (ν := μ.inv) hm
    have h2 := Measure.prod_apply_symm (μ := μ) (ν := μ.inv) hm
    simp only [Set.preimage_preimage] at h1 h2
    simp [measure_preimage_mul] at h1
    rw [← Measure.inv_apply] at h1
    simp [measure_preimage_mul_right] at h2
    exact h2.symm.trans h1
  rw [key]
  infer_instance

theorem left_invariant (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) (h : IsProbabilityMeasure μ)
    (hr : μ.IsMulRightInvariant) : μ.IsMulLeftInvariant := by
  haveI : ContinuousMul (Matrix.orthogonalGroup (Fin N) ℝ) := inferInstance
  haveI : ContinuousInv (Matrix.orthogonalGroup (Fin N) ℝ) :=
    ⟨Continuous.subtype_mk (continuous_subtype_val.matrix_conjTranspose) _⟩
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℝ))
  haveI : SecondCountableTopology (Matrix.orthogonalGroup (Fin N) ℝ) := TopologicalSpace.Subtype.secondCountableTopology _
  exact leftInv μ

theorem conj_conj_map (A : Matrix (Fin N) (Fin N) ℂ) : (A.map conj).map conj = A := by
  ext i j; simp

theorem det_conj {a : Matrix (Fin N) (Fin N) ℂ} (ha : IsUnit a.det) : IsUnit (a.map conj).det := by
  have : (a.map conj).det = conj a.det := (RingHom.map_det (starRingEnd ℂ) a).symm
  rw [this]; exact ha.map (starRingEnd ℂ)

theorem map_inv {a : Matrix (Fin N) (Fin N) ℂ} (ha : IsUnit a.det) :
    (a⁻¹).map conj = (a.map conj)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ ha, Matrix.map_one _ (map_zero _) (map_one _)]

open Classical in
def phi (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) (v : Matrix (Fin N) (Fin N) ℂ → ℂ)
    (s : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  if h : ∃ g : Matrix (Fin N) (Fin N) ℂ, IsUnit g.det ∧ g⁻¹ * g.map conj = s then
    ∫ o, v ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * h.choose) ∂μ else 0

theorem phiOf (hA : ArtinGalois.EllipticWhittakerLocal.OrthogonalPeriodWellDefined) (hN : 0 < N) {l : Fin N → ℤ} {v : Matrix (Fin N) (Fin N) ℂ → ℂ}
    (hv : ArtinGalois.EllipticWhittakerLocal.IsInPrincipalSeries l v) (hc : ContinuousOn v {g | IsUnit g.det})
    (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) (h : IsProbabilityMeasure μ) (hr : μ.IsMulRightInvariant) :
    ArtinGalois.EllipticWhittakerLocal.PhiOf μ v (phi μ v) := by
  intro g hg
  have he : ∃ g' : Matrix (Fin N) (Fin N) ℂ, IsUnit g'.det ∧ g'⁻¹ * g'.map conj = g⁻¹ * g.map conj := ⟨g, hg, rfl⟩
  rw [phi, dif_pos he]
  obtain ⟨hu, heq⟩ := he.choose_spec
  generalize he.choose = g' at hu heq ⊢
  have hreal : (g' * g⁻¹).map conj = g' * g⁻¹ := by
    have h1 : g'.map conj = g' * g⁻¹ * g.map conj := by
      rw [Matrix.mul_assoc, ← heq, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
    rw [Matrix.map_mul, map_inv hg, h1, Matrix.mul_assoc _ (g.map conj), Matrix.mul_nonsing_inv _ (det_conj hg),
      Matrix.mul_one]
  have hr' : ((g' * g⁻¹).map Complex.re).map (algebraMap ℝ ℂ) = g' * g⁻¹ := by
    ext i j
    have := congrFun (congrFun hreal i) j
    exact Complex.conj_eq_iff_re.mp this
  have hdet : IsUnit ((g' * g⁻¹).map Complex.re).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have := RingHom.map_det (algebraMap ℝ ℂ) ((g' * g⁻¹).map Complex.re)
    rw [h0, map_zero, RingHom.mapMatrix_apply, hr', Matrix.det_mul] at this
    exact (hu.mul (g.isUnit_nonsing_inv_det hg)).ne_zero this.symm
  have := hA N l v hN hv hc μ h hr (left_invariant μ h hr) _ g hdet hg
  rw [hr'] at this
  simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul g hg, Matrix.mul_one] at this
  exact this

theorem mnorm_nonneg (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ ArtinGalois.KA.entrywiseNorm A := by
  unfold ArtinGalois.KA.entrywiseNorm; positivity

theorem mnorm_mul (A B : Matrix (Fin N) (Fin N) ℂ) : ArtinGalois.KA.entrywiseNorm (A * B) ≤ ArtinGalois.KA.entrywiseNorm A * ArtinGalois.KA.entrywiseNorm B := by
  unfold ArtinGalois.KA.entrywiseNorm
  calc ∑ i, ∑ j, ‖(A * B) i j‖ ≤ ∑ i, ∑ j, ∑ k, ‖A i k‖ * ‖B k j‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans_eq (by simp)
    _ = ∑ i, ∑ k, ‖A i k‖ * ∑ j, ‖B k j‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ ≤ ∑ i, ∑ k, ‖A i k‖ * ∑ k', ∑ j, ‖B k' j‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact Finset.single_le_sum (f := fun k' => ∑ j, ‖B k' j‖) (fun k' _ => by positivity) (Finset.mem_univ k)
    _ = _ := by simp [Finset.sum_mul]

theorem mnorm_pos (hN : 0 < N) {s : Matrix (Fin N) (Fin N) ℂ} (hs : s * s.map conj = 1) : 0 < ArtinGalois.KA.entrywiseNorm s := by
  refine lt_of_le_of_ne (mnorm_nonneg s) fun h0 => ?_
  have := mnorm_mul s (s.map conj)
  rw [hs, ← h0, zero_mul] at this
  have h1 : (1 : ℝ) ≤ ArtinGalois.KA.entrywiseNorm (1 : Matrix (Fin N) (Fin N) ℂ) := by
    unfold ArtinGalois.KA.entrywiseNorm
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_univ ⟨0, hN⟩))
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ ⟨0, hN⟩))
    simp
  linarith

def twist (a : Matrix (Fin N) (Fin N) ℂ) (ha : IsUnit a.det) :
    Matrix (Fin N) (Fin N) ℂ ≃L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  LinearEquiv.toContinuousLinearEquiv
  { toFun := fun Y => a⁻¹ * Y * a
    map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun r Y => by simp
    invFun := fun Y => a * Y * a⁻¹
    left_inv := fun Y => by
      simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ha, Matrix.mul_nonsing_inv_cancel_left _ _ ha]
    right_inv := fun Y => by
      simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ha, Matrix.nonsing_inv_mul_cancel_left _ _ ha] }

def chart (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) (s : Matrix (Fin N) (Fin N) ℂ) (Y : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  Φ ((1 + Y)⁻¹ * s * (1 + Y).map conj)

theorem chart_translate (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) {a : Matrix (Fin N) (Fin N) ℂ} (ha : IsUnit a.det)
    (s : Matrix (Fin N) (Fin N) ℂ) :
    chart (fun t => Φ (a⁻¹ * t * a.map conj)) s = chart Φ (a⁻¹ * s * a.map conj) ∘ twist a ha := by
  funext Y
  show Φ _ = Φ _
  have h1 : twist a ha Y = a⁻¹ * Y * a := rfl
  have h2 : 1 + a⁻¹ * Y * a = a⁻¹ * (1 + Y) * a := by
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.nonsing_inv_mul _ ha]
  rw [h1, h2, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ ha, Matrix.map_mul,
    Matrix.map_mul, map_inv ha]
  congr 1
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ ha,
    Matrix.mul_nonsing_inv_cancel_left _ _ (det_conj ha)]

theorem chart_bound (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) {a : Matrix (Fin N) (Fin N) ℂ} (ha : IsUnit a.det)
    {c : ℂ} (hc : c ≠ 0) (hN : 0 < N) (κ j : ℕ) (C : ℝ)
    (hC : ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 →
      ‖iteratedFDeriv ℝ j (chart Φ s) 0‖ ≤ C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ))) :
    ∃ C' : ℝ, ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 →
      ‖iteratedFDeriv ℝ j (chart (fun t => c * Φ (a⁻¹ * t * a.map conj)) s) 0‖ ≤
        C' * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)) := by
  let e : ℂ ≃L[ℝ] ℂ := (LinearEquiv.smulOfUnit (Units.mk0 c hc) : ℂ ≃ₗ[ℂ] ℂ).restrictScalars ℝ |>.toContinuousLinearEquiv
  let L : Matrix (Fin N) (Fin N) ℂ ≃L[ℝ] Matrix (Fin N) (Fin N) ℂ := twist a ha
  let K := ArtinGalois.KA.entrywiseNorm a * ArtinGalois.KA.entrywiseNorm (a.map conj)⁻¹
  obtain ⟨B, hB0, hB⟩ := SemilinearMapClass.bound_of_continuous L L.continuous
  refine ⟨‖(e : ℂ →L[ℝ] ℂ)‖ * B ^ j * max C 0 * K ^ κ, fun s hs => ?_⟩
  have hf : chart (fun t => c * Φ (a⁻¹ * t * a.map conj)) s = e ∘ (chart Φ (a⁻¹ * s * a.map conj) ∘ L) := by
    rw [← chart_translate Φ ha s]; rfl
  have hs' : (a⁻¹ * s * a.map conj) * (a⁻¹ * s * a.map conj).map conj = 1 := by
    rw [Matrix.map_mul, Matrix.map_mul, conj_conj_map, map_inv ha]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (det_conj ha)]
    rw [← Matrix.mul_assoc s, hs, Matrix.one_mul, Matrix.nonsing_inv_mul _ ha]
  have hn : ArtinGalois.KA.entrywiseNorm s ≤ K * ArtinGalois.KA.entrywiseNorm (a⁻¹ * s * a.map conj) := by
    calc ArtinGalois.KA.entrywiseNorm s = ArtinGalois.KA.entrywiseNorm (a * (a⁻¹ * s * a.map conj) * (a.map conj)⁻¹) := by
          congr 1
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (det_conj ha), Matrix.mul_one,
            Matrix.mul_nonsing_inv_cancel_left _ _ ha]
      _ ≤ ArtinGalois.KA.entrywiseNorm a * ArtinGalois.KA.entrywiseNorm (a⁻¹ * s * a.map conj) * ArtinGalois.KA.entrywiseNorm (a.map conj)⁻¹ :=
          (mnorm_mul _ _).trans (mul_le_mul_of_nonneg_right (mnorm_mul _ _) (mnorm_nonneg _))
      _ = _ := by ring
  have hp := mnorm_pos hN hs
  have hp' := mnorm_pos hN hs'
  have hpow : ArtinGalois.KA.entrywiseNorm (a⁻¹ * s * a.map conj) ^ (-(κ : ℝ)) ≤ K ^ κ * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)) := by
    rw [Real.rpow_neg hp'.le, Real.rpow_neg hp.le, Real.rpow_natCast, Real.rpow_natCast, ← div_eq_mul_inv,
      inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, one_le_div₀ (by positivity), ← mul_pow]
    gcongr
  have hL0 : L 0 = 0 := map_zero L
  rw [hf, ContinuousLinearEquiv.iteratedFDeriv_comp_left]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  have hr := L.iteratedFDerivWithin_comp_right (chart Φ (a⁻¹ * s * a.map conj)) uniqueDiffOn_univ
    (x := 0) (Set.mem_univ _) j
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at hr
  refine (mul_le_mul_of_nonneg_left (congrArg norm hr).le (norm_nonneg _)).trans ?_
  calc _ ≤ ‖(e : ℂ →L[ℝ] ℂ)‖ * (max C 0 * (K ^ κ * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ))) * B ^ j) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine ContinuousMultilinearMap.opNorm_le_bound ?_ fun m => ?_
        · have := mnorm_nonneg a
          have := mnorm_nonneg (a.map conj)⁻¹
          positivity
        refine ((iteratedFDeriv ℝ j (chart Φ (a⁻¹ * s * a.map conj)) (L 0)).le_opNorm
          (fun i => L (m i))).trans ?_
        rw [mul_assoc _ (B ^ j)]
        refine mul_le_mul (((congrArg (fun x => ‖iteratedFDeriv ℝ j (chart Φ (a⁻¹ * s * a.map conj)) x‖) hL0).trans_le
          (hC _ hs')).trans
          (mul_le_mul (le_max_left _ _) hpow (Real.rpow_nonneg hp'.le _) (le_max_right _ _))) ?_
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) ?_
        · refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hB (m i)).trans ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        · have := mnorm_nonneg a
          have := mnorm_nonneg (a.map conj)⁻¹
          positivity
    _ = _ := by ring

theorem unitaryFinite_const_mul {v : Matrix (Fin N) (Fin N) ℂ → ℂ} (hv : ArtinGalois.EllipticWhittakerLocal.IsUnitaryGroupFinite v) (c : ℂ) :
    ArtinGalois.EllipticWhittakerLocal.IsUnitaryGroupFinite (fun g => c * v g) := by
  unfold ArtinGalois.EllipticWhittakerLocal.IsUnitaryGroupFinite at hv ⊢
  haveI := hv
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {f : Matrix (Fin N) (Fin N) ℂ → ℂ |
    ∃ k ∈ Matrix.unitaryGroup (Fin N) ℂ, f = fun g => v (g * k)}) (Submodule.span_le.mpr ?_)
  rintro f ⟨k, hk, rfl⟩
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, hk, rfl⟩)

end ArtinGaloisProofs.a5_l2asm2

namespace ArtinGalois.EllipticWhittakerLocal
open ArtinGaloisProofs.a5_l2asm2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem l2asm2_holds : ArtinGalois.EllipticWhittakerLocal.L2asm2 := by
  unfold ArtinGalois.EllipticWhittakerLocal.L2asm2
  intro hA hB hC hD
  unfold ArtinGalois.EllipticWhittakerLocal.ArchimedeanTestFunctionWeak
  intro N hN
  obtain ⟨κ₀, hB'⟩ := hB N hN
  refine ⟨κ₀, fun l κ hκ hκ1 hgap μ hμ hr ψ hψ hψ1 hψR => ?_⟩
  have hmono : StrictMono l := fun i j hij => by
    have := hgap i j hij
    omega
  obtain ⟨v, hps, huf, hsm, hvec⟩ := hD N l hN hmono
  have hΦ := phiOf hA hN hps hsm.continuousOn μ hμ hr
  obtain ⟨a, ha, hW⟩ := hB' l κ v (phi μ v) hκ hκ1 hgap hps huf hsm hvec μ hμ hr hΦ ψ hψ hψ1 hψR
  set W := ArtinGalois.EllipticWhittakerLocal.WPhiInf ψ (fun s => phi μ v (a⁻¹ * s * a.map conj)) with hWdef
  refine ⟨fun s => W⁻¹ * phi μ v (a⁻¹ * s * a.map conj), fun g => W⁻¹ * v (g * a), ?_, ?_, ?_, ?_, ?_, fun j => ?_⟩
  · intro b g hb hbu hgu
    simp only
    rw [Matrix.mul_assoc, hps b (g * a) hb hbu (by rw [Matrix.det_mul]; exact hgu.mul ha)]
    ring
  · exact ⟨fun g => W⁻¹ * v g, a, ha, unitaryFinite_const_mul huf _, rfl⟩
  · have hlin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun g : Matrix (Fin N) (Fin N) ℂ => g * a) :=
      (LinearMap.mulRight ℝ a).toContinuousLinearMap.contDiff
    refine contDiffOn_const.mul (hsm.comp hlin.contDiffOn fun g hg => ?_)
    show IsUnit (g * a).det
    rw [Matrix.det_mul]; exact IsUnit.mul hg ha
  · intro g hg
    simp only
    have h2 : a⁻¹ * (g⁻¹ * g.map conj) * a.map conj = (g * a)⁻¹ * (g * a).map conj := by
      simp only [Matrix.mul_inv_rev, Matrix.map_mul, Matrix.mul_assoc]
    rw [h2, hΦ (g * a) (by rw [Matrix.det_mul]; exact hg.mul ha)]
    simp only [Matrix.mul_assoc, integral_const_mul]
  · have : ∀ c : ℂ, ArtinGalois.EllipticWhittakerLocal.WPhiInf ψ (fun s => c * phi μ v (a⁻¹ * s * a.map conj)) = c * W := fun c => by
      simp only [hWdef, ArtinGalois.EllipticWhittakerLocal.WPhiInf, mul_assoc]
      exact integral_const_mul c _
    rw [this, inv_mul_cancel₀ hW]
  · obtain ⟨C, hC'⟩ := hC N l κ v (phi μ v) hN hκ1 hgap hps huf hsm hvec μ hμ hr hΦ j
    exact chart_bound (phi μ v) ha (inv_ne_zero hW) hN κ j C hC'

end ArtinGalois.EllipticWhittakerLocal
