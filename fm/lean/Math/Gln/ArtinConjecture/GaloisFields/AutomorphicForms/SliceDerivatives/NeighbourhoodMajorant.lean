import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.DerivativeOfSlice
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.Clopen
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.SliceDerivativeRegularity
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicAnalyticInputs DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.Sv

section
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem mnorm_nonneg₂ (A : Matrix (Fin r) (Fin r) ℂ) : 0 ≤ ArtinGalois.KA.entrywiseNorm A := by
  unfold ArtinGalois.KA.entrywiseNorm; positivity

theorem matrixNorm_mul_le₃ (A B : Matrix (Fin r) (Fin r) ℂ) : ArtinGalois.KA.entrywiseNorm (A * B) ≤ ArtinGalois.KA.entrywiseNorm A * ArtinGalois.KA.entrywiseNorm B := by
  unfold ArtinGalois.KA.entrywiseNorm
  calc ∑ i, ∑ j, ‖(A * B) i j‖ ≤ ∑ i, ∑ j, ∑ l, ‖A i l‖ * ‖B l j‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans_eq (by simp)
    _ = ∑ i, ∑ l, ‖A i l‖ * ∑ j, ‖B l j‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        simp [Finset.mul_sum]
    _ ≤ ∑ i, ∑ l, ‖A i l‖ * ∑ l, ∑ j, ‖B l j‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact Finset.single_le_sum (f := fun l => ∑ j, ‖B l j‖) (fun _ _ => by positivity) (Finset.mem_univ l)
    _ = _ := by simp [Finset.sum_mul]

theorem matrixNorm_one : ArtinGalois.KA.entrywiseNorm (1 : Matrix (Fin r) (Fin r) ℂ) = r := by
  unfold ArtinGalois.KA.entrywiseNorm
  have e : ∀ i j : Fin r, ‖(1 : Matrix (Fin r) (Fin r) ℂ) i j‖ = if i = j then 1 else 0 := by
    intro i j; by_cases h : i = j
    · subst h; simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne h, h]
  simp only [e, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

theorem complexComponent_map_mul (w : InfinitePlace k) (a b : RamanujanSelberg.G k r) : cI w (a * b) = cI w a * cI w b := by
  let φ : RamanujanSelberg.Ad k →+* ℂ := (InfinitePlace.Completion.extensionEmbedding w).comp
    ((Pi.evalRingHom (fun w : InfinitePlace k => w.Completion) w).comp (RingHom.fst _ _))
  show (a * b).val.map φ = a.val.map φ * b.val.map φ
  rw [Units.val_mul, Matrix.map_mul]

theorem complexComponent_one (w : InfinitePlace k) : cI w (1 : RamanujanSelberg.G k r) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp only [cI, Units.val_one, Matrix.map_apply, Matrix.one_apply_eq]; exact map_one _
  · simp only [cI, Units.val_one, Matrix.map_apply, Matrix.one_apply_ne h]; exact map_zero _

theorem complexComponent_continuous (w : InfinitePlace k) : Continuous (fun x : RamanujanSelberg.G k r => cI w x) := by
  show Continuous fun x : RamanujanSelberg.G k r => x.val.map fun a => InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (IsTotallyComplex.isComplex w) (a.1 w)
  refine Units.continuous_val.matrix_map ?_
  exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).continuous.comp
    ((continuous_apply w).comp continuous_fst)

theorem continuous_matrixNorm₂ : Continuous (ArtinGalois.KA.entrywiseNorm (N := r)) := by
  unfold ArtinGalois.KA.entrywiseNorm
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_norm.comp ((continuous_apply j).comp (continuous_apply i))

theorem mnorm_cI_pos₂ (hr : 1 ≤ r) (x : RamanujanSelberg.G k r) (w : InfinitePlace k) : 0 < ArtinGalois.KA.entrywiseNorm (cI w x) := by
  have h1 := matrixNorm_mul_le₃ (cI w x) (cI w x⁻¹)
  rw [← complexComponent_map_mul, mul_inv_cancel, complexComponent_one, matrixNorm_one] at h1
  have h2 := mnorm_nonneg₂ (cI w x⁻¹)
  have h3 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rcases (mnorm_nonneg₂ (cI w x)).lt_or_eq with h | h
  · exact h
  · rw [← h, zero_mul] at h1; linarith

theorem W_mul_le (hr : 1 ≤ r) {K A : ℝ} (hK : 0 ≤ K) (hA : 1 ≤ A) (z v : RamanujanSelberg.G k r)
    (hv : ∀ w, ArtinGalois.KA.entrywiseNorm (cI w v) ≤ A ∧ ArtinGalois.KA.entrywiseNorm (cI w v⁻¹) ≤ A) :
    SliceArchWeight K (z * v) ≤ (∏ _w : InfinitePlace k, A ^ K) * SliceArchWeight K z := by
  unfold SliceArchWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun w _ => ?_) (fun w _ => ?_)
  · exact Real.rpow_nonneg (add_nonneg (mnorm_nonneg₂ _) (mnorm_nonneg₂ _)) _
  · have hS : 0 < ArtinGalois.KA.entrywiseNorm (cI w z) + ArtinGalois.KA.entrywiseNorm (cI w z⁻¹) := add_pos (mnorm_cI_pos₂ hr z w) (mnorm_cI_pos₂ hr _ w)
    have hA0 : 0 < A := by linarith
    have e1 : ArtinGalois.KA.entrywiseNorm (cI w z) ≤ A * ArtinGalois.KA.entrywiseNorm (cI w (z * v)) := by
      have := matrixNorm_mul_le₃ (cI w (z * v)) (cI w v⁻¹)
      rw [← complexComponent_map_mul, mul_inv_cancel_right] at this
      nlinarith [(hv w).2, mnorm_nonneg₂ (cI w (z * v))]
    have e2 : ArtinGalois.KA.entrywiseNorm (cI w z⁻¹) ≤ A * ArtinGalois.KA.entrywiseNorm (cI w (z * v)⁻¹) := by
      have := matrixNorm_mul_le₃ (cI w v) (cI w (z * v)⁻¹)
      have ee : v * (z * v)⁻¹ = z⁻¹ := by group
      rw [← complexComponent_map_mul, ee] at this
      nlinarith [(hv w).1, mnorm_nonneg₂ (cI w (z * v)⁻¹)]
    have hle : (ArtinGalois.KA.entrywiseNorm (cI w z) + ArtinGalois.KA.entrywiseNorm (cI w z⁻¹)) / A ≤
        ArtinGalois.KA.entrywiseNorm (cI w (z * v)) + ArtinGalois.KA.entrywiseNorm (cI w (z * v)⁻¹) := by
      rw [div_le_iff₀ hA0]; nlinarith
    calc (ArtinGalois.KA.entrywiseNorm (cI w (z * v)) + ArtinGalois.KA.entrywiseNorm (cI w (z * v)⁻¹)) ^ (-K)
        ≤ ((ArtinGalois.KA.entrywiseNorm (cI w z) + ArtinGalois.KA.entrywiseNorm (cI w z⁻¹)) / A) ^ (-K) :=
          Real.rpow_le_rpow_of_nonpos (div_pos hS hA0) hle (by linarith)
      _ = A ^ K * (ArtinGalois.KA.entrywiseNorm (cI w z) + ArtinGalois.KA.entrywiseNorm (cI w z⁻¹)) ^ (-K) := by
          rw [Real.div_rpow hS.le hA0.le, Real.rpow_neg hA0.le]; field_simp

theorem W_nonneg (K : ℝ) (z : RamanujanSelberg.G k r) : 0 ≤ SliceArchWeight K z := by
  unfold SliceArchWeight
  exact Finset.prod_nonneg fun w _ => Real.rpow_nonneg (add_nonneg (mnorm_nonneg₂ _) (mnorm_nonneg₂ _)) _

end

section
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem E_mul {R : ℕ} {z v : RamanujanSelberg.G k r} (hz : z ∈ SliceBoundedDenominatorSet (k := k) R) (hv : v ∈ IntegralInvertibleElements k r) : z * v ∈ SliceBoundedDenominatorSet (k := k) R := by
  intro w i j
  have hvi : ∀ a b, Valued.v ((cpt w v).val a b) ≤ 1 := fun a b =>
    (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 ((hv a b).1 w)
  have hvi' : ∀ a b, Valued.v ((cpt w v⁻¹).val a b) ≤ 1 := fun a b =>
    (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 ((hv a b).2 w)
  constructor
  · rw [(cpt w).map_mul, Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [← mul_assoc, Valuation.map_mul]
    exact mul_le_one' (hz w i l).1 (hvi l j)
  · rw [mul_inv_rev, (cpt w).map_mul, Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [mul_left_comm, Valuation.map_mul]
    exact mul_le_one' (hvi' i l) (hz w l j).2

theorem E_cpt {R : ℕ} {y y' : RamanujanSelberg.G k r} (h : ∀ w, cpt w y' = cpt w y) (hy : y' ∈ SliceBoundedDenominatorSet (k := k) R) :
    y ∈ SliceBoundedDenominatorSet (k := k) R := by
  intro w i j
  have h1 := hy w i j
  simp only [map_inv] at h1 ⊢
  rw [h w] at h1
  exact h1

theorem der_supp (h : RamanujanSelberg.G k r → ℂ) : ∀ (d : List (LieAlgebraBasisIndex k r)) (y : RamanujanSelberg.G k r), der d h y ≠ 0 →
    ∃ y', h y' ≠ 0 ∧ ∀ w, cpt w y' = cpt w y
  | [], y, hy => ⟨y, hy, fun _ => rfl⟩
  | a :: d, y, hy => by
    rw [der_cons] at hy
    have : ∃ s, der d h (y * ec a s) ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hy
      have e : (fun s : ℝ => der d h (y * ec a s)) = fun _ => 0 := funext hc
      rw [e, deriv_const]
    obtain ⟨s, hs⟩ := this
    obtain ⟨y', h1, h2⟩ := der_supp h d _ hs
    exact ⟨y', h1, fun w => (h2 w).trans (localComponent_mul_oneParameterSubgroup w a s y)⟩

theorem inv_mem_Wi {v : RamanujanSelberg.G k r} (hv : v ∈ IntegralInvertibleElements k r) : v⁻¹ ∈ IntegralInvertibleElements k r := fun i j =>
  ⟨(hv i j).2, by rw [inv_inv]; exact (hv i j).1⟩

variable (k r) in
def IntegralIdentityNeighbourhood : Set (RamanujanSelberg.G k r) := IntegralInvertibleElements k r ∩
  {v | ∀ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w v) < (r : ℝ) + 1 ∧ ArtinGalois.KA.entrywiseNorm (cI w v⁻¹) < (r : ℝ) + 1}

theorem Nb_mem_nhds_one : IntegralIdentityNeighbourhood k r ∈ 𝓝 (1 : RamanujanSelberg.G k r) := by
  refine Filter.inter_mem (isOpen_Wi.mem_nhds one_mem_integralInvertibleElements) ?_
  have e : {v : RamanujanSelberg.G k r | ∀ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w v) < (r : ℝ) + 1 ∧
      ArtinGalois.KA.entrywiseNorm (cI w v⁻¹) < (r : ℝ) + 1} = ⋂ w : InfinitePlace k,
      ({v | ArtinGalois.KA.entrywiseNorm (cI w v) < (r : ℝ) + 1} ∩ {v | ArtinGalois.KA.entrywiseNorm (cI w v⁻¹) < (r : ℝ) + 1}) := by
    ext v; simp [Set.mem_iInter]
  have hO : IsOpen {v : RamanujanSelberg.G k r | ∀ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w v) < (r : ℝ) + 1 ∧
      ArtinGalois.KA.entrywiseNorm (cI w v⁻¹) < (r : ℝ) + 1} := by
    rw [e]
    exact isOpen_iInter_of_finite fun w => (isOpen_lt (continuous_matrixNorm₂.comp (complexComponent_continuous w)) continuous_const).inter
      (isOpen_lt (continuous_matrixNorm₂.comp ((complexComponent_continuous w).comp continuous_inv)) continuous_const)
  refine hO.mem_nhds fun w => ?_
  simp only [inv_one, complexComponent_one, matrixNorm_one]
  constructor <;> linarith

end

section
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem one_mem_Nb : (1 : RamanujanSelberg.G k r) ∈ IntegralIdentityNeighbourhood k r := mem_of_mem_nhds Nb_mem_nhds_one

theorem isOpen_Nb : IsOpen (IntegralIdentityNeighbourhood k r) := by
  refine isOpen_Wi.inter ?_
  have e : {v : RamanujanSelberg.G k r | ∀ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w v) < (r : ℝ) + 1 ∧
      ArtinGalois.KA.entrywiseNorm (cI w v⁻¹) < (r : ℝ) + 1} = ⋂ w : InfinitePlace k,
      ({v | ArtinGalois.KA.entrywiseNorm (cI w v) < (r : ℝ) + 1} ∩ {v | ArtinGalois.KA.entrywiseNorm (cI w v⁻¹) < (r : ℝ) + 1}) := by
    ext v; simp [Set.mem_iInter]
  rw [e]
  exact isOpen_iInter_of_finite fun w => (isOpen_lt (continuous_matrixNorm₂.comp (complexComponent_continuous w)) continuous_const).inter
    (isOpen_lt (continuous_matrixNorm₂.comp ((complexComponent_continuous w).comp continuous_inv)) continuous_const)

def SliceWeightMajorant (K : ℝ) (R : ℕ) (z : RamanujanSelberg.G k r) : ℝ := SliceArchWeight K z * (if z ∈ SliceBoundedDenominatorSet (k := k) R then (1 : ℝ) else 0)

theorem sliceWeightMajorant_nonneg (K : ℝ) (R : ℕ) (z : RamanujanSelberg.G k r) : 0 ≤ SliceWeightMajorant K R z :=
  mul_nonneg (W_nonneg K z) (by split_ifs <;> norm_num)

theorem Fm_le_prod_mul_Fm_mul_of_mem_Nb (hr : 1 ≤ r) {K : ℝ} (hK : 0 ≤ K) (R : ℕ) {v : RamanujanSelberg.G k r} (hv : v ∈ IntegralIdentityNeighbourhood k r) (z : RamanujanSelberg.G k r) :
    SliceWeightMajorant K R z ≤ (∏ _w : InfinitePlace k, ((r : ℝ) + 1) ^ K) * SliceWeightMajorant K R (z * v) := by
  unfold SliceWeightMajorant
  by_cases hz : z ∈ SliceBoundedDenominatorSet (k := k) R
  · have hzv : z * v ∈ SliceBoundedDenominatorSet (k := k) R := E_mul hz hv.1
    rw [if_pos hz, if_pos hzv, mul_one, mul_one]
    have hr0 : (1 : ℝ) ≤ (r : ℝ) + 1 := by have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith
    have := W_mul_le hr hK hr0 (z * v) v⁻¹ (fun w => ⟨(hv.2 w).2.le, by rw [inv_inv]; exact (hv.2 w).1.le⟩)
    rwa [mul_inv_cancel_right] at this
  · rw [if_neg hz, mul_zero]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _) (sliceWeightMajorant_nonneg K R _)

theorem Th_eq (Z : Fix k r) (K : ℝ) (R : ℕ) (x : RamanujanSelberg.G k r) :
    SliceThetaMajorant Z K R x = ∫⁻ u in Z.DU, ∑' a : RationalGeneralLinear k r, ENNReal.ofReal (SliceWeightMajorant K R (u.1⁻¹ * a.1 * x)) ∂Z.μU := rfl

theorem Th_right (Z : Fix k r) (hr : 1 ≤ r) {K : ℝ} (hK : 0 ≤ K) (R : ℕ) {v : RamanujanSelberg.G k r} (hv : v ∈ IntegralIdentityNeighbourhood k r)
    (x : RamanujanSelberg.G k r) :
    SliceThetaMajorant Z K R x ≤ ENNReal.ofReal (∏ _w : InfinitePlace k, ((r : ℝ) + 1) ^ K) * SliceThetaMajorant Z K R (x * v) := by
  rw [Th_eq, Th_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Fm_le_prod_mul_Fm_mul_of_mem_Nb hr hK R hv (u.1⁻¹ * a.1 * x)
  simpa only [mul_assoc] using this

theorem Th_left (Z : Fix k r) (K : ℝ) (R : ℕ) (γ : RationalGeneralLinear k r) (x : RamanujanSelberg.G k r) :
    SliceThetaMajorant Z K R (γ.1 * x) = SliceThetaMajorant Z K R x := by
  rw [Th_eq, Th_eq]
  refine lintegral_congr fun u => ?_
  conv_rhs => rw [← (Equiv.mulRight γ).tsum_eq]
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_assoc]

theorem Th_fin (Z : Fix k r) (hr : 1 ≤ r) {K : ℝ} (hK : 0 ≤ K) (R : ℕ)
    (hE : eLpNorm (SliceThetaMajorant Z K R) 2 (Z.μ.restrict Z.D) ≠ ⊤) (g₀ : RamanujanSelberg.G k r) : SliceThetaMajorant Z K R g₀ ≠ ⊤ := by
  intro hT
  have hZ := Z.h
  haveI : SMulInvariantMeasure (RationalGeneralLinear k r) (RamanujanSelberg.G k r) Z.μ := ⟨fun γ s _ => measure_preimage_mul Z.μ γ.1 s⟩
  set S : Set (RamanujanSelberg.G k r) := {x | SliceThetaMajorant Z K R x = ⊤} with hSdef
  have hSo : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    have hn : (fun z : RamanujanSelberg.G k r => x⁻¹ * z) ⁻¹' IntegralIdentityNeighbourhood k r ∈ 𝓝 x := by
      refine (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds ?_
      show IntegralIdentityNeighbourhood k r ∈ 𝓝 (x⁻¹ * x)
      rw [inv_mul_cancel]; exact isOpen_Nb.mem_nhds one_mem_Nb
    refine mem_of_superset hn fun z hz => ?_
    have h1 := Th_right Z hr hK R hz x
    rw [mul_inv_cancel_left] at h1
    have hx' : SliceThetaMajorant Z K R x = ⊤ := hx
    rw [hx', top_le_iff, ENNReal.mul_eq_top] at h1
    rcases h1 with h1 | h1
    · exact h1.2
    · exact absurd h1.1 ENNReal.ofReal_ne_top
  have hSi : ∀ γ : RationalGeneralLinear k r, γ • S = S := by
    intro γ
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    show SliceThetaMajorant Z K R (γ⁻¹.1 * x) = ⊤ ↔ SliceThetaMajorant Z K R x = ⊤
    rw [Th_left]
  have hpos : 0 < Z.μ S := hSo.measure_pos Z.μ ⟨g₀, hT⟩
  have hSD : Z.μ (S ∩ Z.D) ≠ 0 := fun h0 => hpos.ne' (Z.fd.measure_zero_of_invariant S hSi h0)
  have hm : AEStronglyMeasurable (SliceThetaMajorant Z K R) (Z.μ.restrict Z.D) :=
    Classical.byContradiction fun h => hE (eLpNorm_of_not_aestronglyMeasurable h)
  apply hE
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm]
  have hI : ∫⁻ x, ‖SliceThetaMajorant Z K R x‖ₑ ^ (2 : ENNReal).toReal ∂(Z.μ.restrict Z.D) = ⊤ := by
    refine top_le_iff.1 ((le_of_eq ?_).trans (lintegral_mono (fun x => ?_ :
      ∀ x, S.indicator (fun _ => (⊤ : ENNReal)) x ≤ ‖SliceThetaMajorant Z K R x‖ₑ ^ (2 : ENNReal).toReal)))
    · rw [lintegral_indicator_const hSo.measurableSet, Measure.restrict_apply hSo.measurableSet,
        ENNReal.top_mul hSD]
    · by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        have hx' : SliceThetaMajorant Z K R x = ⊤ := hx
        rw [hx', enorm_eq_self]
        norm_num
      · rw [Set.indicator_of_notMem hx]; exact bot_le
  rw [hI]
  norm_num

theorem E_closed (R : ℕ) : IsClosed (SliceBoundedDenominatorSet (k := k) (r := r) R) := by
  have hI : ∀ w : RamanujanSelberg.Pl k, IsClosed {x : w.adicCompletion k | Valued.v x ≤ 1} := fun w => by
    have e : {x : w.adicCompletion k | Valued.v x ≤ 1} = ((w.adicCompletionIntegers k).toSubring.toAddSubgroup :
        Set (w.adicCompletion k)) := by
      ext x; exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).symm
    rw [e]
    exact AddSubgroup.isClosed_of_isOpen _ (AutomorphicRepresentationsGL.int_open w)
  have e : SliceBoundedDenominatorSet (k := k) (r := r) R = ⋂ w : RamanujanSelberg.Pl k, ⋂ i : Fin r, ⋂ j : Fin r,
      ((fun a : RamanujanSelberg.G k r => (R : w.adicCompletion k) * (cpt w a).val i j) ⁻¹' {x | Valued.v x ≤ 1} ∩
        (fun a : RamanujanSelberg.G k r => (R : w.adicCompletion k) * (cpt w a⁻¹).val i j) ⁻¹' {x | Valued.v x ≤ 1}) := by
    ext a; simp [SliceBoundedDenominatorSet, Set.mem_iInter]
  rw [e]
  refine isClosed_iInter fun w => isClosed_iInter fun i => isClosed_iInter fun j => IsClosed.inter ?_ ?_
  · exact (hI w).preimage (continuous_const.mul ((cpt_cont w).matrix_elem i j))
  · exact (hI w).preimage (continuous_const.mul (((cpt_cont w).comp continuous_inv).matrix_elem i j))

theorem W_cont (hr : 1 ≤ r) (K : ℝ) : Continuous (fun z : RamanujanSelberg.G k r => SliceArchWeight K z) := by
  unfold SliceArchWeight
  refine continuous_finsetProd _ fun w _ => ?_
  refine Continuous.rpow_const ((continuous_matrixNorm₂.comp (complexComponent_continuous w)).add (continuous_matrixNorm₂.comp ((complexComponent_continuous w).comp continuous_inv)))
    fun z => Or.inl ?_
  exact (add_pos (mnorm_cI_pos₂ hr z w) (mnorm_cI_pos₂ hr _ w)).ne'

theorem measurable_Fm (hr : 1 ≤ r) (K : ℝ) (R : ℕ) : Measurable (SliceWeightMajorant (k := k) (r := r) K R) := by
  haveI : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  exact (W_cont hr K).measurable.mul (Measurable.ite (E_closed R).measurableSet measurable_const measurable_const)

theorem S0_meas (hr : 1 ≤ r) (K : ℝ) (R : ℕ) (g₀ : RamanujanSelberg.G k r) :
    Measurable (fun u : AdelicUpperUnipotent k r => ∑' a : RationalGeneralLinear k r, ENNReal.ofReal (SliceWeightMajorant K R (u.1⁻¹ * a.1 * g₀))) := by
  haveI : BorelSpace (AdelicUpperUnipotent k r) := ⟨rfl⟩
  refine Measurable.ennreal_tsum fun a => ENNReal.measurable_ofReal.comp ((measurable_Fm hr K R).comp ?_)
  exact ((continuous_subtype_val.inv.mul continuous_const).mul continuous_const).measurable

end

theorem xSlDom_of (hSup : SliceSupportBound) (hDec : SliceDecayBound) (hU : ArtinGalois.AdelicMeasuresSpectralDensities.Unimod) (hT : SliceThetaMajorantBound) :
    XSlDom := by
  intro hc k _ _ g n hk
  have hT' := hT hU k
  let K₀ : ℕ → ℝ := fun r => if h : 1 ≤ r then (hT' r (g.Z r) h).choose else 0
  let K : ℝ := ∑ r ∈ Finset.range (n + 1), |K₀ r|
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKr : ∀ r ≤ n, K₀ r ≤ K := fun r hr => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun r => |K₀ r|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hr)))
  obtain ⟨O₁, M₁, hM₁⟩ := hDec k g n hk K
  obtain ⟨O₂, M₂, hM₂⟩ := hSup k g n hk
  refine ⟨max M₁ M₂, fun M₀ hM₀ => ?_⟩
  obtain ⟨κ₁, hκ₁⟩ := hM₁ M₀ (le_of_max_le_left hM₀)
  obtain ⟨κ₂, hκ₂⟩ := hM₂ M₀ (le_of_max_le_right hM₀)
  refine ⟨max κ₁ κ₂, fun κ hκ l Φa hA M h1 h2 j hj Φf B Lv y hB hinv hS r hr t ht d hd g₀ => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hκ₁ κ (le_of_max_le_left hκ) l Φa hA M h1 h2 j hj
  obtain ⟨C₂, hC₂⟩ := hκ₂ κ (le_of_max_le_right hκ) l Φa hA M h1 h2
  have hb := hC₁ Φf B Lv y hB hinv hS r hr t ht d hd
  obtain ⟨R, hR0, -, hsupp⟩ := hC₂ Φf B Lv y hB hinv hS r hr t ht
  have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
  have hrn : r ≤ n := (Finset.mem_Icc.1 hr).2
  have hKK : (hT' r (g.Z r) hr1).choose ≤ K := by
    have := hKr r hrn
    simp only [K₀, dif_pos hr1] at this
    exact this
  obtain ⟨Cθ, hCθ⟩ := (hT' r (g.Z r) hr1).choose_spec.choose_spec K hKK
  have hfin : SliceThetaMajorant (g.Z r) K R g₀ ≠ ⊤ :=
    Th_fin (g.Z r) hr1 hK0 R (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hCθ R hR0)) g₀
  set gE : AdelicUpperUnipotent k r → ENNReal := fun u => ∑' a : RationalGeneralLinear k r, ENNReal.ofReal (SliceWeightMajorant K R (u.1⁻¹ * a.1 * g₀)) with hgE
  have hgm : Measurable gE := S0_meas hr1 K R g₀
  have hne : ∫⁻ u, gE u ∂((g.Z r).μU.restrict (g.Z r).DU) ≠ ⊤ := hfin
  have hc0 : 0 ≤ ∏ _w : InfinitePlace k, ((r : ℝ) + 1) ^ K :=
    Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _
  have hE : ∀ z, der d (slice g _ r (Φa * Φf) M t) z ≠ 0 → z ∈ SliceBoundedDenominatorSet (k := k) R := fun z hz => by
    obtain ⟨y', e1, e2⟩ := der_supp _ d z hz
    exact E_cpt e2 (hsupp y' e1)
  refine ⟨{x | g₀⁻¹ * x ∈ IntegralIdentityNeighbourhood k r}, ?_, fun u => max (C₁ * B * (Lv * max 1 t.Q) ^ O₁ * t.Q ^ (-M)) 0 *
      (∏ _w : InfinitePlace k, ((r : ℝ) + 1) ^ K) * (gE u).toReal,
      (integrable_toReal_of_lintegral_ne_top hgm.aemeasurable hne).const_mul _, ?_⟩
  · refine (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds ?_
    show IntegralIdentityNeighbourhood k r ∈ 𝓝 (g₀⁻¹ * g₀)
    rw [inv_mul_cancel]
    exact Nb_mem_nhds_one
  · filter_upwards [ae_lt_top hgm hne] with u hu
    have hsumE : ∑' a : RationalGeneralLinear k r, ENNReal.ofReal (SliceWeightMajorant K R (u.1⁻¹ * a.1 * g₀)) ≠ ⊤ := hu.ne
    have hsum : Summable fun a : RationalGeneralLinear k r => SliceWeightMajorant K R (u.1⁻¹ * a.1 * g₀) :=
      (ENNReal.summable_toReal hsumE).congr fun a => ENNReal.toReal_ofReal (sliceWeightMajorant_nonneg K R _)
    have htle : ∑' a : RationalGeneralLinear k r, SliceWeightMajorant K R (u.1⁻¹ * a.1 * g₀) ≤ (gE u).toReal := by
      have e : ∑' a : RationalGeneralLinear k r, SliceWeightMajorant K R (u.1⁻¹ * a.1 * g₀) =
          (∑' a : RationalGeneralLinear k r, ENNReal.ofReal (SliceWeightMajorant K R (u.1⁻¹ * a.1 * g₀))).toReal := by
        rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
        exact tsum_congr fun a => (ENNReal.toReal_ofReal (sliceWeightMajorant_nonneg K R _)).symm
      rw [e]
    refine ⟨fun a => max (C₁ * B * (Lv * max 1 t.Q) ^ O₁ * t.Q ^ (-M)) 0 *
      (∏ _w : InfinitePlace k, ((r : ℝ) + 1) ^ K) * SliceWeightMajorant K R (u.1⁻¹ * a.1 * g₀), hsum.mul_left _, ?_,
      fun a x hx => ?_⟩
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left htle (mul_nonneg (le_max_right _ _) hc0)
    have hxv : g₀⁻¹ * x ∈ IntegralIdentityNeighbourhood k r := hx
    have ex : u.1⁻¹ * a.1 * x = (u.1⁻¹ * a.1 * g₀) * (g₀⁻¹ * x) := by group
    rw [ex]
    by_cases h0 : der d (slice g _ r (Φa * Φf) M t) ((u.1⁻¹ * a.1 * g₀) * (g₀⁻¹ * x)) = 0
    · rw [h0, norm_zero]
      exact mul_nonneg (mul_nonneg (le_max_right _ _) hc0) (sliceWeightMajorant_nonneg K R _)
    · have hzv := hE _ h0
      have hz : u.1⁻¹ * a.1 * g₀ ∈ SliceBoundedDenominatorSet (k := k) R := by
        have := E_mul hzv (inv_mem_Wi hxv.1)
        rwa [mul_inv_cancel_right] at this
      have hr0 : (1 : ℝ) ≤ (r : ℝ) + 1 := by have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith
      have hW := W_mul_le hr1 hK0 hr0 (u.1⁻¹ * a.1 * g₀) (g₀⁻¹ * x)
        (fun w => ⟨(hxv.2 w).1.le, (hxv.2 w).2.le⟩)
      calc ‖der d (slice g _ r (Φa * Φf) M t) ((u.1⁻¹ * a.1 * g₀) * (g₀⁻¹ * x))‖
          ≤ C₁ * B * (Lv * max 1 t.Q) ^ O₁ * t.Q ^ (-M) * SliceArchWeight K ((u.1⁻¹ * a.1 * g₀) * (g₀⁻¹ * x)) := hb _
        _ ≤ max (C₁ * B * (Lv * max 1 t.Q) ^ O₁ * t.Q ^ (-M)) 0 * SliceArchWeight K ((u.1⁻¹ * a.1 * g₀) * (g₀⁻¹ * x)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (W_nonneg _ _)
        _ ≤ max (C₁ * B * (Lv * max 1 t.Q) ^ O₁ * t.Q ^ (-M)) 0 *
            ((∏ _w : InfinitePlace k, ((r : ℝ) + 1) ^ K) * SliceArchWeight K (u.1⁻¹ * a.1 * g₀)) :=
          mul_le_mul_of_nonneg_left hW (le_max_right _ _)
        _ = _ := by dsimp only [SliceWeightMajorant]; rw [if_pos hz, mul_one]; ring

end ArtinGaloisProofs.SliceDerivativeRegularity
