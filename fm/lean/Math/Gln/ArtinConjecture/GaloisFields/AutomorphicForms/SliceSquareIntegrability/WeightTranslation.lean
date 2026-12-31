import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSquareIntegrability.NonvanishingPoint
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.Slices.PointwiseMajorant
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceL2Bound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Sv

theorem mnorm_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ ArtinGalois.KA.entrywiseNorm A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem mnorm_mul_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    ArtinGalois.KA.entrywiseNorm (A * B) ≤ ArtinGalois.KA.entrywiseNorm A * ArtinGalois.KA.entrywiseNorm B := by
  unfold ArtinGalois.KA.entrywiseNorm
  calc ∑ i, ∑ j, ‖(A * B) i j‖ ≤ ∑ i, ∑ j, ∑ l, ‖A i l‖ * ‖B l j‖ := by
        gcongr with i _ j _
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ = ∑ i, ∑ l, ‖A i l‖ * ∑ j, ‖B l j‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i, ∑ l, ‖A i l‖ * ∑ l', ∑ j, ‖B l' j‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact Finset.single_le_sum (f := fun l' => ∑ j, ‖B l' j‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ l)
    _ = (∑ i, ∑ l, ‖A i l‖) * ∑ l', ∑ j, ‖B l' j‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm

variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

def infinitePlaceComponentHom (w : InfinitePlace k) : RamanujanSelberg.Ad k →+* ℂ :=
  ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).toRingHom).comp
    ((Pi.evalRingHom (fun v : InfinitePlace k => v.Completion) w).comp
      (RingHom.fst (InfiniteAdeleRing k) (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)))

theorem complexComponent_eq_map_infinitePlaceComponentHom (w : InfinitePlace k) (s : RamanujanSelberg.G k r) : cI w s = (s.val).map (infinitePlaceComponentHom w) := rfl

theorem complexComponent_mul_distrib (w : InfinitePlace k) (x y : RamanujanSelberg.G k r) : cI w (x * y) = cI w x * cI w y := by
  rw [complexComponent_eq_map_infinitePlaceComponentHom, complexComponent_eq_map_infinitePlaceComponentHom, complexComponent_eq_map_infinitePlaceComponentHom, Units.val_mul, Matrix.map_mul]

theorem complexComponent_map_one (w : InfinitePlace k) : cI w (1 : RamanujanSelberg.G k r) = 1 := by
  rw [complexComponent_eq_map_infinitePlaceComponentHom, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem matrixNorm_complexComponent_pos (hr : 1 ≤ r) (w : InfinitePlace k) (g : RamanujanSelberg.G k r) : 0 < ArtinGalois.KA.entrywiseNorm (cI w g) := by
  rcases (mnorm_nonneg (cI w g)).lt_or_eq with h | h
  · exact h
  · exfalso
    have hz : cI w g = 0 := by
      ext i j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)).1
        h.symm i (Finset.mem_univ _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)).1 h1 j (Finset.mem_univ _)
      simpa using h2
    have h1 : cI w (g * g⁻¹) = 1 := by rw [mul_inv_cancel, complexComponent_map_one]
    rw [complexComponent_mul_distrib, hz, zero_mul] at h1
    have := congrFun (congrFun h1 ⟨0, hr⟩) ⟨0, hr⟩
    simp at this

def bs (w : InfinitePlace k) (y : RamanujanSelberg.G k r) : ℝ := ArtinGalois.KA.entrywiseNorm (cI w y) + ArtinGalois.KA.entrywiseNorm (cI w y⁻¹)

theorem archimedeanSize_pos (hr : 1 ≤ r) (w : InfinitePlace k) (y : RamanujanSelberg.G k r) : 0 < bs w y :=
  add_pos_of_pos_of_nonneg (matrixNorm_complexComponent_pos hr w y) (mnorm_nonneg _)

theorem bs_le_mul_bs_inv_mul (w : InfinitePlace k) (B : ℝ) (v y : RamanujanSelberg.G k r) (hv : ArtinGalois.KA.entrywiseNorm (cI w v) ≤ B ∧ ArtinGalois.KA.entrywiseNorm (cI w v⁻¹) ≤ B) :
    bs w y ≤ B * bs w (v⁻¹ * y) := by
  unfold bs
  have e1 : y = v * (v⁻¹ * y) := by group
  have e2 : y⁻¹ = (v⁻¹ * y)⁻¹ * v⁻¹ := by group
  have h1 : ArtinGalois.KA.entrywiseNorm (cI w y) ≤ B * ArtinGalois.KA.entrywiseNorm (cI w (v⁻¹ * y)) := by
    conv_lhs => rw [e1]
    rw [complexComponent_mul_distrib]
    exact (mnorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hv.1 (mnorm_nonneg _))
  have h2 : ArtinGalois.KA.entrywiseNorm (cI w y⁻¹) ≤ B * ArtinGalois.KA.entrywiseNorm (cI w (v⁻¹ * y)⁻¹) := by
    rw [e2, complexComponent_mul_distrib]
    refine (mnorm_mul_le _ _).trans ?_
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left hv.2 (mnorm_nonneg _)
  have : B * (ArtinGalois.KA.entrywiseNorm (cI w (v⁻¹ * y)) + ArtinGalois.KA.entrywiseNorm (cI w (v⁻¹ * y)⁻¹)) =
      B * ArtinGalois.KA.entrywiseNorm (cI w (v⁻¹ * y)) + B * ArtinGalois.KA.entrywiseNorm (cI w (v⁻¹ * y)⁻¹) := mul_add _ _ _
  rw [this]
  exact add_le_add h1 h2

theorem sliceArchWeight_nonneg' (K : ℝ) (a : RamanujanSelberg.G k r) : 0 ≤ SliceArchWeight K a :=
  Finset.prod_nonneg fun w _ => Real.rpow_nonneg (add_nonneg (mnorm_nonneg _) (mnorm_nonneg _)) _

theorem sliceArchWeight_eq (K : ℝ) (y : RamanujanSelberg.G k r) : SliceArchWeight K y = ∏ w : InfinitePlace k, bs w y ^ (-K) := rfl

theorem sliceArchWeight_mul_le (hr : 1 ≤ r) (K : ℝ) (hK : 0 ≤ K) (B : ℝ) (hB : 1 ≤ B) (v y : RamanujanSelberg.G k r)
    (hv : ∀ w, ArtinGalois.KA.entrywiseNorm (cI w v) ≤ B ∧ ArtinGalois.KA.entrywiseNorm (cI w v⁻¹) ≤ B) :
    SliceArchWeight K (v⁻¹ * y) ≤ (B ^ K) ^ Fintype.card (InfinitePlace k) * SliceArchWeight K y := by
  rw [sliceArchWeight_eq, sliceArchWeight_eq, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun w _ => Real.rpow_nonneg (archimedeanSize_pos hr w _).le _) fun w _ => ?_
  have hB0 : 0 < B := by linarith
  have hle : bs w y / B ≤ bs w (v⁻¹ * y) := by
    rw [div_le_iff₀ hB0, mul_comm]; exact bs_le_mul_bs_inv_mul w B v y (hv w)
  calc bs w (v⁻¹ * y) ^ (-K) ≤ (bs w y / B) ^ (-K) :=
        Real.rpow_le_rpow_of_nonpos (div_pos (archimedeanSize_pos hr w y) hB0) hle (by linarith)
    _ = B ^ K * bs w y ^ (-K) := by
        rw [Real.div_rpow (archimedeanSize_pos hr w y).le hB0.le, Real.rpow_neg hB0.le, div_inv_eq_mul, mul_comm]

omit [IsCMField k] in
theorem sliceBoundedDenominatorSet_mul (R : ℕ) (v y : RamanujanSelberg.G k r) (hv : v ∈ SliceBoundedDenominatorSet 1) (h : v⁻¹ * y ∈ SliceBoundedDenominatorSet R) : y ∈ SliceBoundedDenominatorSet R := by
  intro w i j
  have hv' : ∀ i j, Valued.v ((cpt w v).val i j) ≤ 1 ∧ Valued.v ((cpt w v⁻¹).val i j) ≤ 1 := fun i j => by
    have := hv w i j; simpa using this
  have e1 : y = v * (v⁻¹ * y) := by group
  have e2 : y⁻¹ = (v⁻¹ * y)⁻¹ * v⁻¹ := by group
  have k1 : (cpt w y).val i j = ∑ l, (cpt w v).val i l * (cpt w (v⁻¹ * y)).val l j := by
    conv_lhs => rw [e1]
    rw [map_mul (cpt w), Units.val_mul, Matrix.mul_apply]
  have k2 : (cpt w y⁻¹).val i j = ∑ l, (cpt w (v⁻¹ * y)⁻¹).val i l * (cpt w v⁻¹).val l j := by
    rw [e2, map_mul (cpt w), Units.val_mul, Matrix.mul_apply]
  constructor
  · rw [k1, Finset.mul_sum]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [mul_left_comm, map_mul]
    exact mul_le_one' (hv' i l).1 (h w l j).1
  · rw [k2, Finset.mul_sum]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [← mul_assoc, map_mul]
    exact mul_le_one' (h w i l).2 (hv' l j).2

def AbsolutePoincareWeightSum (K : ℝ) (R : ℕ) (x : RamanujanSelberg.G k r) : ENNReal :=
  ∑' a : RationalGeneralLinear k r, ENNReal.ofReal (SliceArchWeight K (a.1 * x) * (if a.1 * x ∈ SliceBoundedDenominatorSet R then 1 else 0))

theorem sliceThetaMajorant_le (hr : 1 ≤ r) (Z : Fix k r) (K : ℝ) (hK : 0 ≤ K) (B : ℝ) (hB : 1 ≤ B)
    (hU : ∀ u : AdelicUpperUnipotent k r, ∃ γ : RationalGeneralLinear k r, (∀ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (γ.1 * u.1)) ≤ B ∧
      ArtinGalois.KA.entrywiseNorm (cI w (γ.1 * u.1)⁻¹) ≤ B) ∧ γ.1 * u.1 ∈ SliceBoundedDenominatorSet 1) (R : ℕ) (x : RamanujanSelberg.G k r) :
    SliceThetaMajorant Z K R x ≤ ENNReal.ofReal ((B ^ K) ^ Fintype.card (InfinitePlace k)) * AbsolutePoincareWeightSum K R x := by
  set c : ℝ := (B ^ K) ^ Fintype.card (InfinitePlace k) with hcdef
  have hc : 0 ≤ c := pow_nonneg (Real.rpow_nonneg (by linarith) _) _
  unfold SliceThetaMajorant
  calc ∫⁻ u in Z.DU, ∑' a : RationalGeneralLinear k r, ENNReal.ofReal (SliceArchWeight K (u.1⁻¹ * a.1 * x) *
        (if u.1⁻¹ * a.1 * x ∈ SliceBoundedDenominatorSet R then 1 else 0)) ∂Z.μU
      ≤ ∫⁻ u in Z.DU, ENNReal.ofReal c * AbsolutePoincareWeightSum K R x ∂Z.μU := by
        refine lintegral_mono fun u => ?_
        obtain ⟨γ, hγ, hE⟩ := hU u
        set v := γ.1 * u.1 with hvdef
        have hre : ∀ a : RationalGeneralLinear k r, u.1⁻¹ * a.1 * x = v⁻¹ * ((γ * a).1 * x) := fun a => by
          rw [hvdef, Subgroup.coe_mul]; group
        set f : RationalGeneralLinear k r → ENNReal := fun b => ENNReal.ofReal (SliceArchWeight K (v⁻¹ * (b.1 * x)) *
          (if v⁻¹ * (b.1 * x) ∈ SliceBoundedDenominatorSet R then 1 else 0)) with hf
        have h1 : (∑' a : RationalGeneralLinear k r, ENNReal.ofReal (SliceArchWeight K (u.1⁻¹ * a.1 * x) *
            (if u.1⁻¹ * a.1 * x ∈ SliceBoundedDenominatorSet R then 1 else 0))) = ∑' a, f (γ * a) :=
          tsum_congr fun a => by rw [hf]; dsimp only; rw [hre a]
        have h2 : ∑' a, f (γ * a) = ∑' b, f b := (Equiv.mulLeft γ).tsum_eq f
        rw [h1, h2, AbsolutePoincareWeightSum, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun a => ?_
        rw [hf]; dsimp only
        rw [← ENNReal.ofReal_mul hc]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hin : v⁻¹ * (a.1 * x) ∈ SliceBoundedDenominatorSet R
        · rw [if_pos hin, if_pos (sliceBoundedDenominatorSet_mul R v _ hE hin), mul_one, mul_one]
          exact sliceArchWeight_mul_le hr K hK B hB v _ hγ
        · rw [if_neg hin, mul_zero]
          exact mul_nonneg hc (mul_nonneg (sliceArchWeight_nonneg' K _) (by split_ifs <;> norm_num))
    _ = ENNReal.ofReal c * AbsolutePoincareWeightSum K R x := by
        rw [setLIntegral_const, Z.one, mul_one]
end ArtinGaloisProofs.SliceL2Bound
