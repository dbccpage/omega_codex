import Gln.ArtinConjecture.GaloisFields.Statements.IntegrandMajorant.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Adeles.IntegrandMajorant.ComplexPlaceCoordinates
import Gln.ArtinConjecture.GaloisFields.Adeles.IntegrandMajorant.ArchimedeanNeighbourhood
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Topology Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MajorantArchimedeanBound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.SD ArtinGalois.AutomorphicHeckeAnalysis.KernelIntegralBounds

theorem real_le {d S T A C E Em κ : ℝ} {e j K q : ℕ} (hS : 1 ≤ S) (hd : 0 < d) (hC : 1 ≤ C) (hA : 0 < A) (hT : 0 ≤ T)
    {ι : Type} (s : Finset ι) (y : ι → ℝ) (hy : ∀ i ∈ s, 0 ≤ y i) (hq : K + 3 * s.card ≤ q)
    (h1 : d ≤ C * S ^ e) (h2 : d * (1 + T) ≤ C * S ^ e) (h3 : A ≤ C * (S * (1 + d⁻¹)) ^ e)
    (h4 : ∀ i ∈ s, 1 + y i ≤ C * (S * (1 + d⁻¹)) ^ e)
    (hE : ((e * q : ℕ) : ℝ) + j ≤ 2 * E) (hEm : E ≤ Em) (hκ : 2 * (e : ℝ) * Em + (e * q : ℕ) ≤ κ) :
    (d ^ 2) ^ E * (1 + T) ^ j * S ^ (-κ) ≤
      (2 * C) ^ (2 * Em) * C ^ q * (A ^ (-(K : ℝ)) * ∏ i ∈ s, (1 + y i) ^ (-3 : ℝ)) := by
  set D := C * S ^ e with hD
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hS)
  have hq1 : 1 ≤ 1 + d⁻¹ := le_add_of_nonneg_right (by positivity)
  set B := C * (S * (1 + d⁻¹)) ^ e with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS hq1))
  have hP : A ^ K * ∏ i ∈ s, (1 + y i) ^ 3 ≤ B ^ q := by
    calc A ^ K * ∏ i ∈ s, (1 + y i) ^ 3 ≤ B ^ K * ∏ _i ∈ s, B ^ 3 :=
          mul_le_mul (pow_le_pow_left₀ hA.le h3 K)
            (prod_le_prod₀ (fun i hi => pow_nonneg (by linarith [hy i hi]) 3)
              (fun i hi => pow_le_pow_left₀ (by linarith [hy i hi]) (h4 i hi) 3))
            (prod_nonneg fun i hi => pow_nonneg (by linarith [hy i hi]) 3) (by positivity)
      _ = B ^ (K + 3 * s.card) := by rw [prod_const, ← pow_mul, ← pow_add]
      _ ≤ B ^ q := pow_le_pow_right₀ hB1 hq
  have hpos : 0 < A ^ K * ∏ i ∈ s, (1 + y i) ^ 3 :=
    mul_pos (pow_pos hA K) (prod_pos fun i hi => pow_pos (by linarith [hy i hi]) 3)
  have hR : A ^ (-(K : ℝ)) * ∏ i ∈ s, (1 + y i) ^ (-3 : ℝ) = (A ^ K * ∏ i ∈ s, (1 + y i) ^ 3)⁻¹ := by
    rw [mul_inv, ← prod_inv_distrib, Real.rpow_neg hA.le, Real.rpow_natCast]
    refine congrArg _ (prod_congr rfl fun i hi => ?_)
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith [hy i hi]), Real.rpow_natCast]
  rw [hR, ← div_eq_mul_inv, le_div_iff₀ hpos]
  refine (mul_le_mul_of_nonneg_left hP (by positivity)).trans ?_
  set m := e * q with hm
  have hrest : 0 ≤ 2 * E - j - m := by linarith
  have e1 : (d ^ 2) ^ E = d ^ (2 * E - j - m) * d ^ j * d ^ m := by
    rw [← Real.rpow_natCast d 2, ← Real.rpow_mul hd.le, ← Real.rpow_natCast d j, ← Real.rpow_natCast d m,
      ← Real.rpow_add hd, ← Real.rpow_add hd]
    congr 1; push_cast; ring
  have e2 : B ^ q = C ^ q * (S ^ m * (1 + d⁻¹) ^ m) := by rw [hB, mul_pow, ← pow_mul, ← hm, mul_pow]
  have e3 : d * (1 + d⁻¹) ≤ 2 * D := by rw [mul_add, mul_inv_cancel₀ hd.ne']; linarith
  have e4 : d ^ (2 * E - j - m) * (d * (1 + T)) ^ j * (d * (1 + d⁻¹)) ^ m ≤ (2 * D) ^ (2 * Em) := by
    calc _ ≤ (2 * D) ^ (2 * E - j - m) * (2 * D) ^ j * (2 * D) ^ m := by
          refine mul_le_mul (mul_le_mul (Real.rpow_le_rpow hd.le (by linarith) hrest)
            (pow_le_pow_left₀ (by positivity) (by linarith) j) (by positivity) (by positivity))
            (pow_le_pow_left₀ (by positivity) e3 m) (by positivity) (by positivity)
      _ = (2 * D) ^ (2 * E) := by
          rw [← Real.rpow_natCast _ j, ← Real.rpow_natCast _ m, ← Real.rpow_add (by linarith),
            ← Real.rpow_add (by linarith)]
          congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have e5 : (2 * D) ^ (2 * Em) = (2 * C) ^ (2 * Em) * S ^ ((e : ℝ) * (2 * Em)) := by
    rw [hD, ← mul_assoc, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast S e,
      ← Real.rpow_mul (by linarith)]
  calc (d ^ 2) ^ E * (1 + T) ^ j * S ^ (-κ) * B ^ q
      = (d ^ (2 * E - j - m) * (d * (1 + T)) ^ j * (d * (1 + d⁻¹)) ^ m) * (C ^ q * (S ^ m * S ^ (-κ))) := by
        rw [e1, e2, mul_pow d (1 + T), mul_pow d (1 + d⁻¹)]; ring
    _ ≤ (2 * D) ^ (2 * Em) * (C ^ q * (S ^ m * S ^ (-κ))) := mul_le_mul_of_nonneg_right e4 (by positivity)
    _ = (2 * C) ^ (2 * Em) * C ^ q * S ^ ((e : ℝ) * (2 * Em) + m + -κ) := by
        rw [e5, Real.rpow_add (by linarith), Real.rpow_add (by linarith), Real.rpow_natCast]; ring
    _ ≤ (2 * C) ^ (2 * Em) * C ^ q * 1 :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hS (by linarith)) (by positivity)
    _ = _ := mul_one _

theorem one_add_sum_le {ι : Type} (s : Finset ι) (t : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ t i) :
    1 + ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 + t i) :=
  by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 : 0 ≤ ∑ i ∈ s, t i := Finset.sum_nonneg fun i hi => h i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 + t a by linarith), mul_nonneg h2 h3]

variable {k : Fld} [NumberField k] [IsCMField k]

theorem card_le (N r : ℕ) : Fintype.card (QL.InertMiddleCoordinates N r ⊕ QL.OffBlockIndex N r) ≤ 2 * N * N := by
  rw [Fintype.card_sum]
  have h1 : Fintype.card (QL.InertMiddleCoordinates N r) ≤ N * N := (Fintype.card_subtype_le _).trans (by simp)
  have h2 : Fintype.card (QL.OffBlockIndex N r) ≤ N * N := (Fintype.card_subtype_le _).trans (by simp)
  linarith

def coordinateNormAtInfinitePlace (g : GlobalChoices k) {N r : ℕ} (b : SliceIntegrationDomain g N r) (w : InfinitePlace k) : QL.InertMiddleCoordinates N r ⊕ QL.OffBlockIndex N r → ℝ :=
  Sum.elim (fun i => ‖(b.1 i).1.1 w‖) fun i => ‖(b.2 i).1 w‖

theorem exists_coord_eq_norm_entry (g : GlobalChoices k) {N r : ℕ} (b : SliceIntegrationDomain g N r) (w : InfinitePlace k) (c : QL.InertMiddleCoordinates N r ⊕ QL.OffBlockIndex N r) :
    ∃ i j, coordinateNormAtInfinitePlace g b w c = ‖cI w (uu g N r b) i j‖ := by
  have hum : IsUnit (ArtinGaloisProofs.CornerEmbeddingContinuity.um g N r b) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by rw [ArtinGaloisProofs.CornerEmbeddingContinuity.unimodular_det_eq_one]; exact isUnit_one)
  have hUv : cI w (uu g N r b) = (ArtinGaloisProofs.CornerEmbeddingContinuity.um g N r b).map (ArtinGaloisProofs.ThetaRegularity.archimedeanCoordinateHom w) := infiniteComponent_unit_eq_map w hum
  rcases c with ⟨⟨i, j⟩, h1, h2, h3⟩ | ⟨⟨i, j⟩, h1, h2, h3, h4⟩
  · refine ⟨i, j, ?_⟩
    have hn : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val := by
      refine ⟨h1, ?_, ?_⟩ <;> simp only [Fin.lt_def] at h1 <;> simp only at h2 h3 <;> omega
    simp only [coordinateNormAtInfinitePlace, Sum.elim_inl, hUv, Matrix.map_apply, ArtinGaloisProofs.CornerEmbeddingContinuity.um, Matrix.of_apply, if_neg h1.ne]
    rw [dif_pos hn, dif_pos ⟨h2, h3⟩, norm_archimedeanCoordinateHom]
  · refine ⟨i, j, ?_⟩
    simp only [coordinateNormAtInfinitePlace, Sum.elim_inr, hUv, Matrix.map_apply, ArtinGaloisProofs.CornerEmbeddingContinuity.um, Matrix.of_apply, if_neg h1.ne]
    rw [dif_pos ⟨h1, h2, h3⟩, dif_neg h4, norm_archimedeanCoordinateHom]

theorem wt_eq (g : GlobalChoices k) {N r : ℕ} (b : SliceIntegrationDomain g N r) :
    (∏ i, InfiniteComponentWeight (b.1 i).1.1) * ∏ i, InfiniteComponentWeight (b.2 i).1 =
      ∏ w : InfinitePlace k, ∏ c : QL.InertMiddleCoordinates N r ⊕ QL.OffBlockIndex N r, (1 + coordinateNormAtInfinitePlace g b w c) ^ (-3 : ℝ) := by
  simp only [Fintype.prod_sum_type, coordinateNormAtInfinitePlace, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, ArtinGalois.AutomorphicHeckeAnalysis.KernelIntegralBounds.InfiniteComponentWeight]
  congr 1 <;> exact prod_comm

theorem key (hstd : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (N : ℕ) (K : ℝ) :
    ∃ C : ℝ, ∃ e : ℕ, 1 ≤ C ∧ ∀ r : ℕ, 1 ≤ r → 2 * r ≤ N → ∀ (E Em κ : ℝ) (j : ℕ),
      ((e * (⌈max K 0⌉₊ + 6 * N * N) : ℕ) : ℝ) + j ≤ 2 * E → E ≤ Em →
      2 * (e : ℝ) * Em + (e * (⌈max K 0⌉₊ + 6 * N * N) : ℕ) ≤ κ → ∀ (a : RamanujanSelberg.G k r) (b : SliceIntegrationDomain g N r),
        abI a ^ E * (1 + ArchimedeanRowSize g N r b) ^ j * (∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (sP g N r a b)) ^ (-κ)) ≤
          (∏ _w : InfinitePlace k, (2 * C) ^ (2 * Em) * C ^ (⌈max K 0⌉₊ + 6 * N * N)) *
            (ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight (⌈max K 0⌉₊ : ℝ) a * ((∏ i, InfiniteComponentWeight (b.1 i).1.1) * ∏ i, InfiniteComponentWeight (b.2 i).1)) := by
  obtain ⟨C, e, hC, hp⟩ := place_le N
  refine ⟨C, e, hC, fun r hr h E Em κ j hE hEm hκ a b => ?_⟩
  let T : InfinitePlace k → ℝ := fun w =>
    ∑ i : Fin N, ∑ c : Fin N, if i.val < r then ‖cI w (uu g N r b) i c‖ else 0
  have hT : ∀ w, 0 ≤ T w := fun w => sum_nonneg fun i _ => sum_nonneg fun c _ => by split_ifs <;> positivity
  have hTB0 : 0 ≤ 1 + ArchimedeanRowSize g N r b := add_nonneg zero_le_one (sum_nonneg fun w _ => hT w)
  have hTB : 1 + ArchimedeanRowSize g N r b ≤ ∏ w, (1 + T w) := one_add_sum_le univ T fun w _ => hT w
  have hab : abI a ^ E = ∏ w : InfinitePlace k, (‖(cI w a).det‖ ^ 2) ^ E :=
    (Real.finsetProd_rpow _ _ (fun w _ => sq_nonneg _) _).symm
  rw [wt_eq g b, ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight, ← prod_mul_distrib, ← prod_mul_distrib, hab]
  have hκ0 : ∀ w, 0 ≤ ArtinGalois.KA.entrywiseNorm (cI w (sP g N r a b)) ^ (-κ) := fun w =>
    Real.rpow_nonneg (ArtinGaloisProofs.SliceDerivativeRegularity.mnorm_nonneg₂ _) _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTB0 hTB j)
    (prod_nonneg fun w _ => Real.rpow_nonneg (sq_nonneg _) _)) (prod_nonneg fun w _ => hκ0 w)).trans ?_
  rw [← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun w _ => mul_nonneg (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
    (pow_nonneg (by linarith [hT w]) _)) (hκ0 w)) fun w _ => ?_
  obtain ⟨hP, hS⟩ := pl1 hstd g h (by omega) a b w
  obtain ⟨h1, h2, h3, h4⟩ := hp r h _ _ _ hP hS
  rw [← ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_map_inv] at h3
  refine real_le hS (norm_pos_iff.2 hP.det) hC
    (CompatibilityTheory.add_pos (ArtinGaloisProofs.SliceDerivativeRegularity.mnorm_cI_pos₂ hr a w) (ArtinGaloisProofs.SliceDerivativeRegularity.mnorm_cI_pos₂ hr _ w)) (hT w) univ (coordinateNormAtInfinitePlace g b w)
    (fun c _ => ?_) ?_ h1 h2 h3 (fun c _ => ?_) hE hEm hκ
  · rcases c with i | i <;> exact norm_nonneg _
  · rw [card_univ]
    have := card_le N r
    nlinarith
  · obtain ⟨i, l, hil⟩ := exists_coord_eq_norm_entry g b w c
    rw [hil]; exact h4 i l

theorem sliceArchWeight_mono {r : ℕ} (hr : 1 ≤ r) {K K' : ℝ} (hK : K ≤ K') (a : RamanujanSelberg.G k r) :
    ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight K' a ≤ ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight K a := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight
  refine prod_le_prod₀ (fun w _ => Real.rpow_nonneg
    (add_nonneg (ArtinGaloisProofs.SliceDerivativeRegularity.mnorm_nonneg₂ _) (ArtinGaloisProofs.SliceDerivativeRegularity.mnorm_nonneg₂ _)) _)
    fun w _ => Real.rpow_le_rpow_of_exponent_le ?_ (by linarith)
  have h := ArtinGaloisProofs.SliceDerivativeRegularity.matrixNorm_mul_le₃ (cI w a) (cI w a⁻¹)
  rw [← ArtinGaloisProofs.SliceDerivativeRegularity.complexComponent_map_mul, mul_inv_cancel, ArtinGaloisProofs.SliceDerivativeRegularity.complexComponent_one, ArtinGaloisProofs.SliceDerivativeRegularity.matrixNorm_one] at h
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith [ArtinGaloisProofs.SliceDerivativeRegularity.mnorm_nonneg₂ (cI w a), ArtinGaloisProofs.SliceDerivativeRegularity.mnorm_nonneg₂ (cI w a⁻¹)]

theorem main : MajorantArchimedeanFactor := by
  unfold MajorantArchimedeanFactor
  intro _ _ hstd k _ _ g n _ K
  obtain ⟨C₀, e, hC₀, hk⟩ := key hstd g (2 * n + 1) K
  set K₀ := ⌈max K 0⌉₊ with hK₀
  set q := K₀ + 6 * (2 * n + 1) * (2 * n + 1) with hq
  refine ⟨((e * q : ℕ) : ℝ), fun M₀ hM₀ => ?_⟩
  let Em : ℝ := (n : ℝ) + 2 * M₀
  refine ⟨2 * (e : ℝ) * Em + (e * q : ℕ), fun κ hκ M hM hM' j hj => ?_⟩
  choose A hA hV using fun r => exists_V (k := k) r
  let P : ℝ := ∏ _w : InfinitePlace k, (2 * C₀) ^ (2 * Em) * C₀ ^ q
  have hP : 0 ≤ P := prod_nonneg fun _ _ => by positivity
  let Cr : ℕ → ℝ := fun r => P * ∏ _w : InfinitePlace k, A r ^ (K₀ : ℝ)
  have hCr : ∀ r, 0 ≤ Cr r := fun r => mul_nonneg hP (prod_nonneg fun _ _ => Real.rpow_nonneg (by linarith [hA r]) _)
  refine ⟨∑ r ∈ Icc 1 n, Cr r, fun r hr a => ?_⟩
  obtain ⟨V, hVn, hVe, hVb⟩ := hV r a
  refine ⟨V, hVn, hVe, fun a' ha' b => ?_⟩
  obtain ⟨hr1, hrn⟩ := mem_Icc.1 hr
  have hrn' : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hb := hk r hr1 (by omega) ((((2 * n + 1 : ℕ) : ℝ) - r - 1) / 2 + M) Em κ j
    (by push_cast at hM₀ ⊢; linarith) (by simp only [Em]; push_cast; linarith) hκ a' b
  have hWt : 0 ≤ (∏ i, InfiniteComponentWeight (b.1 i).1.1) * ∏ i, InfiniteComponentWeight (b.2 i).1 := by
    refine mul_nonneg (prod_nonneg fun i _ => ?_) (prod_nonneg fun i _ => ?_) <;>
      exact prod_nonneg fun w _ => Real.rpow_nonneg (by positivity) _
  have hW : ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight (K₀ : ℝ) a' ≤ (∏ _w : InfinitePlace k, A r ^ (K₀ : ℝ)) * ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight (K₀ : ℝ) a := by
    have hv := hVb a' ha'
    have := ArtinGaloisProofs.SliceDerivativeRegularity.W_mul_le hr1 (Nat.cast_nonneg K₀) (hA r) a (a'⁻¹ * a)⁻¹
      fun w => ⟨(hv w).2, by rw [inv_inv]; exact (hv w).1⟩
    rwa [show a * (a'⁻¹ * a)⁻¹ = a' by group] at this
  have hKK : K ≤ (K₀ : ℝ) := (le_max_left K 0).trans (Nat.le_ceil _)
  calc _ ≤ P * (ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight (K₀ : ℝ) a' * ((∏ i, InfiniteComponentWeight (b.1 i).1.1) * ∏ i, InfiniteComponentWeight (b.2 i).1)) := hb
    _ ≤ P * ((∏ _w : InfinitePlace k, A r ^ (K₀ : ℝ)) * ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight K a *
          ((∏ i, InfiniteComponentWeight (b.1 i).1.1) * ∏ i, InfiniteComponentWeight (b.2 i).1)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hW.trans ?_) hWt) hP
        exact mul_le_mul_of_nonneg_left (sliceArchWeight_mono hr1 hKK a)
          (prod_nonneg fun _ _ => Real.rpow_nonneg (by linarith [hA r]) _)
    _ = Cr r * (ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight K a * ((∏ i, InfiniteComponentWeight (b.1 i).1.1) * ∏ i, InfiniteComponentWeight (b.2 i).1)) := by simp only [Cr]; ring
    _ ≤ (∑ r ∈ Icc 1 n, Cr r) * (ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight K a * ((∏ i, InfiniteComponentWeight (b.1 i).1.1) * ∏ i, InfiniteComponentWeight (b.2 i).1)) :=
        mul_le_mul_of_nonneg_right (single_le_sum (fun r _ => hCr r) hr)
          (mul_nonneg (ArtinGaloisProofs.SliceDerivativeRegularity.W_nonneg _ _) hWt)
    _ = _ := by ring

end ArtinGaloisProofs.MajorantArchimedeanBound

theorem ArtinGalois.AutomorphicHeckeAnalysis.KernelIntegralBounds.kArch_holds : ArtinGalois.AutomorphicHeckeAnalysis.KernelIntegralBounds.MajorantArchimedeanFactor := ArtinGaloisProofs.MajorantArchimedeanBound.main
