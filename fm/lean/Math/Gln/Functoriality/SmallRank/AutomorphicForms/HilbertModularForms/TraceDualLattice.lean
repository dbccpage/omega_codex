import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.FourierCoefficients
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.GaussianPoissonSummation
import Gln.Functoriality.SmallRank.LFunctions.Hecke.GaussianTheta
section
open NumberField Complex Matrix Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.TorusFourierExpansion
open AutomorphicRepresentationsGL (RP reE)
section real
variable {R : Type} [Fintype R]
lemma vanish (ξ : R → ℝ) (k : ℕ) (hk : 0 < k) (B Cn : ℝ) (hB : 0 ≤ B) (hC : 0 < Cn)
    (hb : ∀ y : R → ℝ, (∀ w, 0 < y w) → Cn ≤ B / (∏ w, √(y w)) ^ k * Real.exp (2 * Real.pi * ∑ w, ξ w * y w)) :
    ∀ w, 0 < ξ w := by
  intro w0
  by_contra h
  push Not at h
  set K0 := ∑ w, |ξ w| with hK0
  set Q := B * Real.exp (2 * Real.pi * K0) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set L := Q / Cn + 1 with hL
  have hL1 : 1 ≤ L := by have : 0 ≤ Q / Cn := by positivity
                         linarith
  have hL0 : 0 < L := by linarith
  set y : R → ℝ := Function.update (fun _ => 1) w0 (L ^ 2) with hy
  have ypos (w) : 0 < y w := by
    by_cases e : w = w0
    · subst e; simp [hy]; positivity
    · simp [hy, e]
  have h1 := hb y ypos
  have h2 : ∏ w, √(y w) = L := by
    rw [Finset.prod_eq_single w0 (fun w _ e => by simp [hy, e]) (by simp)]
    simp [hy, Real.sqrt_sq hL0.le]
  have h3 : ∑ w, ξ w * y w ≤ K0 := by
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases e : w = w0
    · subst e; simp only [hy, Function.update_self]
      exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans (abs_nonneg _)
    · simp only [hy, Function.update_of_ne e, mul_one]; exact le_abs_self _
  have h4 : Real.exp (2 * Real.pi * ∑ w, ξ w * y w) ≤ Real.exp (2 * Real.pi * K0) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h5 : L ≤ L ^ k := le_self_pow₀ hL1 hk.ne'
  have h6 : B / L ^ k ≤ B / L := div_le_div_of_nonneg_left hB hL0 h5
  have h7 : Cn ≤ Q / L := by
    rw [h2] at h1
    calc Cn ≤ _ := h1
      _ ≤ B / L * Real.exp (2 * Real.pi * K0) := mul_le_mul h6 h4 (Real.exp_pos _).le (by positivity)
      _ = Q / L := by rw [hQ]; ring
  rw [le_div_iff₀ hL0] at h7
  have : Cn * L = Q + Cn := by rw [hL]; field_simp
  linarith
lemma growth (ξ : R → ℝ) (hξ : ∀ w, 0 < ξ w) (k : ℕ) (B Cn : ℝ) (hB : 0 ≤ B)
    (hb : ∀ y : R → ℝ, (∀ w, 0 < y w) → Cn ≤ B / (∏ w, √(y w)) ^ k * Real.exp (2 * Real.pi * ∑ w, ξ w * y w)) :
    Cn ≤ B * Real.exp (2 * Real.pi * Fintype.card R) * (1 + ∑ w, |ξ w|) ^ (Fintype.card R * k) := by
  have h1 := hb (fun w => (ξ w)⁻¹) fun w => inv_pos.2 (hξ w)
  have e1 : ∑ w, ξ w * (ξ w)⁻¹ = Fintype.card R := by
    simp [fun w => mul_inv_cancel₀ (hξ w).ne']
  have e2 : B / (∏ w, √(ξ w)⁻¹) ^ k = B * (∏ w, √(ξ w)) ^ k := by
    simp only [Real.sqrt_inv, Finset.prod_inv_distrib, inv_pow, div_inv_eq_mul]
  rw [e1, e2] at h1
  set S := 1 + ∑ w, |ξ w| with hS
  have hS1 : ∀ w, ξ w ≤ S := fun w => by
    have : |ξ w| ≤ ∑ w, |ξ w| := Finset.single_le_sum (f := fun w => |ξ w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w)
    have := le_abs_self (ξ w)
    linarith
  have hS0 : 1 ≤ S := by
    have : 0 ≤ ∑ w, |ξ w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have h2 : ∏ w, √(ξ w) ≤ S ^ Fintype.card R := by
    calc ∏ w, √(ξ w) ≤ ∏ w : R, S := Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun w _ => by
          rw [Real.sqrt_le_left (by linarith)]
          nlinarith [hS1 w]
      _ = _ := by simp
  have h3 : (∏ w, √(ξ w)) ^ k ≤ S ^ (Fintype.card R * k) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) h2 k
  calc Cn ≤ _ := h1
    _ ≤ B * S ^ (Fintype.card R * k) * Real.exp (2 * Real.pi * Fintype.card R) := by gcongr
    _ = _ := by ring
end real
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
theorem emb_bij : Function.Bijective fun w : RP F => (w.1.embedding : F →+* ℂ) := by
  constructor
  · intro w w' h
    refine Subtype.ext ?_
    have := congrArg InfinitePlace.mk h
    simpa using this
  · intro φ
    have hw : (InfinitePlace.mk φ).IsReal := IsTotallyReal.isReal _
    exact ⟨⟨_, hw⟩, InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 hw)⟩
theorem re_coe (w : RP F) (a : F) : ((reE w a : ℝ) : ℂ) = w.1.embedding a :=
  InfinitePlace.embedding_of_isReal_apply w.2 a
theorem tr_eq (a : F) : ((Algebra.trace ℚ F a : ℚ) : ℝ) = ∑ w : RP F, reE w a := by
  have h := trace_eq_sum_embeddings ℂ (K := ℚ) (x := a)
  rw [← (RingHom.equivRatAlgHom F ℂ).sum_comp, ← (Equiv.ofBijective _ (emb_bij (F := F))).sum_comp] at h
  have h2 : (((Algebra.trace ℚ F a : ℚ) : ℝ) : ℂ) = ((∑ w : RP F, reE w a : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [re_coe]
    simpa using h
  exact_mod_cast h2
variable (F) in
abbrev IntegralBasisIndex₃ : Type := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
def dB (j : IntegralBasisIndex₃ F) : F := (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (integralBasis F) j
lemma tr_d (i j : IntegralBasisIndex₃ F) : Algebra.trace ℚ F (dB j * integralBasis F i) = if i = j then 1 else 0 := by
  simpa [dB] using (Algebra.traceForm ℚ F).apply_dualBasis_left (traceForm_nondegenerate ℚ F) (integralBasis F) j i
def xi (N : ℕ) (n : IntegralBasisIndex₃ F → ℤ) : F := ∑ j, (n j : F) * (dB j / N)
def Mx (N : ℕ) : Matrix (RP F) (IntegralBasisIndex₃ F) ℝ := Matrix.of fun w i => reE w ((N : F) * integralBasis F i)
def Phi (N : ℕ) : (IntegralBasisIndex₃ F → ℝ) →ₗ[ℝ] (RP F → ℝ) := (Mx N).mulVecLin
lemma tr_xi (N : ℕ) (hN : 0 < N) (n : IntegralBasisIndex₃ F → ℤ) (i : IntegralBasisIndex₃ F) :
    ∑ w, reE w (xi N n) * reE w ((N : F) * integralBasis F i) = n i := by
  simp_rw [← map_mul]
  rw [← tr_eq]
  have hN' : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have : xi N n * ((N : F) * integralBasis F i) = ∑ j, (n j : ℚ) • (dB j * integralBasis F i) := by
    rw [xi, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Rat.smul_def]; push_cast; field_simp
  rw [this, map_sum]
  have e : ∑ j, Algebra.trace ℚ F ((n j : ℚ) • (dB j * integralBasis F i)) = (n i : ℚ) := by
    simp only [map_smul, tr_d, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [e]; simp
lemma hEta (N : ℕ) (hN : 0 < N) (n : IntegralBasisIndex₃ F → ℤ) (t : IntegralBasisIndex₃ F → ℝ) :
    ∑ w, reE w (xi N n) * Phi N t w = ∑ i, (n i : ℝ) * t i := by
  simp only [Phi, Mx, mulVecLin_apply, mulVec, dotProduct, of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tr_xi N hN n i, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => by ring
lemma xi_inj (N : ℕ) (hN : 0 < N) : Function.Injective (xi (F := F) N) := fun n n' h => funext fun i => by
  have a := tr_xi N hN n i
  rw [h, tr_xi N hN n' i] at a
  exact_mod_cast a.symm
lemma Phi_surj (N : ℕ) (hN : 0 < N) : Function.Surjective (Phi (F := F) N) := by
  have inj : Function.Injective (Phi (F := F) N) := (injective_iff_map_eq_zero _).2 fun t ht => funext fun j => by
    have := hEta N hN (Pi.single j 1) t
    rw [ht] at this
    simpa [Pi.single_apply] using this.symm
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 inj
  rw [Module.finrank_pi, Module.finrank_pi, ← Module.finrank_eq_card_basis (integralBasis F),
    Fintype.card_of_bijective (emb_bij (F := F)), Embeddings.card]
lemma exists_integer_basisMap_int_eq (N : ℕ) (k : IntegralBasisIndex₃ F → ℤ) : ∃ x : 𝓞 F, ∀ w, Phi N (zi k) w = reE w ((N : F) * (x : F)) := by
  refine ⟨∑ i, k i • RingOfIntegers.basis F i, fun w => ?_⟩
  simp only [Phi, Mx, mulVecLin_apply, mulVec, dotProduct, of_apply, zi]
  have : (((∑ i, k i • RingOfIntegers.basis F i : 𝓞 F)) : F) = ∑ i, (k i : F) * integralBasis F i := by
    simp [integralBasis_apply]
  rw [this, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_intCast, map_natCast]; ring
lemma exN (N : ℕ) (hN : 0 < N) : ∃ Nd : ℕ, 0 < Nd ∧ ∀ n : IntegralBasisIndex₃ F → ℤ, IsIntegral ℤ ((Nd : F) * xi N n) := by
  have h (j : IntegralBasisIndex₃ F) : ∃ y : ℤ, y ≠ 0 ∧ IsIntegral ℤ (y • (dB j / (N : F))) :=
    IsAlgebraic.exists_integral_multiple ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (Algebra.IsAlgebraic.isAlgebraic _))
  choose y hy0 hyi using h
  set Y := ∏ j, y j with hY
  have hY0 : Y ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hy0 j
  have h1 (j : IntegralBasisIndex₃ F) : IsIntegral ℤ ((Y : F) * (dB j / N)) := by
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem y (Finset.mem_univ j)
    have := (hyi j).smul e
    convert this using 1
    rw [← hY] at he
    rw [he]; simp only [zsmul_eq_mul]; push_cast; ring
  have h2 (n : IntegralBasisIndex₃ F → ℤ) : IsIntegral ℤ ((Y : F) * xi N n) := by
    rw [xi, Finset.mul_sum]
    refine IsIntegral.sum _ fun j _ => ?_
    have h3 : IsIntegral ℤ (n j : F) := by
      rw [← eq_intCast (algebraMap ℤ F) (n j)]; exact isIntegral_algebraMap
    have := h3.mul (h1 j)
    convert this using 1
    ring
  refine ⟨Y.natAbs, Int.natAbs_pos.2 hY0, fun n => ?_⟩
  rcases Int.natAbs_eq Y with e | e
  · have : ((Y.natAbs : ℕ) : F) = (Y : F) := by rw [← Int.cast_natCast, ← e]
    rw [this]; exact h2 n
  · have e' : (Y.natAbs : ℤ) = -Y := by omega
    have : ((Y.natAbs : ℕ) : F) = -(Y : F) := by rw [← Int.cast_natCast, e', Int.cast_neg]
    rw [this, neg_mul]; exact (h2 n).neg
end SolubleTowers.TorusFourierExpansion
end
end
section
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.TorusFourierExpansion
open AutomorphicRepresentationsGL (RP reE)
open SolubleTowers.H (Pos)
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
lemma norm_exponentialCharacter (η x y : RP F → ℝ) :
    ‖ExponentialCharacter η (fun w => (x w : ℂ) + y w * I)‖ = Real.exp (-(2 * Real.pi * ∑ w, η w * y w)) := by
  rw [EE_add_mul_I_eq_cexp_mul_exp, norm_mul, show 2 * (Real.pi : ℂ) * I * ((∑ w, η w * x w : ℝ) : ℂ) = ((2 * Real.pi * ∑ w, η w * x w : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
def mN (a : F) : ℝ := ‖mixedEmbedding F a‖
lemma zero_le_mN (a : F) : 0 ≤ mN a := norm_nonneg _
lemma maxAbs_pos (a : F) (h : a ≠ 0) : 0 < mN a := by
  rw [mN, norm_pos_iff]
  exact fun h0 => h (mixedEmbedding_injective F (by rw [h0, map_zero]))
lemma summable_mN_rpow_neg {b : ℝ} (hb : Module.finrank ℚ F < b) : Summable fun a : 𝓞 F => mN (a : F) ^ (-b) := ClassFieldsTheory.Th.summable_norm_mixedEmbedding_rpow_neg₂ hb
lemma maxAbs_le_of_forall_le (a : F) (s : ℝ) (hs : 0 ≤ s) (h : ∀ w : RP F, |reE w a| ≤ s) : mN a ≤ s := by
  rw [mN, Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hs).2 fun w => ?_) ((pi_norm_le_iff_of_nonneg hs).2 fun w => ?_)
  · rw [mixedEmbedding.mixedEmbedding_apply_isReal]; exact h w
  · exact absurd (IsTotallyReal.isReal w.1) (InfinitePlace.not_isReal_iff_isComplex.2 w.2)
end
lemma exp_beats (c u S : ℝ) (m : ℕ) (hc : 0 < c) (hu : u = 1 + S) (hS : 0 ≤ S) :
    u ^ m * Real.exp (-(c * S)) ≤ m.factorial / c ^ m * Real.exp c := by
  have h := Real.pow_div_factorial_le_exp (x := c * u) (by subst hu; positivity) m
  have hf : (0 : ℝ) < m.factorial := by positivity
  have e : Real.exp (c * u) = Real.exp c * Real.exp (c * S) := by rw [← Real.exp_add, hu]; ring_nf
  rw [e, div_le_iff₀ hf, mul_pow] at h
  have hE : Real.exp (-(c * S)) * Real.exp (c * S) = 1 := by rw [← Real.exp_add]; simp
  have hcm : 0 < c ^ m := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hcm]
  have h0 : 0 < Real.exp (-(c * S)) := Real.exp_pos _
  calc u ^ m * Real.exp (-(c * S)) * c ^ m = (c ^ m * u ^ m) * Real.exp (-(c * S)) := by ring
    _ ≤ (Real.exp c * Real.exp (c * S) * m.factorial) * Real.exp (-(c * S)) := mul_le_mul_of_nonneg_right h h0.le
    _ = m.factorial * Real.exp c * (Real.exp (-(c * S)) * Real.exp (c * S)) := by ring
    _ = _ := by rw [hE, mul_one]
lemma summable_norm_mul_exponentialCharacter (N Nd : ℕ) (hN : 0 < N) (hNd : 0 < Nd) (hint : ∀ n : IntegralBasisIndex₃ F → ℤ, IsIntegral ℤ ((Nd : F) * xi N n))
    (C : (IntegralBasisIndex₃ F → ℤ) → ℂ) (A : ℕ) (Cc : ℝ) (hCc : 0 ≤ Cc) (hp : ∀ n, C n ≠ 0 → Pos (xi N n))
    (hg : ∀ n, ‖C n‖ ≤ Cc * (1 + ∑ w, |reE w (xi N n)|) ^ A) (x y : RP F → ℝ) (hy : ∀ w, 0 < y w) :
    Summable fun n => ‖C n * ExponentialCharacter (fun w => reE w (xi N n)) fun w => (x w : ℂ) + y w * I‖ := by
  obtain ⟨w1⟩ : Nonempty (InfinitePlace F) := inferInstance
  have : Nonempty (RP F) := ⟨⟨w1, IsTotallyReal.isReal w1⟩⟩
  obtain ⟨w0, hw0⟩ := Finite.exists_min y
  set δ := y w0 with hδ
  have hδ0 : 0 < δ := hy w0
  have ex (n : IntegralBasisIndex₃ F → ℤ) : ∃ a : 𝓞 F, algebraMap (𝓞 F) F a = (Nd : F) * xi N n :=
    (IsIntegralClosure.isIntegral_iff (A := 𝓞 F)).1 (hint n)
  choose a ha using ex
  have hNd' : (Nd : F) ≠ 0 := by exact_mod_cast hNd.ne'
  have ainj : Function.Injective a := fun n n' e => xi_inj N hN (mul_left_cancel₀ hNd' (by rw [← ha, ← ha, e]))
  set b : ℕ := Module.finrank ℚ F + 1 with hb
  have hsum := (summable_mN_rpow_neg (F := F) (b := (b : ℝ)) (by rw [hb]; push_cast; linarith)).comp_injective ainj
  set c := 2 * Real.pi * δ with hc
  have hc0 : 0 < c := by positivity
  set K := ((A + b).factorial : ℝ) / c ^ (A + b) * Real.exp c with hK
  have hK0 : 0 ≤ K := by positivity
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hsum.mul_left (Cc * K * (Nd : ℝ) ^ b))
  simp only [Function.comp]
  have hT0 : 0 ≤ mN (a n : F) ^ (-(b : ℝ)) := Real.rpow_nonneg (zero_le_mN _) _
  by_cases hC : C n = 0
  · rw [hC, zero_mul, norm_zero]; exact mul_nonneg (mul_nonneg (mul_nonneg hCc hK0) (by positivity)) hT0
  have hP := hp n hC
  rw [norm_mul, norm_exponentialCharacter]
  set ξ : RP F → ℝ := fun w => reE w (xi N n) with hξ
  set S := ∑ w, |ξ w| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set u := 1 + S with hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have e1 : δ * S ≤ ∑ w, ξ w * y w := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [abs_of_pos (hP w), mul_comm]
    exact mul_le_mul_of_nonneg_left (hw0 w) (hP w).le
  have e2 : Real.exp (-(2 * Real.pi * ∑ w, ξ w * y w)) ≤ Real.exp (-(c * S)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left e1 (by positivity)
  have e3 := exp_beats c u S (A + b) hc0 hu hS0
  set T := mN (a n : F) with hT
  have aF : ((a n : 𝓞 F) : F) = (Nd : F) * xi N n := ha n
  have hTu : T ≤ Nd * u := by
    refine maxAbs_le_of_forall_le _ _ (by positivity) fun w => ?_
    rw [aF, map_mul, map_natCast, abs_mul, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : |ξ w| ≤ S := Finset.single_le_sum (f := fun w => |ξ w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w)
    linarith
  have hTp : 0 < T := by
    refine maxAbs_pos _ fun h1 => ?_
    rw [aF] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left hNd'
    have h3 := hP ⟨w1, IsTotallyReal.isReal w1⟩
    rw [h2, map_zero] at h3
    exact lt_irrefl _ h3
  have e4 : T ^ (-(b : ℝ)) = (T ^ b)⁻¹ := by rw [Real.rpow_neg hTp.le, Real.rpow_natCast]
  show ‖C n‖ * Real.exp (-(2 * Real.pi * ∑ w, ξ w * y w)) ≤ Cc * K * (Nd : ℝ) ^ b * T ^ (-(b : ℝ))
  rw [e4]
  have hTb : T ^ b ≤ (Nd : ℝ) ^ b * u ^ b := by rw [← mul_pow]; exact pow_le_pow_left₀ hTp.le hTu b
  have hTb0 : 0 < T ^ b := by positivity
  have hE0 : 0 ≤ Real.exp (-(c * S)) := (Real.exp_pos _).le
  have e5 : u ^ A * Real.exp (-(c * S)) * T ^ b ≤ K * (Nd : ℝ) ^ b := by
    calc u ^ A * Real.exp (-(c * S)) * T ^ b ≤ u ^ A * Real.exp (-(c * S)) * ((Nd : ℝ) ^ b * u ^ b) :=
          mul_le_mul_of_nonneg_left hTb (by positivity)
      _ = (u ^ (A + b) * Real.exp (-(c * S))) * (Nd : ℝ) ^ b := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e3 (by positivity)
  calc ‖C n‖ * Real.exp (-(2 * Real.pi * ∑ w, ξ w * y w)) ≤ (Cc * u ^ A) * Real.exp (-(c * S)) :=
        mul_le_mul (hg n) e2 (Real.exp_pos _).le (by positivity)
    _ = Cc * (u ^ A * Real.exp (-(c * S)) * T ^ b) * (T ^ b)⁻¹ := by field_simp
    _ ≤ Cc * (K * (Nd : ℝ) ^ b) * (T ^ b)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e5 hCc) (by positivity)
    _ = _ := by ring
end SolubleTowers.TorusFourierExpansion
end
end
section
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.H
open AutomorphicRepresentationsGL (RP reE)
open SolubleTowers.TorusFourierExpansion
theorem qExp : CuspidalFourierExpansion := by
  intro F _ _ _ f k N B hN fc fh fp hB hk
  obtain ⟨C, hb, hsum⟩ := torus_main (Phi (F := F) N) (Phi_surj N hN) (fun n w => reE w (xi N n)) (hEta N hN) f fc fh (fun k' z hz => by
    obtain ⟨x, hx⟩ := exists_integer_basisMap_int_eq (F := F) N k'
    simpa [hx] using fp x z hz)
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB (fun _ => I) fun _ => by simp)
  have bd (n) (y : RP F → ℝ) (hy : ∀ w, 0 < y w) :
      ‖C n‖ ≤ B / (∏ w, √(y w)) ^ k * Real.exp (2 * Real.pi * ∑ w, reE w (xi N n) * y w) := by
    refine hb n y _ hy fun x => ?_
    have h := hB (fun w => (x w : ℂ) + y w * I) (fun w => by simpa using hy w)
    have pos : 0 < (∏ w, √(y w)) ^ k := pow_pos (Finset.prod_pos fun w _ => Real.sqrt_pos.2 (hy w)) _
    rw [le_div_iff₀ pos]
    simpa using h
  have hpos (n) (h : C n ≠ 0) : Pos (xi N n) :=
    vanish (fun w => reE w (xi N n)) k hk B ‖C n‖ hB0 (norm_pos_iff.2 h) (bd n)
  have inj := xi_inj (F := F) N hN
  set c : F → ℂ := Function.extend (xi N) C 0 with hc
  have cx (n) : c (xi N n) = C n := inj.extend_apply C 0 n
  have c0 (ξ : F) (h : c ξ ≠ 0) : ∃ n, xi N n = ξ := by
    by_contra h'
    exact h (Function.extend_apply' _ _ _ h')
  obtain ⟨Nd, hNd, hint⟩ := exN (F := F) N hN
  have gw (n) : ‖C n‖ ≤ B * Real.exp (2 * Real.pi * Fintype.card (RP F)) * (1 + ∑ w, |reE w (xi N n)|) ^ (Fintype.card (RP F) * k) := by
    by_cases h : C n = 0
    · rw [h, norm_zero]
      have : 0 ≤ 1 + ∑ w, |reE w (xi N n)| := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      positivity
    · exact growth (fun w => reE w (xi N n)) (hpos n h) k B ‖C n‖ hB0 (bd n)
  have gr : HasPolynomialGrowthCoeffs c := by
    refine ⟨Nd, Fintype.card (RP F) * k, B * Real.exp (2 * Real.pi * Fintype.card (RP F)), hNd, fun ξ => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨n, rfl⟩ := c0 ξ h
      rw [cx] at h
      exact ⟨Or.inr (hpos n h), hint n⟩
    · by_cases h : c ξ = 0
      · rw [h, norm_zero]
        have : 0 ≤ 1 + ∑ w, |reE w ξ| := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        positivity
      · obtain ⟨n, rfl⟩ := c0 ξ h
        rw [cx] at h ⊢
        exact gw n
  refine ⟨c, gr, ?_, fun z hz => ?_⟩
  · by_contra h
    obtain ⟨n, hn⟩ := c0 0 h
    rw [← hn, cx] at h
    have hp := hpos n h
    rw [hn] at hp
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    simpa using hp ⟨w, IsTotallyReal.isReal w⟩
  · have e : z = fun w => (((z w).re : ℝ) : ℂ) + ((z w).im : ℝ) * I := funext fun w => (re_add_im _).symm
    have sm' := summable_norm_mul_exponentialCharacter N Nd hN hNd hint C (Fintype.card (RP F) * k) (B * Real.exp (2 * Real.pi * Fintype.card (RP F))) (by positivity)
      hpos gw (fun w => (z w).re) (fun w => (z w).im) hz
    have hs := hsum _ _ hz sm'
    rw [← e] at hs
    have sup : Function.support (fun ξ => c ξ * ee ξ z) ⊆ Set.range (xi N) := fun ξ h => c0 ξ (left_ne_zero_of_mul h)
    rw [ser, ← inj.tsum_eq sup, ← hs.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [cx]; rfl
end SolubleTowers.H
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.FieldIsomorphismTransport
variable {G : Type} [Group G] (H : Subgroup G) (ψ : H →* ℂˣ) (s : G)
def ez (g : G) : ℂ := if h : g ∈ H then ((ψ ⟨g, h⟩ : ℂˣ) : ℂ) else 0
variable {H}
theorem ez_of_mem {g : G} (h : g ∈ H) : ez H ψ g = ((ψ ⟨g, h⟩ : ℂˣ) : ℂ) := dif_pos h
theorem ez_of_notMem {g : G} (h : g ∉ H) : ez H ψ g = 0 := dif_neg h
theorem extendZero_mul₃ {a b : G} (ha : a ∈ H) (hb : b ∈ H) : ez H ψ (a * b) = ez H ψ a * ez H ψ b := by
  rw [ez_of_mem ψ ha, ez_of_mem ψ hb, ez_of_mem ψ (H.mul_mem ha hb), ← Units.val_mul, ← map_mul]; rfl
theorem extendZero_one : ez H ψ 1 = 1 := by
  rw [ez_of_mem ψ H.one_mem]
  exact congrArg Units.val (map_one ψ)
variable {s}
theorem extendZero_mul_add_of_index_two (h2 : H.index = 2) (hs : s ∉ H) (a b : G) :
    ez H ψ a * ez H ψ b + ez H ψ (a * s⁻¹) * ez H ψ (s * b) = ez H ψ (a * b) := by
  have hs' : s⁻¹ ∉ H := fun h => hs (by simpa using H.inv_mem h)
  have e1 : a * s⁻¹ ∈ H ↔ a ∉ H := by
    rw [Subgroup.mul_mem_iff_of_index_two h2]; tauto
  have e2 : s * b ∈ H ↔ b ∉ H := by
    rw [Subgroup.mul_mem_iff_of_index_two h2]; tauto
  have e3 : a * b ∈ H ↔ (a ∈ H ↔ b ∈ H) := Subgroup.mul_mem_iff_of_index_two h2
  by_cases ha : a ∈ H <;> by_cases hb : b ∈ H
  · rw [extendZero_mul₃ ψ ha hb, ez_of_notMem ψ (by tauto : a * s⁻¹ ∉ H)]; simp
  · rw [ez_of_notMem ψ hb, ez_of_notMem ψ (by tauto : a * s⁻¹ ∉ H), ez_of_notMem ψ (by tauto : a * b ∉ H)]; simp
  · rw [ez_of_notMem ψ ha, ez_of_notMem ψ (by tauto : s * b ∉ H), ez_of_notMem ψ (by tauto : a * b ∉ H)]; simp
  · rw [ez_of_notMem ψ ha, ← extendZero_mul₃ ψ (e1.2 ha) (e2.2 hb)]; simp [mul_assoc]
def mt (s g : G) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ez H ψ g, ez H ψ (g * s⁻¹); ez H ψ (s * g), ez H ψ (s * g * s⁻¹)]
theorem inducedMatrix_one₄ (h2 : H.index = 2) (hs : s ∉ H) : mt ψ s 1 = 1 := by
  have hs' : s⁻¹ ∉ H := fun h => hs (by simpa using H.inv_mem h)
  have o := extendZero_one (H := H) ψ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mt, o, ez_of_notMem ψ hs, ez_of_notMem ψ hs']
theorem inducedMatrix_mul₅ (h2 : H.index = 2) (hs : s ∉ H) (a b : G) : mt ψ s (a * b) = mt ψ s a * mt ψ s b := by
  have e := extendZero_mul_add_of_index_two ψ h2 hs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mt, Matrix.mul_apply, Fin.sum_univ_two]
  · exact (e a b).symm
  · simpa [mul_assoc] using (e a (b * s⁻¹)).symm
  · simpa [mul_assoc] using (e (s * a) b).symm
  · simpa [mul_assoc] using (e (s * a) (b * s⁻¹)).symm
def ind (h2 : H.index = 2) (hs : s ∉ H) : G →* GL (Fin 2) ℂ :=
  MonoidHom.toHomUnits { toFun := mt ψ s, map_one' := inducedMatrix_one₄ ψ h2 hs, map_mul' := inducedMatrix_mul₅ ψ h2 hs }
theorem ind_val (h2 : H.index = 2) (hs : s ∉ H) (g : G) : (ind ψ h2 hs g).val = mt ψ s g := rfl
theorem conj_mem (h2 : H.index = 2) {g : G} (hg : g ∈ H) : s * g * s⁻¹ ∈ H :=
  (Subgroup.normal_of_index_eq_two h2).conj_mem g hg s
theorem off_in (h2 : H.index = 2) (hs : s ∉ H) {g : G} (hg : g ∈ H) : ez H ψ (g * s⁻¹) = 0 ∧ ez H ψ (s * g) = 0 := by
  have hs' : s⁻¹ ∉ H := fun h => hs (by simpa using H.inv_mem h)
  refine ⟨ez_of_notMem ψ ?_, ez_of_notMem ψ ?_⟩ <;> rw [Subgroup.mul_mem_iff_of_index_two h2] <;> tauto
theorem ind_in (h2 : H.index = 2) (hs : s ∉ H) {g : G} (hg : g ∈ H) :
    (ind ψ h2 hs g).val.trace = ez H ψ g + ez H ψ (s * g * s⁻¹) ∧
    (ind ψ h2 hs g).val.det = ez H ψ g * ez H ψ (s * g * s⁻¹) := by
  obtain ⟨a, b⟩ := off_in ψ h2 hs hg
  rw [ind_val, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp [mt, a, b]
theorem ind_out (h2 : H.index = 2) (hs : s ∉ H) {g : G} (hg : g ∉ H) :
    (ind ψ h2 hs g).val.trace = 0 ∧ (ind ψ h2 hs g).val.det = -ez H ψ (g * g) := by
  have hs' : s⁻¹ ∉ H := fun h => hs (by simpa using H.inv_mem h)
  have a : g * s⁻¹ ∈ H := by rw [Subgroup.mul_mem_iff_of_index_two h2]; tauto
  have b : s * g ∈ H := by rw [Subgroup.mul_mem_iff_of_index_two h2]; tauto
  have c : s * g * s⁻¹ ∉ H := fun h => hg (by
    have := conj_mem (s := s⁻¹) h2 h
    simpa [mul_assoc] using this)
  have d := extendZero_mul₃ ψ a b
  rw [show g * s⁻¹ * (s * g) = g * g by group] at d
  rw [ind_val, Matrix.trace_fin_two, Matrix.det_fin_two, d]
  simp [mt, ez_of_notMem ψ hg, ez_of_notMem ψ c]
theorem ind_irr (h2 : H.index = 2) (hs : s ∉ H) {h : G} (hh : h ∈ H) (e : ez H ψ h ≠ ez H ψ (s * h * s⁻¹))
    (W : Submodule ℂ (Fin 2 → ℂ)) (hW : ∀ σ, ∀ y ∈ W, (ind ψ h2 hs σ).val *ᵥ y ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases b0 : W = ⊥
  · exact Or.inl b0
  refine Or.inr ?_
  obtain ⟨y, yW, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot b0
  obtain ⟨o1, o2⟩ := off_in ψ h2 hs hh
  have hs' : s⁻¹ ∉ H := fun h => hs (by simpa using H.inv_mem h)
  have ss : s * s ∈ H := by rw [Subgroup.mul_mem_iff_of_index_two h2]
  set a := ez H ψ h
  set b := ez H ψ (s * h * s⁻¹)
  set u := ez H ψ (s * s)
  have u0 : u ≠ 0 := by
    show ez H ψ (s * s) ≠ 0
    rw [ez_of_mem ψ ss]; exact Units.ne_zero _
  have s1 := extendZero_one (H := H) ψ
  have mh : ∀ x : Fin 2 → ℂ, (ind ψ h2 hs h).val *ᵥ x = ![a * x 0, b * x 1] := fun x => by
    ext i; fin_cases i <;> simp [ind_val, mt, mulVec, dotProduct, Fin.sum_univ_two, o1, o2, a, b]
  have ms : ∀ x : Fin 2 → ℂ, (ind ψ h2 hs s).val *ᵥ x = ![x 1, u * x 0] := fun x => by
    ext i; fin_cases i <;> simp [ind_val, mt, mulVec, dotProduct, Fin.sum_univ_two, ez_of_notMem ψ hs, s1, u]
  have ne : ∀ (c : ℂ) (x : Fin 2 → ℂ), c ≠ 0 → c • x ∈ W → x ∈ W := fun c x c0 m => by
    simpa [smul_smul, c0] using W.smul_mem c⁻¹ m
  have e0 : y 0 ≠ 0 → (![1, 0] : Fin 2 → ℂ) ∈ W := fun y1 => by
    have m := W.sub_mem (hW h y yW) (W.smul_mem b yW)
    rw [mh] at m
    refine ne ((a - b) * y 0) _ (mul_ne_zero (sub_ne_zero.2 e) y1) ?_
    convert m using 1
    ext i; fin_cases i <;> simp; ring
  have e1 : y 1 ≠ 0 → (![0, 1] : Fin 2 → ℂ) ∈ W := fun y1 => by
    have m := W.sub_mem (hW h y yW) (W.smul_mem a yW)
    rw [mh] at m
    refine ne ((b - a) * y 1) _ (mul_ne_zero (sub_ne_zero.2 e.symm) y1) ?_
    convert m using 1
    ext i; fin_cases i <;> simp; ring
  have f0 : (![1, 0] : Fin 2 → ℂ) ∈ W → (![0, 1] : Fin 2 → ℂ) ∈ W := fun m => by
    have := hW s _ m
    rw [ms] at this
    refine ne u _ u0 ?_
    convert this using 1
    ext i; fin_cases i <;> simp
  have f1 : (![0, 1] : Fin 2 → ℂ) ∈ W → (![1, 0] : Fin 2 → ℂ) ∈ W := fun m => by
    have := hW s _ m
    rw [ms] at this
    convert this using 1
    ext i; fin_cases i <;> simp
  have both : (![1, 0] : Fin 2 → ℂ) ∈ W ∧ (![0, 1] : Fin 2 → ℂ) ∈ W := by
    by_cases y1 : y 0 = 0
    · have : y 1 ≠ 0 := fun y2 => y0 (by ext i; fin_cases i <;> simp [y1, y2])
      exact ⟨f1 (e1 this), e1 this⟩
    · exact ⟨e0 y1, f0 (e0 y1)⟩
  refine eq_top_iff.2 fun x _ => ?_
  have := W.add_mem (W.smul_mem (x 0) both.1) (W.smul_mem (x 1) both.2)
  convert this using 1
  ext i; fin_cases i <;> simp
theorem solv_of {X : Type} [Group X] (ρ : G →* X) (h2 : H.index = 2) (hc : ∀ a ∈ H, ∀ b ∈ H, ρ a * ρ b = ρ b * ρ a) :
    Group.IsSolvable ρ.range := by
  have c1 : commutator G ≤ H := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [commutatorElement_def]
    simp only [Subgroup.mul_mem_iff_of_index_two h2, inv_mem_iff]
    tauto
  have c2 : ⁅H, H⁆ ≤ ρ.ker := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    rw [commutatorElement_def, MonoidHom.mem_ker]
    simp only [map_mul, map_inv]
    rw [hc a ha b hb]; group
  refine ⟨2, ?_⟩
  rw [← map_derivedSeries_eq ρ.rangeRestrict_surjective, Subgroup.map_eq_bot_iff, MonoidHom.ker_rangeRestrict]
  refine le_trans ?_ c2
  show ⁅⁅(⊤ : Subgroup G), ⊤⁆, ⁅(⊤ : Subgroup G), ⊤⁆⁆ ≤ _
  exact Subgroup.commutator_mono c1 c1
theorem ind_solv (h2 : H.index = 2) (hs : s ∉ H) : Group.IsSolvable (ind ψ h2 hs).range :=
  solv_of _ h2 fun a ha b hb => Units.ext (by
    obtain ⟨a1, a2⟩ := off_in ψ h2 hs ha
    obtain ⟨b1, b2⟩ := off_in ψ h2 hs hb
    simp only [Units.val_mul, ind_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mt, Matrix.mul_apply, Fin.sum_univ_two, a1, a2, b1, b2, mul_comm])
theorem ind_ker (h2 : H.index = 2) (hs : s ∉ H) {U : Subgroup G} (hU : U ≤ H)
    (h1 : ∀ u ∈ U, ez H ψ u = 1 ∧ ez H ψ (s * u * s⁻¹) = 1) : U ≤ (ind ψ h2 hs).ker := fun u hu => by
  obtain ⟨a, b⟩ := off_in ψ h2 hs (hU hu)
  rw [MonoidHom.mem_ker]
  refine Units.ext ?_
  rw [ind_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mt, a, b, h1 u hu]
end SolubleTowers.FieldIsomorphismTransport
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.FieldIsomorphismTransport
open SolubleTowers.H
section rd
variable {k : Type} [Field k] (red : ComplexAlgebraicIntegers →+* k)
theorem reduction_of_isIntegral {x : ℂ} (h : IsIntegral ℤ x) : rd red x = red ⟨x, h⟩ := dif_pos h
theorem reduction_mul₄ {x y : ℂ} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) : rd red (x * y) = rd red x * rd red y := by
  rw [reduction_of_isIntegral red hx, reduction_of_isIntegral red hy, reduction_of_isIntegral red (hx.mul hy), ← map_mul]; rfl
theorem reduction_add₂ {x y : ℂ} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) : rd red (x + y) = rd red x + rd red y := by
  rw [reduction_of_isIntegral red hx, reduction_of_isIntegral red hy, reduction_of_isIntegral red (hx.add hy), ← map_add]; rfl
theorem reduction_neg₂ {x : ℂ} (hx : IsIntegral ℤ x) : rd red (-x) = -rd red x := by
  rw [reduction_of_isIntegral red hx, reduction_of_isIntegral red hx.neg, ← map_neg]; rfl
theorem reduction_one₃ : rd red 1 = 1 := by
  rw [reduction_of_isIntegral red isIntegral_one, ← map_one red]; rfl
theorem reduction_zero₄ : rd red 0 = 0 := by
  rw [reduction_of_isIntegral red isIntegral_zero, ← map_zero red]; rfl
theorem rd_neg_one : rd red (-1) = -1 := by rw [reduction_neg₂ red isIntegral_one, reduction_one₃]
end rd
theorem int_of_pow {x : ℂ} {n : ℕ} (n0 : n ≠ 0) (h : x ^ n = 1) : IsIntegral ℤ x :=
  IsIntegral.of_pow (Nat.pos_of_ne_zero n0) (by rw [h]; exact isIntegral_one)
section gal
variable {F : Type} [Field F] [NumberField F]
theorem conj_sq {φ : AlgebraicClosure F →+* ℂ} {c : Gal(AlgebraicClosure F/F)} (h : ComplexEmbedding.IsConj φ c) : c * c = 1 := by
  ext x
  apply φ.injective
  have e : ∀ y, φ (c y) = (starRingEnd ℂ) (φ y) := fun y => (DFunLike.congr_fun h y).symm
  show φ (c (c x)) = φ x
  rw [e, e]; simp
theorem ex_d {H : Subgroup Gal(AlgebraicClosure F/F)} {s : Gal(AlgebraicClosure F/F)} (h2 : H.index = 2) (hs : s ∉ H) (ho : IsOpen (H : Set Gal(AlgebraicClosure F/F))) :
    ∃ d : AlgebraicClosure F, d ≠ 0 ∧ s d = -d ∧ ∀ h ∈ H, h d = d := by
  have hcl : IsClosed (H : Set Gal(AlgebraicClosure F/F)) := H.isClosed_of_isOpen ho
  let C : ClosedSubgroup Gal(AlgebraicClosure F/F) := ⟨H, hcl⟩
  have e : (IntermediateField.fixedField H).fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField C
  have hn := Subgroup.normal_of_index_eq_two h2
  have ss : s * s ∈ H := by rw [Subgroup.mul_mem_iff_of_index_two h2]
  obtain ⟨x, hx⟩ : ∃ x : IntermediateField.fixedField H, s (x : AlgebraicClosure F) ≠ x := by
    by_contra hc
    push Not at hc
    exact hs (e ▸ (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => hc ⟨y, hy⟩)
  have fx : ∀ h ∈ H, h (x : AlgebraicClosure F) = x := fun h hh => x.2 ⟨h, hh⟩
  refine ⟨s x - x, sub_ne_zero.2 hx, ?_, fun h hh => ?_⟩
  · rw [map_sub]
    have : s (s (x : AlgebraicClosure F)) = x := fx _ ss
    rw [this]; ring
  · have h' : s⁻¹ * h * s ∈ H := by simpa using hn.conj_mem h hh s⁻¹
    have : h (s (x : AlgebraicClosure F)) = s x := by
      have := fx _ h'
      have e2 : s ((s⁻¹ * h * s) (x : AlgebraicClosure F)) = h (s x) := by
        show s (s⁻¹ (h (s x))) = _
        simp
      rw [← e2, this]
    rw [map_sub, this, fx h hh]
def xi (H : Subgroup Gal(AlgebraicClosure F/F)) (b : AlgebraicClosure F) (hb : b ≠ 0) (hh : ∀ h : Gal(AlgebraicClosure F/F), h ∈ H → h b = b ∨ h b = -b) : H →* ℂˣ where
  toFun h := if h.1 b = b then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    have n : b ≠ -b := fun e => hb (by
      have : (2 : AlgebraicClosure F) * b = 0 := by linear_combination e
      simpa using this)
    have nn : -b ≠ b := fun e => n e.symm
    show (if (x.1 * y.1) b = b then (1 : ℂˣ) else -1) = _
    have m : (x.1 * y.1) b = x.1 (y.1 b) := rfl
    rcases hh _ x.2 with a | a <;> rcases hh _ y.2 with c | c <;> simp [m, a, c, n, nn, map_neg]
theorem xi_conj {d b : AlgebraicClosure F} (hd : d ≠ 0) (bb : b * b = d) {φ : AlgebraicClosure F →+* ℂ} {c : Gal(AlgebraicClosure F/F)} (hc : ComplexEmbedding.IsConj φ c)
    (cd : c d = d) : ∃ r : ℝ, φ d = r ∧ r ≠ 0 ∧ (c b = b ↔ 0 < r) := by
  have e : ∀ y, φ (c y) = (starRingEnd ℂ) (φ y) := fun y => (DFunLike.congr_fun hc y).symm
  have cj : (starRingEnd ℂ) (φ d) = φ d := by rw [← e, cd]
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 cj
  have r0 : r ≠ 0 := fun h => hd (φ.injective (by rw [hr, h]; simp))
  have sq : φ b * φ b = r := by rw [← map_mul, bb, hr]
  refine ⟨r, hr, r0, fun h => ?_, fun h => ?_⟩
  · have : (starRingEnd ℂ) (φ b) = φ b := by rw [← e, h]
    obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.1 this
    rw [hx] at sq
    have s2 : x * x = r := by exact_mod_cast sq
    have x0 : x ≠ 0 := fun h => r0 (by rw [← s2, h]; simp)
    rw [← s2]; exact mul_self_pos.2 x0
  · apply φ.injective
    rw [e]
    have q : (√r : ℝ) * √r = r := Real.mul_self_sqrt h.le
    have f : (φ b - (√r : ℝ)) * (φ b + (√r : ℝ)) = 0 := by
      have : (((√r : ℝ) : ℂ)) * ((√r : ℝ) : ℂ) = r := by exact_mod_cast q
      linear_combination sq - this
    rcases mul_eq_zero.1 f with f | f
    · rw [sub_eq_zero.1 f]; simp
    · rw [eq_neg_of_add_eq_zero_left f]; simp
theorem xi_odd {H : Subgroup Gal(AlgebraicClosure F/F)} {s : Gal(AlgebraicClosure F/F)} {d b : AlgebraicClosure F} (hd : d ≠ 0) (sd : s d = -d) (fd : ∀ h : Gal(AlgebraicClosure F/F), h ∈ H → h d = d) (bb : b * b = d)
    (hb : b ≠ 0) (hh : ∀ h : Gal(AlgebraicClosure F/F), h ∈ H → h b = b ∨ h b = -b) {φ : AlgebraicClosure F →+* ℂ} {c : Gal(AlgebraicClosure F/F)} (hc : ComplexEmbedding.IsConj φ c)
    (cH : c ∈ H) (cH' : s * c * s⁻¹ ∈ H) : xi H b hb hh ⟨c, cH⟩ * xi H b hb hh ⟨_, cH'⟩ = -1 := by
  have e : ∀ y, φ (c y) = (starRingEnd ℂ) (φ y) := fun y => (DFunLike.congr_fun hc y).symm
  let φ' : AlgebraicClosure F →+* ℂ := φ.comp (s⁻¹ : Gal(AlgebraicClosure F/F)).toRingEquiv.toRingHom
  have φa : ∀ y, φ' y = φ ((s⁻¹ : Gal(AlgebraicClosure F/F)) y) := fun y => rfl
  have hc' : ComplexEmbedding.IsConj φ' (s * c * s⁻¹) := RingHom.ext fun y => by
    show (starRingEnd ℂ) (φ' y) = φ' ((s * c * s⁻¹) y)
    rw [φa, φa, ← e]
    congr 1
    show _ = s⁻¹ (s (c (s⁻¹ y)))
    simp
  have si : (s⁻¹ : Gal(AlgebraicClosure F/F)) d = -d := by
    have : (s⁻¹ : Gal(AlgebraicClosure F/F)) (s d) = d := by
      show (s⁻¹ * s) d = d
      simp
    rw [sd, map_neg] at this
    exact neg_eq_iff_eq_neg.1 this
  obtain ⟨r, hr, r0, h1⟩ := xi_conj hd bb hc (fd _ cH)
  obtain ⟨r', hr', r0', h2⟩ := xi_conj hd bb hc' (fd _ cH')
  have rr : r' = -r := by
    have : (r' : ℂ) = -r := by rw [← hr', φa, si, map_neg, hr]
    exact_mod_cast this
  have v : ∀ g : H, xi H b hb hh g = if g.1 b = b then 1 else -1 := fun _ => rfl
  rw [v, v]
  rcases lt_or_gt_of_ne r0 with l | l
  · have a1 : ¬ c b = b := fun h => absurd (h1.1 h) (by linarith)
    have a2 : (s * c * s⁻¹) b = b := h2.2 (by linarith)
    simp [a1, a2]
  · have a1 : c b = b := h1.2 l
    have a2 : ¬ (s * c * s⁻¹) b = b := fun h => absurd (h2.1 h) (by linarith)
    show (if c b = b then (1 : ℂˣ) else -1) * (if (s * c * s⁻¹) b = b then 1 else -1) = -1
    rw [if_pos a1, if_neg a2, one_mul]
omit [NumberField F] in
theorem fix_open (x : AlgebraicClosure F) : IsOpen ((IntermediateField.adjoin F {x}).fixingSubgroup : Set Gal(AlgebraicClosure F/F)) := by
  have : FiniteDimensional F (IntermediateField.adjoin F {x}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  exact IntermediateField.fixingSubgroup_isOpen _
omit [NumberField F] in
theorem fix_app {x : AlgebraicClosure F} {g : Gal(AlgebraicClosure F/F)} (h : g ∈ (IntermediateField.adjoin F {x}).fixingSubgroup) : g x = x :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 h x (IntermediateField.mem_adjoin_simple_self F x)
end gal
end SolubleTowers.FieldIsomorphismTransport
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.FieldIsomorphismTransport
open SolubleTowers.H
theorem solv_le {G X Y : Type} [Group G] [Group X] [Group Y] (r : G →* X) (ρ : G →* Y) (hk : r.ker ≤ ρ.ker)
    (hs : Group.IsSolvable r.range) : Group.IsSolvable ρ.range := by
  obtain ⟨n, hn⟩ := hs
  rw [← map_derivedSeries_eq r.rangeRestrict_surjective, Subgroup.map_eq_bot_iff, MonoidHom.ker_rangeRestrict] at hn
  refine ⟨n, ?_⟩
  rw [← map_derivedSeries_eq ρ.rangeRestrict_surjective, Subgroup.map_eq_bot_iff, MonoidHom.ker_rangeRestrict]
  exact hn.trans hk
theorem odd_sq {k : Type} [Field k] {p : ℕ} [CharP k p] (hpp : p.Prime) (hp : p ≠ 2) (red : ComplexAlgebraicIntegers →+* k) {x : ℂ} (h : x * x = 1)
    (e : rd red x = -1) : x = -1 := by
  rcases mul_self_eq_one_iff.1 h with h | h
  · exfalso
    rw [h, reduction_one₃] at e
    have z : ((2 : ℕ) : k) = 0 := by push_cast; linear_combination e
    exact hp ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 ((CharP.cast_eq_zero_iff k p 2).1 z))
  · exact h
theorem odd_inj {a a' : ℂˣ} {n m : ℕ} (hn : ¬ 2 ∣ n) (hm : ¬ 2 ∣ m) (e : a ^ n = 1) (e' : a' ^ m = 1) (h : a * a = a' * a') : a = a' := by
  have o : Odd (n * m) := (Nat.not_even_iff_odd.1 fun h => hn h.two_dvd).mul (Nat.not_even_iff_odd.1 fun h => hm h.two_dvd)
  obtain ⟨j, hj⟩ := o
  have u2 : (a * a'⁻¹) * (a * a'⁻¹) = 1 := by
    rw [mul_mul_mul_comm, h, ← mul_inv]; simp
  have u1 : (a * a'⁻¹) ^ (n * m) = 1 := by
    rw [mul_pow, inv_pow, pow_mul, e, one_pow, mul_comm n m, pow_mul, e', one_pow]; simp
  rw [hj, pow_succ, pow_mul, pow_two, u2, one_pow, one_mul] at u1
  exact mul_inv_eq_one.1 u1
section
variable {F : Type} [Field F] [NumberField F]
variable {p : ℕ} {k : Type} [Field k] [CharP k p] (red : ComplexAlgebraicIntegers →+* k) (r : Gal(AlgebraicClosure F/F) →* GL (Fin 2) k)
def Good (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) ℂ) : Prop := IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F)) ∧ Group.IsSolvable ρ.range ∧
  (∀ W : Submodule ℂ (Fin 2 → ℂ), (∀ σ, ∀ y ∈ W, (ρ σ).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤) ∧
  (∀ (φ : AlgebraicClosure F →+* ℂ) c, ComplexEmbedding.IsConj φ c → (ρ c).val.det = -1) ∧
  ∀ g, rd red (ρ g).val.trace = (r g).val.trace ∧ rd red (ρ g).val.det = (r g).val.det
theorem det_sq (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) ℂ) {c : Gal(AlgebraicClosure F/F)} (h : c * c = 1) : (ρ c).val.det * (ρ c).val.det = 1 := by
  rw [← Matrix.det_mul, ← Units.val_mul, ← map_mul, h, map_one]; simp
variable {H : Subgroup Gal(AlgebraicClosure F/F)} {χ ψ : H →* ℂˣ} {s : Gal(AlgebraicClosure F/F)}
theorem reduction_induced_trace_det (h2 : H.index = 2) (hs : s ∉ H)
    (hout : ∀ g, g ∉ H → (r g).val.trace = 0 ∧ ∀ hg : g * g ∈ H, (r g).val.det = -rd red (χ ⟨_, hg⟩))
    (hin : ∀ (h : H) (hs : s * h * s⁻¹ ∈ H), (r h).val.trace = rd red (χ h) + rd red (χ ⟨_, hs⟩) ∧
      (r h).val.det = rd red (χ h) * rd red (χ ⟨_, hs⟩))
    (hi : ∀ h, IsIntegral ℤ ((ψ h : ℂˣ) : ℂ)) (hr : ∀ h, rd red (ψ h : ℂˣ) = rd red (χ h : ℂˣ)) (g : Gal(AlgebraicClosure F/F)) :
    rd red (ind ψ h2 hs g).val.trace = (r g).val.trace ∧ rd red (ind ψ h2 hs g).val.det = (r g).val.det := by
  by_cases hg : g ∈ H
  · obtain ⟨t, d⟩ := ind_in ψ h2 hs hg
    have c := conj_mem (s := s) h2 hg
    obtain ⟨t', d'⟩ := hin ⟨g, hg⟩ c
    rw [t, d, ez_of_mem ψ hg, ez_of_mem ψ c, reduction_add₂ red (hi _) (hi _), reduction_mul₄ red (hi _) (hi _), hr, hr]
    exact ⟨t'.symm, d'.symm⟩
  · obtain ⟨t, d⟩ := ind_out ψ h2 hs hg
    have gg : g * g ∈ H := by rw [Subgroup.mul_mem_iff_of_index_two h2]
    obtain ⟨t', d'⟩ := hout g hg
    rw [t, d, ez_of_mem ψ gg, reduction_neg₂ red (hi _), hr, t', d' gg, reduction_zero₄]
    exact ⟨rfl, rfl⟩
theorem ind_ne (h2 : H.index = 2) (hs : s ∉ H) {h : H} {hs' : s * h * s⁻¹ ∈ H} (e : ψ ⟨_, hs'⟩ ≠ ψ h) :
    ez H ψ h ≠ ez H ψ (s * h * s⁻¹) := by
  rw [ez_of_mem ψ h.2, ez_of_mem ψ hs']
  exact fun z => e (Units.ext z).symm
end
end SolubleTowers.FieldIsomorphismTransport
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.FieldIsomorphismTransport
open SolubleTowers.H
section
variable {F : Type} [Field F] [NumberField F]
variable {p : ℕ} {k : Type} [Field k] [CharP k p] (red : ComplexAlgebraicIntegers →+* k) (r : Gal(AlgebraicClosure F/F) →* GL (Fin 2) k)
variable {H : Subgroup Gal(AlgebraicClosure F/F)} {χ : H →* ℂˣ} {s : Gal(AlgebraicClosure F/F)}
theorem chi_int (hχn : ∀ h : H, ∃ n : ℕ, ¬ p ∣ n ∧ χ h ^ n = 1) (hp : p.Prime) (h : H) : IsIntegral ℤ ((χ h : ℂˣ) : ℂ) := by
  obtain ⟨n, pn, e⟩ := hχn h
  refine int_of_pow (n := n) (fun z => pn (by simp [z])) ?_
  rw [← Units.val_pow_eq_pow_val, e, Units.val_one]
theorem c_odd (hpp : p.Prime) (hp : p ≠ 2) (ho : IsOpen (r.ker : Set Gal(AlgebraicClosure F/F))) (h2 : H.index = 2) (hs : s ∉ H) (hk : r.ker ≤ H)
    (hχ1 : ∀ h : H, r h = 1 → χ h = 1) (hχn : ∀ h : H, ∃ n : ℕ, ¬ p ∣ n ∧ χ h ^ n = 1)
    (hne : ∃ (h : H) (hs : s * h * s⁻¹ ∈ H), χ ⟨_, hs⟩ ≠ χ h)
    (hout : ∀ g : Gal(AlgebraicClosure F/F), g ∉ H → (r g).val.trace = 0 ∧ ∀ hg : g * g ∈ H, (r g).val.det = -rd red (χ ⟨_, hg⟩))
    (hin : ∀ (h : H) (hs : s * h * s⁻¹ ∈ H), (r h).val.trace = rd red (χ h) + rd red (χ ⟨_, hs⟩) ∧
      (r h).val.det = rd red (χ h) * rd red (χ ⟨_, hs⟩))
    (hodd : ∀ (φ : AlgebraicClosure F →+* ℂ) (c : Gal(AlgebraicClosure F/F)), ComplexEmbedding.IsConj φ c → (r c).val.det = -1) :
    ∃ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) ℂ, Good red r ρ := by
  have tr := reduction_induced_trace_det (ψ := χ) red r h2 hs hout hin (chi_int hχn hpp) (fun _ => rfl)
  obtain ⟨h, hs', e⟩ := hne
  refine ⟨ind χ h2 hs, Subgroup.isOpen_mono (ind_ker χ h2 hs hk fun u hu => ?_) ho, ind_solv χ h2 hs,
    ind_irr χ h2 hs h.2 (ind_ne h2 hs e), fun φ c hc => odd_sq hpp hp red (det_sq _ (conj_sq hc))
      (((tr c).2).trans (hodd φ c hc)), tr⟩
  have c1 : s * u * s⁻¹ ∈ r.ker := r.normal_ker.conj_mem u hu s
  rw [ez_of_mem χ (hk hu), ez_of_mem χ (hk c1), hχ1 ⟨u, hk hu⟩ hu, hχ1 ⟨_, hk c1⟩ c1]
  simp
theorem c_two [IsAlgClosed k] [CharP k 2] (ho : IsOpen (r.ker : Set Gal(AlgebraicClosure F/F))) (h2 : H.index = 2) (hs : s ∉ H) (hk : r.ker ≤ H)
    (hχ1 : ∀ h : H, r h = 1 → χ h = 1) (hχn : ∀ h : H, ∃ n : ℕ, ¬ 2 ∣ n ∧ χ h ^ n = 1)
    (hne : ∃ (h : H) (hs : s * h * s⁻¹ ∈ H), χ ⟨_, hs⟩ ≠ χ h)
    (hout : ∀ g : Gal(AlgebraicClosure F/F), g ∉ H → (r g).val.trace = 0 ∧ ∀ hg : g * g ∈ H, (r g).val.det = -rd red (χ ⟨_, hg⟩))
    (hin : ∀ (h : H) (hs : s * h * s⁻¹ ∈ H), (r h).val.trace = rd red (χ h) + rd red (χ ⟨_, hs⟩) ∧
      (r h).val.det = rd red (χ h) * rd red (χ ⟨_, hs⟩)) :
    ∃ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) ℂ, Good red r ρ := by
  obtain ⟨d, d0, sd, fd⟩ := ex_d h2 hs (Subgroup.isOpen_mono hk ho)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_eq_mul_self d
  have hb0 : b ≠ 0 := fun z => d0 (by rw [hb, z]; simp)
  have hh : ∀ h : Gal(AlgebraicClosure F/F), h ∈ H → h b = b ∨ h b = -b := fun h m => by
    have : h b * h b = b * b := by rw [← map_mul, ← hb, fd h m]
    exact mul_self_eq_mul_self_iff.1 this
  set ξ := xi H b hb0 hh with hξ
  let ψ : H →* ℂˣ := χ * ξ
  have ξa : ∀ h : H, ξ h = if h.1 b = b then 1 else -1 := fun _ => rfl
  have ψa : ∀ h : H, ψ h = χ h * ξ h := fun _ => rfl
  have ξv : ∀ h, ξ h = 1 ∨ ξ h = -1 := fun h => by
    rw [ξa]; split_ifs <;> simp
  have ξ2 : ∀ h, ξ h * ξ h = 1 := fun h => by
    rcases ξv h with e | e <;> rw [e] <;> simp
  have χi := chi_int hχn Nat.prime_two
  have ξi : ∀ h, IsIntegral ℤ ((ξ h : ℂˣ) : ℂ) := fun h => by
    rcases ξv h with e | e <;> rw [e]
    · simpa using isIntegral_one
    · simpa using isIntegral_one.neg
  have ξr : ∀ h, rd red ((ξ h : ℂˣ) : ℂ) = 1 := fun h => by
    rcases ξv h with e | e <;> rw [e]
    · simpa using reduction_one₃ red
    · simpa [CharTwo.neg_eq] using rd_neg_one red
  have ψi : ∀ h, IsIntegral ℤ ((ψ h : ℂˣ) : ℂ) := fun h => by
    rw [ψa, Units.val_mul]; exact (χi h).mul (ξi h)
  have ψr : ∀ h, rd red (ψ h : ℂˣ) = rd red (χ h : ℂˣ) := fun h => by
    rw [ψa, Units.val_mul, reduction_mul₄ red (χi h) (ξi h), ξr, mul_one]
  have tr := reduction_induced_trace_det (ψ := ψ) red r h2 hs hout hin ψi ψr
  have sq : ∀ x : H, ez H ψ (x.1 * x.1) = ((χ x * χ x : ℂˣ) : ℂ) := fun x => by
    rw [ez_of_mem ψ (H.mul_mem x.2 x.2), show (⟨x.1 * x.1, H.mul_mem x.2 x.2⟩ : H) = x * x from rfl, map_mul, ψa,
      mul_mul_mul_comm, ξ2, mul_one]
  obtain ⟨h, hs', e⟩ := hne
  have e0 : ez H ψ (h.1 * h.1) ≠ ez H ψ (s * (h.1 * h.1) * s⁻¹) := by
    have : s * (h.1 * h.1) * s⁻¹ = (s * h.1 * s⁻¹) * (s * h.1 * s⁻¹) := by group
    rw [this, sq h, sq ⟨_, hs'⟩]
    intro z
    obtain ⟨n, n1, n2⟩ := hχn h
    obtain ⟨m, m1, m2⟩ := hχn ⟨_, hs'⟩
    exact e (odd_inj n1 m1 n2 m2 (Units.ext z)).symm
  have hU : IsOpen (((r.ker ⊓ (IntermediateField.adjoin F {b}).fixingSubgroup) ⊓
      (IntermediateField.adjoin F {(s⁻¹ : Gal(AlgebraicClosure F/F)) b}).fixingSubgroup : Subgroup Gal(AlgebraicClosure F/F)) : Set Gal(AlgebraicClosure F/F)) :=
    (ho.inter (fix_open b)).inter (fix_open _)
  have one1 : ∀ a : Gal(AlgebraicClosure F/F), ∀ ha : a ∈ H, a b = b → χ ⟨a, ha⟩ = 1 → ez H ψ a = 1 := fun a ha e1 e2 => by
    rw [ez_of_mem ψ ha, ψa, ξa, e2, if_pos e1]; simp
  have χ1 : ∀ c : Gal(AlgebraicClosure F/F), ∀ hc : c ∈ H, c * c = 1 → χ ⟨c, hc⟩ = 1 := fun c hc e1 => by
    obtain ⟨n, n1, n2⟩ := hχn ⟨c, hc⟩
    refine odd_inj (n := n) (m := 1) n1 (by simp) n2 (one_pow _) ?_
    rw [one_mul, ← map_mul, show (⟨c, hc⟩ * ⟨c, hc⟩ : H) = 1 from Subtype.ext e1, map_one]
  refine ⟨ind ψ h2 hs, Subgroup.isOpen_mono (ind_ker ψ h2 hs (U := (r.ker ⊓ (IntermediateField.adjoin F {b}).fixingSubgroup) ⊓
      (IntermediateField.adjoin F {(s⁻¹ : Gal(AlgebraicClosure F/F)) b}).fixingSubgroup) (fun u hu => hk hu.1.1) fun u hu => ?_) hU, ind_solv ψ h2 hs,
    ind_irr ψ h2 hs (H.mul_mem h.2 h.2) e0, fun φ c hc => ?_, tr⟩
  · have c1 : s * u * s⁻¹ ∈ r.ker := r.normal_ker.conj_mem u hu.1.1 s
    refine ⟨one1 _ (hk hu.1.1) (fix_app hu.1.2) (hχ1 _ hu.1.1), one1 _ (hk c1) ?_ (hχ1 _ c1)⟩
    show s (u ((s⁻¹ : Gal(AlgebraicClosure F/F)) b)) = b
    rw [fix_app hu.2]
    show (s * s⁻¹) b = b
    simp
  · by_cases cH : c ∈ H
    · have cH' := conj_mem (s := s) h2 cH
      have cc := conj_sq hc
      have : ψ ⟨c, cH⟩ * ψ ⟨_, cH'⟩ = -1 := by
        rw [ψa, ψa, χ1 c cH cc, χ1 _ cH' (by
          rw [show s * c * s⁻¹ * (s * c * s⁻¹) = s * (c * c) * s⁻¹ by group, cc]; simp), one_mul, one_mul]
        exact xi_odd d0 sd fd hb.symm hb0 hh hc cH cH'
      rw [(ind_in ψ h2 hs cH).2, ez_of_mem ψ cH, ez_of_mem ψ cH', ← Units.val_mul, this]
      simp
    · rw [(ind_out ψ h2 hs cH).2, conj_sq hc, extendZero_one]
end
theorem liftG (hO : GL2RepresentationLifting) : LiftG := by
  intro F _ _ _ p k _ _ _ red r hp ho hirr hsol hodd
  have fin : Finite r.range := by
    have : Finite (Gal(AlgebraicClosure F/F) ⧸ r.ker) := Subgroup.quotient_finite_of_isOpen _ ho
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange r).toEquiv
  rcases hO _ p k red r hp fin hsol hirr with ⟨H, χ, s, h2, hs, hk, h1, hn, hne, hout, hin⟩ | ⟨p2, ρ, hk, hi, hrd⟩
  · by_cases p2 : p = 2
    · subst p2
      exact c_two red r ho h2 hs hk h1 hn hne hout hin
    · exact c_odd red r hp p2 ho h2 hs hk h1 hn hne hout hin hodd
  · exact ⟨ρ, Subgroup.isOpen_mono hk ho, solv_le r ρ hk hsol, hi, fun φ c hc =>
      odd_sq hp p2 red (det_sq _ (conj_sq hc)) (((hrd c).2).trans (hodd φ c hc)), hrd⟩
end SolubleTowers.FieldIsomorphismTransport
end
end
