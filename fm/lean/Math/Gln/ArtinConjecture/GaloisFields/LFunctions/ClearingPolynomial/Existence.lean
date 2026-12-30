import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open Complex Filter Topology BoundedContinuousFunction Polynomial
open scoped Classical ContDiff ENNReal
noncomputable section
namespace ArtinGaloisProofs.UniformClearingPolynomial
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.HankelTransformContinuation

def CompactSupportCrSpace (r : ℕ) : Submodule ℂ (Fin (r + 1) → ℝ →ᵇ ℂ) where
  carrier := {g | (∀ (k : Fin r) (x : ℝ), HasDerivAt (g k.castSucc) (g k.succ x) x) ∧
    ∀ x : ℝ, x ∉ Set.Icc (-1 : ℝ) 1 → g 0 x = 0}
  add_mem' := by
    intro f g hf hg
    refine ⟨fun k x => ?_, fun x hx => ?_⟩
    · simpa using (hf.1 k x).add (hg.1 k x)
    · simp [hf.2 x hx, hg.2 x hx]
  zero_mem' := ⟨fun k x => by simp, fun x _ => by simp⟩
  smul_mem' := by
    intro c g hg
    refine ⟨fun k x => ?_, fun x hx => ?_⟩
    · exact (hg.1 k x).const_smul c
    · simp [hg.2 x hx]

lemma isClosed_Cr (r : ℕ) : IsClosed (CompactSupportCrSpace r : Set (Fin (r + 1) → ℝ →ᵇ ℂ)) := by
  refine IsSeqClosed.isClosed ?_
  intro g G hg hG
  have hk : ∀ k, Tendsto (fun n => g n k) atTop (𝓝 (G k)) := fun k => (tendsto_pi_nhds.1 hG) k
  refine ⟨fun k x => ?_, fun x hx => ?_⟩
  · exact hasDerivAt_of_tendstoUniformly (tendsto_iff_tendstoUniformly.1 (hk k.succ))
      (Eventually.of_forall fun n y => (hg n).1 k y)
      (fun y => (tendsto_iff_tendstoUniformly.1 (hk k.castSucc)).tendsto_at y) x
  · refine tendsto_nhds_unique ((tendsto_iff_tendstoUniformly.1 (hk 0)).tendsto_at x) ?_
    simp [(hg _).2 x hx]

instance completeSpace_compactSupportCr (r : ℕ) : CompleteSpace (CompactSupportCrSpace r) := (isClosed_Cr r).completeSpace_coe

def fn {r : ℕ} (g : CompactSupportCrSpace r) : ℝ → ℂ := (g : Fin (r + 1) → ℝ →ᵇ ℂ) 0

lemma iter_fn {r : ℕ} (g : CompactSupportCrSpace r) : ∀ (k : ℕ) (hk : k < r + 1),
    iteratedDeriv k (fn g) = ((g : Fin (r + 1) → ℝ →ᵇ ℂ) ⟨k, hk⟩ : ℝ → ℂ) := by
  intro k
  induction k with
  | zero => intro hk; simp [fn]
  | succ k ih =>
    intro hk
    rw [iteratedDeriv_succ, ih (by omega)]
    funext x
    exact (g.2.1 ⟨k, by omega⟩ x).deriv

lemma fn_contDiff {r : ℕ} (g : CompactSupportCrSpace r) : ContDiff ℝ r (fn g) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · rw [iter_fn g m (by omega)]
    exact map_continuous _
  · rw [iter_fn g m (by omega)]
    exact fun x => (g.2.1 ⟨m, hm⟩ x).differentiableAt

lemma test_shift {r : ℕ} (g : CompactSupportCrSpace r) {h s : ℝ} (hs : 0 ≤ s) (hh : 1 + s ≤ h) :
    Test h r ‖g‖ fun ν => fn g (ν - s) := by
  refine ⟨(fn_contDiff g).comp (contDiff_id.sub contDiff_const), ?_, fun k hk ν => ?_⟩
  · refine closure_minimal (fun x hx => ?_) isClosed_Icc
    by_contra hc
    refine hx (g.2.2 _ fun hm => hc ?_)
    obtain ⟨h1, h2⟩ := hm
    exact ⟨by linarith, by linarith⟩
  · rw [iteratedDeriv_comp_sub_const, iter_fn g k (by omega)]
    refine (norm_coe_le_norm _ _).trans ?_
    exact (norm_le_pi_norm (g : Fin (r + 1) → ℝ →ᵇ ℂ) _)

lemma test_fn {r : ℕ} (g : CompactSupportCrSpace r) {h : ℝ} (hh : 1 ≤ h) : Test h r ‖g‖ (fn g) := by
  have := test_shift g le_rfl (s := 0) (h := h) (by linarith)
  simp only [sub_zero] at this
  exact this

lemma ofTest {r : ℕ} {b : ℝ} {η : ℝ → ℂ} (ht : Test 1 r b η) :
    ∃ g : CompactSupportCrSpace r, fn g = η ∧ ‖g‖ ≤ b := by
  obtain ⟨hc, hsu, hb⟩ := ht
  have h2 := contDiff_nat_iff_iteratedDeriv.1 hc
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 (Nat.zero_le _) 0)
  let g : Fin (r + 1) → ℝ →ᵇ ℂ := fun k => BoundedContinuousFunction.ofNormedAddCommGroup
    (iteratedDeriv k η) (h2.1 k (by omega)) b (fun x => hb k (by omega) x)
  have hg : g ∈ CompactSupportCrSpace r := by
    refine ⟨fun k x => ?_, fun x hx => ?_⟩
    · show HasDerivAt (iteratedDeriv (k : ℕ) η) (iteratedDeriv ((k : ℕ) + 1) η x) x
      rw [iteratedDeriv_succ]
      exact ((h2.2 k k.isLt) x).hasDerivAt
    · show iteratedDeriv 0 η x = 0
      simpa using image_eq_zero_of_notMem_tsupport fun hm => hx (hsu hm)
  refine ⟨⟨g, hg⟩, funext fun x => ?_, ?_⟩
  · show iteratedDeriv 0 η x = η x
    simp
  · show ‖g‖ ≤ b
    exact (pi_norm_le_iff_of_nonneg hb0).2 fun k => (norm_le hb0).2 fun x => hb k (by omega) x

lemma Fs_fin {B : Base} (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (a a' : B.P → ℂ) {η : ℝ → ℂ}
    (hη : ∀ x, x ∉ Set.Icc (-1 : ℝ) 1 → η x = 0) (t : ℝ) :
    (Function.support fun μ : B.P →₀ ℕ => mono (fun p => a p * starRingEnd ℂ (a' p)) μ / (fact μ : ℂ) *
      η (Real.log (len μ) - t)).Finite := by
  obtain ⟨-, hfin, -, hlen, -⟩ := hM B.toPlaces hB
  refine (hfin (Real.exp (t + 1))).2.subset fun μ hμ => ?_
  have h1 : (1 : ℝ) ≤ (len μ : ℕ) := by exact_mod_cast (hlen μ μ).2.1
  have h2 : Real.log (len μ) - t ∈ Set.Icc (-1 : ℝ) 1 := by
    by_contra hc
    exact hμ (by simp [hη _ hc])
  show (len μ : ℝ) ≤ _
  rw [← Real.log_le_iff_le_exp (by linarith)]
  linarith [h2.2]

def ClearingLinearForm {B : Base} (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (a a' : B.P → ℂ) (r : ℕ) (t : ℝ) :
    CompactSupportCrSpace r →ₗ[ℂ] ℂ where
  toFun g := SmoothedCoefficientSum a a' (fn g) t
  map_add' g g' := by
    show (∑ᶠ _, _) = (∑ᶠ _, _) + ∑ᶠ _, _
    refine Eq.trans ?_ (finsum_add_distrib (Fs_fin hM hB a a' g.2.2 t) (Fs_fin hM hB a a' g'.2.2 t))
    exact finsum_congr fun μ => by simp [fn, mul_add]
  map_smul' c g := by
    show (∑ᶠ _, _) = c • ∑ᶠ _, _
    rw [smul_finsum]
    exact finsum_congr fun μ => by simp [fn, mul_left_comm]

abbrev El (ι : Type) (r : ℕ) : Type := lp (fun _ : ι => CompactSupportCrSpace r) 1

lemma hasSum_norm_summableCrSequences {ι : Type} {r : ℕ} (x : El ι r) : HasSum (fun i => ‖x i‖) ‖x‖ := by
  have := lp.hasSum_norm (p := 1) (by norm_num) x
  simp only [ENNReal.toReal_one, Real.rpow_one] at this
  exact this

lemma exists_sum {ι : Type} {r : ℕ} (L : ι → CompactSupportCrSpace r →ₗ[ℂ] ℂ) (M : ℝ) (hL : ∀ i g, ‖L i g‖ ≤ M * ‖g‖) :
    ∃ l : El ι r →L[ℂ] ℂ, ∀ x, HasSum (fun i => L i (x i)) (l x) := by
  have hs : ∀ x : El ι r, Summable fun i => L i (x i) := fun x =>
    Summable.of_norm_bounded ((hasSum_norm_summableCrSequences x).summable.mul_left M) fun i => hL i (x i)
  let f : El ι r →ₗ[ℂ] ℂ :=
    { toFun := fun x => ∑' i, L i (x i)
      map_add' := fun x y => by
        rw [← (hs x).tsum_add (hs y)]
        exact tsum_congr fun i => by rw [← map_add]; rfl
      map_smul' := fun c x => by
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun i => by rw [← smul_eq_mul, ← map_smul]; rfl }
  refine ⟨f.mkContinuous M fun x => ?_, fun x => (hs x).hasSum⟩
  exact tsum_of_norm_bounded ((hasSum_norm_summableCrSequences x).mul_left M) fun i => hL i (x i)

lemma det_sum_le {ι : Type} {h : ℕ} (A : Fin h → ι → Fin h → ℂ) (M : Fin h → Fin h → ℂ)
    (hA : ∀ i k, HasSum (fun ψ => A i ψ k) (M i k)) (u : ι → ℝ) {N C : ℝ} (hu0 : ∀ ψ, 0 ≤ u ψ) (hC : 0 ≤ C)
    (hu : HasSum u N) (hb : ∀ f : Fin h → ι, ‖(Matrix.of fun i k => A i (f i) k).det‖ ≤ C * ∏ i, u (f i)) :
    ‖(Matrix.of M).det‖ ≤ C * N ^ h := by
  have h1 : Tendsto (fun s : Finset ι => (fun i k => ∑ ψ ∈ s, A i ψ k : Matrix (Fin h) (Fin h) ℂ)) atTop
      (𝓝 (Matrix.of M)) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => hA i k
  refine le_of_tendsto (((continuous_id.matrix_det.tendsto _).comp h1).norm) (Eventually.of_forall fun s => ?_)
  have h2 : Matrix.det (fun i k => ∑ ψ ∈ s, A i ψ k : Matrix (Fin h) (Fin h) ℂ)
      = ∑ f ∈ Fintype.piFinset fun _ : Fin h => s, (Matrix.of fun i k => A i (f i) k).det := by
    have := (Matrix.detRowAlternating : (Fin h → ℂ) [⋀^Fin h]→ₗ[ℂ] ℂ).toMultilinearMap.map_sum_finset
      A (fun _ => s)
    refine Eq.trans ?_ this
    show Matrix.det _ = Matrix.det _
    congr 1
    funext i k
    simp [Finset.sum_apply]
  show ‖Matrix.det (fun i k => ∑ ψ ∈ s, A i ψ k : Matrix (Fin h) (Fin h) ℂ)‖ ≤ _
  rw [h2]
  calc _ ≤ ∑ f ∈ Fintype.piFinset fun _ : Fin h => s, C * ∏ i, u (f i) :=
        norm_sum_le_of_le _ fun f _ => hb f
    _ = C * (∑ ψ ∈ s, u ψ) ^ h := by rw [← Finset.mul_sum, Finset.sum_pow']
    _ ≤ C * N ^ h := by
        gcongr
        · exact Finset.sum_nonneg fun ψ _ => hu0 ψ
        · exact sum_le_hasSum s (fun ψ _ => hu0 ψ) hu

lemma Fs_shift {B : Base} (a a' : B.P → ℂ) (η : ℝ → ℂ) (t s : ℝ) :
    SmoothedCoefficientSum a a' η (t + s) = SmoothedCoefficientSum a a' (fun ν => η (ν - s)) t := by
  simp only [SmoothedCoefficientSum, sub_add_eq_sub_sub]

lemma prod_cancel {h : ℕ} {c : Fin h → ℝ} (hc : ∀ i, 0 < c i) (u : Fin h → ℝ) (a : ℝ) :
    (∏ i, ‖((c i : ℂ))⁻¹‖) * (a * ∏ i, c i * u i) = a * ∏ i, u i := by
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hc i).le, inv_mul_cancel_left₀ (hc i).ne']

lemma cancel {c : ℝ} (hc : c ≠ 0) (a e n : ℝ) : c⁻¹ * (a * (c * e) * n) = a * e * n := by
  field_simp

set_option maxHeartbeats 600000 in
lemma main (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hU : Uniform) (hL : Last) : ClearsOfHankelEstimate := by
  intro B R n₀ Y hok hY _ hE
  obtain ⟨S, r, γ, K, hγ, hF, hD⟩ := hE
  set h := hh B n₀ with hhdef
  have h1 : 1 ≤ h := by
    rw [hhdef, hh]
    exact Nat.one_le_iff_ne_zero.2 (by simp)
  have h1' : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have hcd : ∀ ψ : Option B.Form, 1 ≤ cd B ψ := by
    intro ψ
    cases ψ with
    | none => simp [cd]
    | some π => exact hok.2.1 π
  let L : ℕ → Y → CompactSupportCrSpace r →ₗ[ℂ] ℂ := fun j ψ =>
    ((cd B ψ : ℂ)⁻¹) • ClearingLinearForm hM hok.1 (off S B.φ) (off S (dt B ψ)) r (j : ℝ)
  have hLn : ∀ j (ψ : Y) g, ‖L j ψ g‖ = (cd B ψ)⁻¹ * ‖SmoothedCoefficientSum (off S B.φ) (off S (dt B ψ)) (fn g) j‖ := by
    intro j ψ g
    show ‖(cd B ψ : ℂ)⁻¹ • SmoothedCoefficientSum (off S B.φ) (off S (dt B ψ)) (fn g) j‖ = _
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (hcd _))]
  have hLb : ∀ ε > (0 : ℝ), ∃ C, 0 ≤ C ∧ ∀ j (ψ : Y) g, ‖L j ψ g‖ ≤ C * Real.exp (ε * j) * ‖g‖ := by
    intro ε hε
    obtain ⟨C, hC⟩ := hF (min ε 1) (lt_min hε one_pos)
    refine ⟨max C 0, le_max_right _ _, fun j ψ g => ?_⟩
    have hc := hcd (ψ : Option B.Form)
    have hc0 : 0 < cd B (ψ : Option B.Form) := zero_lt_one.trans_le hc
    rw [hLn]
    calc _ ≤ (cd B ψ)⁻¹ * (C * (cd B ψ * Real.exp j) ^ min ε 1 * ‖g‖) :=
          mul_le_mul_of_nonneg_left (hC ψ ψ.2 _ _ j (test_fn g h1')) (by positivity)
      _ ≤ (cd B ψ)⁻¹ * (max C 0 * (cd B ψ * Real.exp (ε * j)) * ‖g‖) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (by positivity)
          refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _)
          rw [Real.mul_rpow hc0.le (Real.exp_pos _).le, ← Real.exp_mul, mul_comm (j : ℝ)]
          refine mul_le_mul ?_ ?_ (Real.exp_pos _).le hc0.le
          · exact (Real.rpow_le_rpow_of_exponent_le hc (min_le_right _ _)).trans (Real.rpow_one _).le
          · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
      _ = _ := cancel hc0.ne' _ _ _
  obtain ⟨C, -, hC⟩ := hLb 1 one_pos
  choose l hl using fun j => exists_sum (L j) _ (hC j)
  have hsub : ∀ x, SubExp fun j => l j x := by
    intro x ε hε
    obtain ⟨C', -, hC'⟩ := hLb ε hε
    refine ⟨C' * ‖x‖, fun j => ?_⟩
    show ‖l j x‖ ≤ _
    rw [← (hl j x).tsum_eq, mul_right_comm]
    exact tsum_of_norm_bounded ((hasSum_norm_summableCrSequences x).mul_left _) fun ψ => hC' j ψ (x ψ)
  have hhank : ∀ x, ∃ K, ∀ j : ℕ, ‖hankelDet h (fun j => l j x) j‖ ≤ K * Real.exp (-γ * j) := by
    intro x
    refine ⟨max K 0 * ‖x‖ ^ h, fun j => ?_⟩
    rw [mul_right_comm]
    refine det_sum_le (fun (i : Fin h) (ψ : Y) (k : Fin h) => L (j + i + k) ψ (x ψ)) _
      (fun i k => hl _ x) (fun ψ => ‖x ψ‖) (fun ψ => norm_nonneg _) (by positivity) (hasSum_norm_summableCrSequences x) fun f => ?_
    have hb := hD true (fun i => (f i : Option B.Form)) (fun i ν => fn (x (f i)) (ν - (i : ℕ)))
      (fun i => ‖x (f i)‖) j (by simp) fun i => ⟨(f i).2, test_shift _ (Nat.cast_nonneg _) (by
        have : ((i : ℕ) : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast i.isLt
        linarith)⟩
    simp only [ss, if_true] at hb
    have heq : (Matrix.of fun i k : Fin h => L (j + i + k) (f i) (x (f i))).det
        = (∏ i : Fin h, ((cd B (f i : Option B.Form) : ℂ))⁻¹) * (Matrix.of fun i k : Fin h =>
          SmoothedCoefficientSum (off S B.φ) (off S (dt B (f i))) (fun ν => fn (x (f i)) (ν - (i : ℕ))) ((j : ℝ) + (k : ℕ))).det := by
      rw [← Matrix.det_mul_column]
      congr 1
      ext i k
      simp only [Matrix.of_apply]
      show (cd B (f i : Option B.Form) : ℂ)⁻¹ • SmoothedCoefficientSum _ _ _ _ = _
      rw [smul_eq_mul, ← Fs_shift]
      push_cast
      congr 2
      ring
    rw [heq, norm_mul, norm_prod]
    push_cast at hb
    calc _ ≤ (∏ i : Fin h, ‖((cd B (f i : Option B.Form) : ℂ))⁻¹‖) *
          (max K 0 * Real.exp (-γ * j) * ∏ i, cd B (f i : Option B.Form) * ‖x (f i)‖) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
          gcongr
          · exact Finset.prod_nonneg fun i _ => mul_nonneg (zero_le_one.trans (hcd _)) (norm_nonneg _)
          · exact le_max_left _ _
      _ = _ := prod_cancel (fun i => zero_lt_one.trans_le (hcd (f i : Option B.Form))) (fun i => ‖x (f i)‖) _
  obtain ⟨p, hp0, -, K', hK⟩ := hU (El Y r) l h γ h1 hγ hsub hhank
  refine ⟨p.reverse, hL B R r Y S (γ / (2 * 5 ^ h)) (max K' 0) p hok hY (by positivity) hp0 ?_⟩
  intro ψ hψ η b j ht
  obtain ⟨g, hg, hgb⟩ := ofTest ht
  have hc0 := zero_lt_one.trans_le (hcd ψ)
  set x : El Y r := lp.single 1 ⟨ψ, hψ⟩ ((cd B ψ : ℂ) • g) with hx
  have hval : (fun j : ℕ => l j x) = fun j : ℕ => SmoothedCoefficientSum (off S B.φ) (off S (dt B ψ)) η j := by
    funext m
    refine (hl m x).unique ?_
    convert hasSum_single (⟨ψ, hψ⟩ : Y) ?_ using 1
    · rw [hx, lp.single_apply_self, map_smul]
      show _ = (cd B ψ : ℂ) • ((cd B ψ : ℂ)⁻¹ • SmoothedCoefficientSum (off S B.φ) (off S (dt B ψ)) (fn g) m)
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hc0.ne'), one_smul, hg]
    · intro ψ' hne
      rw [hx, lp.single_apply_ne 1 _ _ hne, map_zero]
  have hn : ‖x‖ ≤ cd B ψ * b := by
    rw [hx, lp.norm_single one_pos, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    gcongr
  have := hK x j
  rw [hval] at this
  refine this.trans ?_
  calc _ ≤ max K' 0 * Real.exp (-(γ / (2 * 5 ^ h)) * j) * ‖x‖ := by
        gcongr
        exact le_max_left _ _
    _ ≤ _ := by gcongr

end ArtinGaloisProofs.UniformClearingPolynomial

theorem ArtinGalois.MeanValueTheory.clearsOfHankelEstimate_holds : ArtinGalois.MeanValueTheory.ClearsOfHankelEstimate := by
  intro hT hU hL
  exact ArtinGaloisProofs.UniformClearingPolynomial.main hT.1.1 hU hL
