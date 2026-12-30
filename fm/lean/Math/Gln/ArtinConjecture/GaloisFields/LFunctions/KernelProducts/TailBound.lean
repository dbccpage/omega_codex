import Gln.ArtinConjecture.GaloisFields.LFunctions.KernelProducts.CauchySchwarz
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LowProductMeanSteps
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation ArtinGaloisProofs.CutoffMomentBound

variable {B : Base} {W : TowerWithFamilies B}

theorem adm_mono {i : W.Fam} {Y : Set (Option B.Form)} {n₀ r r' : ℕ} (hr : r' ≤ r) {vdm : Bool}
    {ψ : Fin (hh B n₀) → Option B.Form} {η : Fin (hh B n₀) → ℝ → ℂ} {j : ℤ}
    (h : Adm W i Y n₀ r vdm ψ η j) : Adm W i Y n₀ r' vdm ψ η j :=
  ⟨h.1, h.2.1, h.2.2.1, fun a => ⟨(h.2.2.2 a).1, (h.2.2.2 a).2.1,
    (h.2.2.2 a).2.2.1.of_le (by exact_mod_cast hr), (h.2.2.2 a).2.2.2.1,
    fun k hk ν => (h.2.2.2 a).2.2.2.2 k (hk.trans hr) ν⟩⟩

theorem adm_choice {c : Consts} {i : W.Fam} (hW : W.Ax c) {Y : Set (Option B.Form)} (hY : IsFormClass₂ B c.R Y) {n₀ r : ℕ}
    (hr : 2 ≤ r) {vdm : Bool} {ψ : Fin (hh B n₀) → Option B.Form} {η : Fin (hh B n₀) → ℝ → ℂ} {j : ℤ}
    (h : Adm W i Y n₀ r vdm ψ η j) : Choice W c i n₀ ψ η j where
  hh' := by unfold hh; push_cast; ring
  hj1 := h.2.1
  hj2 := h.2.2.1
  hη a := twiceDiffBoundedCut_of_test ((adm_mono hr h).2.2.2 a).2.2
  hd a := Y_T1 hW hY (h.2.2.2 a).1 (h.2.2.2 a).2.1

theorem members (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (h31 : ArtinGalois.LabelledConfigurationBounds.ExponentialFiniteSumIdentity) (h61 : ArtinGalois.A6.TameDataBound) (h71 : ArtinGalois.LabelledConfigurationBounds.BiasLengthSymmetrySize₂)
    {c : Consts} (hW : W.Ax c) {e₂ : ℝ} (he₂ : 0 ≤ e₂) {h NB : ℕ}
    (hNB : 2 + h * 2 + (2 + h * 2) + (2 + h * 2 + (2 + h * 2)) ≤ NB) {e : ℝ} (he : 0 < e) (C₁ : ℝ) :
    ∃ K₀, 1 ≤ K₀ ∧ C₁ ≤ K₀ ∧ ∃ T₀, ∀ i, T₀ ≤ W.T i → ∀ K ≥ K₀, Mem' W c i e₂ NB (K * W.T i ^ e) h := by
  obtain ⟨C', hC'⟩ := h71 c e₂ he₂
  obtain ⟨⟨K₁, hK₁⟩, hnsq, hDls⟩ := h61 B c W hW NB
  obtain ⟨K₂, T₁, -, hT₁⟩ := hnsq 1 one_pos
  obtain ⟨K₃, T₂, hK₃0, hT₂⟩ := hDls e he
  obtain ⟨K₄, T₃, -, hT₃⟩ := hC' B W hW NB
  refine ⟨max (max K₃ C₁) (max 1 (1 / e)), (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_left _ _),
    max (max T₁ T₂) (max T₃ (Real.exp (max 1 (2 + 4 * (h : ℝ) ^ 2)))), fun i hTi K hK => ?_⟩
  simp only [max_le_iff] at hTi hK
  obtain ⟨⟨t1, t2⟩, t3, t5⟩ := hTi
  obtain ⟨⟨k1, -⟩, k2, k3⟩ := hK
  have hT : 0 < W.T i := by linarith [hW.T1 i]
  have hl := (Real.le_log_iff_exp_le hT).2 t5
  rw [max_le_iff] at hl
  have hTe : 1 ≤ W.T i ^ e := Real.one_le_rpow (by linarith [hW.T1 i]) he.le
  have b : Big W i (K * W.T i ^ e) := by
    refine ⟨hW.T1 i, hl.1, ?_⟩
    refine (Real.log_le_rpow_div hT.le he).trans ?_
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right k3 (by positivity)
  exact
    { env :=
        { hM := hM
          h31 := h31
          hW := hW
          hι := b.facts.2.2.1.le
          one_le := b.facts.1
          bd := ⟨fun q => K₁ * (nm q : ℝ) ^ (-c.ϑ), hK₁ i⟩
          hD := fun a a' h1 h2 z hz => (hT₂ i t2 a a' h1 h2 z hz).trans
            (mul_le_mul_of_nonneg_right k1 (by positivity))
          sym := fun z q => by
            have h1 := ((hP B c W hW.pl hW.a3).2 i).2.2.1 q z.2
            have h2 := ((hT₃ i t3).1 q).2
            simp only [lz, map_sub]
            rw [h1.1, h2]
            rfl }
      hN := hNB
      hS := fun a ha => ⟨((hT₁ i t1) a ha).1, (((hT₁ i t1) a ha).2.1).trans_eq (one_mul _)⟩
      big := b
      hlX := hl.2 }

theorem main_b (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (hPt : ArtinGalois.MeanValueSeriesProperties.Point) (h31 : ArtinGalois.LabelledConfigurationBounds.ExponentialFiniteSumIdentity) (hcut : ArtinGalois.LabelledConfigurationBounds.CutInt)
    (h61 : ArtinGalois.A6.TameDataBound) (h52 : ArtinGalois.A6.ShortFunctionEstimate) (h71 : ArtinGalois.LabelledConfigurationBounds.BiasLengthSymmetrySize₂) (h72 : ArtinGalois.LabelledConfigurationBounds.IntegratedMeanBound) (h92a : ArtinGalois.A9.FlatDifferenceMeanBound) :
    ArtinGalois.A9.FlatReplacementEstimate := by
  intro B c Y p hA hY hcl
  obtain ⟨e₀, he₀⟩ := h72 c
  obtain ⟨f₂, hf₂⟩ := h92a B c Y p hA hY hcl
  refine ⟨max (max e₀ f₂) 0, fun e₂ he₂ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at he₂
  obtain ⟨⟨he₂0, he₂a⟩, he₂p⟩ := he₂
  obtain ⟨f₃, hf₃⟩ := hf₂ e₂ he₂a
  obtain ⟨N₀, hN₀⟩ := he₀ e₂ he₂0
  refine ⟨max f₃ 0, fun e₃ he₃ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at he₃
  obtain ⟨f₄, hf₄⟩ := hf₃ e₃ he₃.1
  obtain ⟨N₁, hN₁⟩ := g_sq hP hPt h52 c he₃.2
  refine ⟨f₄, fun e₄ he₄ => ?_⟩
  obtain ⟨ra, Na, hNa⟩ := hf₄ e₄ he₄
  refine ⟨max ra 2, max N₀ (max N₁ Na), fun W hN hW => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hN0, hN1, hNA⟩ := hN
  intro ε hε
  obtain ⟨C, hC⟩ := exists_twiceDiffBoundedCut_twoPointCutoff
  obtain ⟨Kk, hKk0, hKk⟩ := integral_norm_kk_line_le hcut
  obtain ⟨-, -, -, hε₁, -, h200, -⟩ := consts B
  have hε₁1 : ε₁ B ≤ 1 / 2 := by
    obtain ⟨ha, hd0, hd, -, -, -, hA₁⟩ := consts B
    nlinarith
  set n₀ := p.natDegree
  set h := hh B n₀ with hhd
  set NB := 2 + h * 2 + (2 + h * 2) + (2 + h * 2 + (2 + h * 2)) with hNBd
  obtain ⟨P, hPdef⟩ : ∃ P, P = 2 * h + 9 := ⟨_, rfl⟩
  obtain ⟨e, hedef⟩ : ∃ e, e = ε / P := ⟨_, rfl⟩
  have hP0 : (0 : ℝ) < P := Nat.cast_pos.2 (hPdef ▸ Nat.succ_pos _)
  have he : 0 < e := hedef ▸ div_pos hε hP0
  obtain ⟨K₅, T₄, -, hT₄⟩ := hN₀ B W hN0 hW NB e he
  obtain ⟨K₆, T₆, hK₆, hT₆⟩ := hN₁ B W hN1 hW e he
  obtain ⟨K₇, T₇, hK₇, hT₇⟩ := hNa W hNA hW e he
  obtain ⟨K₀, hK1, hKC, T₀, hT₀⟩ := members hM hP h31 h61 h71 hW he₂p (le_refl NB) he (max K₅ (max K₆ K₇))
  simp only [max_le_iff] at hKC
  set W₀ := max 1 (C * ((2 * aa B + 4) * W.N + 2) * (2 * Real.exp (W.N + 1)) * LargeMemberFactorialConstant W.N h *
    (Real.exp e₄ * Kk)) with hW₀
  refine ⟨W₀ ^ 2 * K₀ ^ P, max (max T₀ T₄) (max T₆ T₇), by positivity, fun i hTi => ?_⟩
  simp only [max_le_iff] at hTi
  obtain ⟨⟨t0, t4⟩, t6, t7⟩ := hTi
  have hT : 0 < W.T i := by linarith [hW.T1 i]
  obtain ⟨R, hR⟩ : ∃ R, R = K₀ * W.T i ^ e := ⟨_, rfl⟩
  have M := hR ▸ hT₀ i t0 K₀ le_rfl
  have hR1 : 1 ≤ R := M.big.facts.1
  have hKR : ∀ {K : ℝ}, K ≤ K₀ → K * W.T i ^ e ≤ R := fun hK =>
    hR ▸ mul_le_mul_of_nonneg_right hK (by positivity)
  have hmass : ∀ τ, 0 ≤ W.mass i τ := hW.a5.pos i
  have h72' : IntegratedMeanBoundAt W c i e₂ NB R := fun U _ μ G a h1 h2 h3 h4 =>
    (hT₄ i t4 U μ G a h1 h2 h3 h4).trans (mul_le_mul_of_nonneg_right (hKR hKC.1)
      (integral_nonneg fun _ => norm_nonneg _))
  intro vdm ψ η j hadm θ J g hJ hg
  have hCh := adm_choice hW hY (le_max_right ra 2) hadm
  obtain ⟨-, -, hΛ0, hΛ⟩ := lam_le M.big hCh.hh' M.hlX hCh.hj1 hCh.hj2
  set v : ℤ → ℂ := fun t => (ArtinGalois.A9.σ W : ℂ) + (t + θ : ℝ) * I with hv
  have hvr : ∀ t, (v t).re = ArtinGalois.A9.σ W := fun t => by simp [hv]
  have hmem := fun t t' => tail_member M hCh vdm e₃ e₄ hC hKk hKk0 (le_max_right 1 _) (hvr t) (hvr t')
  set G := fun t t' => KernelProductChange W i vdm ψ η j e₃ e₄ (ArtinGalois.A9.ηlo W i) (v t) (v t') with hG
  have hlen : Real.exp (2 * Λ W i h j) * Real.exp (2 * Λ W i h j) ≤ W.X i ^ (c.A - 1) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hX0, -⟩ := M.big.facts
    rw [← Real.exp_add, show W.X i ^ (c.A - 1) = Real.exp ((c.A - 1 : ℕ) * ArtinGalois.A9.lX W i) by
      rw [Real.exp_nat_mul, ArtinGalois.A9.lX, Real.exp_log hX0], Nat.cast_sub hW.A1.1]
    refine Real.exp_le_exp.2 ?_
    have h4 : 4 * (A₁ B : ℝ) ≤ (c.A : ℝ) - 1 := by
      refine le_trans ?_ (le_sub_iff_add_le.2 hA)
      rw [le_div_iff₀ hε₁]
      calc 4 * (A₁ B : ℝ) * ε₁ B ≤ 4 * (A₁ B : ℝ) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hε₁1 (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        _ = _ := by ring
    have hl : 0 ≤ ArtinGalois.A9.lX W i := by linarith [M.big.facts.2.2.2.2.1]
    calc 2 * Λ W i h j + 2 * Λ W i h j ≤ 4 * ((A₁ B : ℝ) * ArtinGalois.A9.lX W i) := by linarith only [hΛ]
      _ = 4 * (A₁ B : ℝ) * ArtinGalois.A9.lX W i := by ring
      _ ≤ _ := by push_cast; exact mul_le_mul_of_nonneg_right h4 hl
  have hQ : ∀ t t', ‖W.E i fun z => g t t' z *
      ArtinGalois.A9.LowProductTail W c i vdm ψ η j e₂ e₃ e₄ (v t) (v t') z‖ ≤ R ^ 4 * ∫ s, ‖G t t' s‖ := by
    intro t t'
    obtain ⟨-, -, i1, i2, i3, i4, -⟩ := hmem t t'
    have hr := rep_intV M.env i1 i2 (by omega : 2 + h * 2 + (2 + h * 2) ≤ NB) i3 i4
      (le_refl (Real.exp (2 * Λ W i h j)))
    have hm := rep_moment M.env (le_trans zero_le_one hR1) h72' hr (Real.one_le_exp (by positivity)) 1
      (by omega) (by rw [pow_one]; exact hlen)
    have hgsq := (hT₆ i t6 (g t t') (hg t t').1 (hg t t').2).trans
      (pow_le_pow_left₀ (by positivity) (hKR hKC.2.1) 2)
    have h2 := e_cs hmass (g t t') (fun z => ArtinGalois.A9.LowProductTail W c i vdm ψ η j e₂ e₃ e₄ (v t) (v t') z)
    set Bd := ∫ s, ‖G t t' s‖
    have hB0 : 0 ≤ Bd := integral_nonneg fun _ => norm_nonneg _
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h2.trans ?_)
    refine (mul_le_mul hgsq hm (Finset.sum_nonneg fun τ _ => mul_nonneg (hmass τ) (by positivity))
      (by positivity)).trans ?_
    calc R ^ 2 * (R * (R * (R * Bd) ^ (2 * 1))) = R ^ 6 * Bd ^ 2 := by ring
      _ ≤ R ^ 8 * Bd ^ 2 := by gcongr <;> norm_num [hR1]
      _ = _ := by ring
  have hS : ∑ t ∈ J, ∑ t' ∈ J, ∫ s, ‖G t t' s‖ ≤
      R * W.T i ^ (3 / 2 : ℝ) * (W₀ * R ^ (h + 2) * W.T i ^ (1 / 20 : ℝ)) ^ 2 := by
    set q := fun s => ‖ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ (ArtinGalois.A9.ηlo W i) (ArtinGalois.A9.σ W : ℂ) s‖ with hq
    obtain ⟨q1, q2, -⟩ := tail_member M hCh vdm e₃ e₄ hC hKk hKk0 (le_max_right 1 _)
      (Complex.ofReal_re (ArtinGalois.A9.σ W)) (Complex.ofReal_re (ArtinGalois.A9.σ W))
    have hint : ∀ t t', Integrable (fun s => ‖G t t' s‖) := fun t t' => (hmem t t').2.2.1.norm
    have hqq : Integrable (fun s : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h => q s.1 * q s.2) := by
      rw [Measure.volume_eq_prod]; exact q1.norm.mul_prod q1.norm
    calc ∑ t ∈ J, ∑ t' ∈ J, ∫ s, ‖G t t' s‖ = ∫ s, ∑ t ∈ J, ∑ t' ∈ J, ‖G t t' s‖ := by
          rw [integral_finsetSum J fun t _ => integrable_finsetSum J fun t' _ => hint t t']
          exact Finset.sum_congr rfl fun t _ => (integral_finsetSum J fun t' _ => hint t t').symm
      _ ≤ ∫ s : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h, R * W.T i ^ (3 / 2 : ℝ) * (q s.1 * q s.2) := by
          refine integral_mono (integrable_finsetSum J fun t _ => integrable_finsetSum J fun t' _ => hint t t')
            (hqq.const_mul _) fun s => ?_
          have h1 := (hT₇ i t7 vdm ψ η j (adm_mono (le_max_left ra 2) hadm) θ J s.1 s.2 hJ).trans
            (mul_le_mul_of_nonneg_right (hKR hKC.2.2) (by positivity))
          have e1 : ∀ t t', ‖G t t' s‖ =
              q s.1 * q s.2 * ‖ArtinGalois.A9.PairingTail W i ψ e₃ (v t) (v t') s.1 s.2‖ := fun t t' => by
            simp only [hG, hq, KernelProductChange, norm_mul, RCLike.norm_conj]
            rw [QG_eq_of_re_eq (u := v t) (u' := (ArtinGalois.A9.σ W : ℂ)) (by simp [hv]),
              QG_eq_of_re_eq (u := v t') (u' := (ArtinGalois.A9.σ W : ℂ)) (by simp [hv])]
          simp only [e1, ← Finset.mul_sum]
          rw [mul_comm (R * _)]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = R * W.T i ^ (3 / 2 : ℝ) * ((∫ s, q s) * ∫ s, q s) := by
          rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul q q]
      _ ≤ _ := by
          rw [sq]
          have h0 : 0 ≤ ∫ s, q s := integral_nonneg fun _ => norm_nonneg _
          gcongr
  calc _ ≤ ∑ t ∈ J, ∑ t' ∈ J, R ^ 4 * ∫ s, ‖G t t' s‖ :=
        Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => hQ t t'
    _ ≤ R ^ 4 * (R * W.T i ^ (3 / 2 : ℝ) * (W₀ * R ^ (h + 2) * W.T i ^ (1 / 20 : ℝ)) ^ 2) := by
        simp only [← Finset.mul_sum]; gcongr
    _ = W₀ ^ 2 * R ^ (2 * h + 9) * (W.T i ^ (3 / 2 : ℝ) * W.T i ^ (1 / 20 : ℝ) * W.T i ^ (1 / 20 : ℝ)) := by ring
    _ = _ := by
        rw [← Real.rpow_add hT, ← Real.rpow_add hT, show (2 * h + 9) = P by omega, hR, mul_pow,
          ← Real.rpow_natCast (W.T i ^ e), ← Real.rpow_mul hT.le, hedef, div_mul_cancel₀ _ hP0.ne']
        rw [show (3 / 2 + 1 / 20 + 1 / 20 : ℝ) = 8 / 5 by norm_num]
        ring

end ArtinGaloisProofs.LowProductMeanSteps
