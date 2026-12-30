import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LocalEquation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.LaurentPolynomials

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs.FactorsLeaf
open GeneralLinearForms.LanglandsGroupStatements hiding st st_diff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.SelbergMembership_one (st st_diff st_ne invGammaProd_differentiable invGammaProd_ne_zero_of_re_pos)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu IsTrivialAtInfinityAndOn₂)
open GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Pairs.Equation

theorem fourier {c : ℤ → ℂ} (h : ∀ t : ℝ, HasSum (fun k => c k * exp (k * t * I)) 0) (j : ℤ) : c j = 0 := by
  have s : Summable fun k => ‖c k‖ := by simpa using (h 0).summable.norm
  have := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := 2 * Real.pi) (F := fun k (t : ℝ) => c k * exp ((k - j : ℤ) * I * t)) (f := fun _ => 0)
    (fun k _ => ‖c k‖) (fun k => Continuous.aestronglyMeasurable (by fun_prop)) (fun k => .of_forall fun t _ => by
      rw [norm_mul, show ((k - j : ℤ) : ℂ) * I * t = (((k - j : ℤ) * t : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, mul_one])
    (.of_forall fun _ _ => s) intervalIntegrable_const (.of_forall fun t _ => by
      convert (h t).mul_right (exp (-(j * t * I))) using 2 with k
      · rw [mul_assoc (c k), ← exp_add]; congr 2; push_cast; ring
      · rw [zero_mul])
  have e := this.unique (hasSum_single j fun k hk => by
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.2 (sub_ne_zero.2 hk)) I_ne_zero),
      show ((k - j : ℤ) : ℂ) * I * (2 * Real.pi : ℝ) = (k - j : ℤ) * (2 * Real.pi * I) by push_cast; ring, exp_int_mul_two_pi_mul_I]
    simp)
  simpa using e

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {F F' G : ℂ → ℂ}
variable (v) in
def Ser (F : ℂ → ℂ) : Prop := ∃ a : ℤ → ℂ, (∀ᶠ k in atBot, a k = 0) ∧ ∀ s : ℂ, 0 < s.re → HasSum (fun k => a k * qs v s ^ k) (F s)

theorem Ser.mul (h : Ser v F) (hG : G ∈ laurent v) : Ser v (G * F) := by
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    obtain ⟨a, a0, h⟩ := h
    refine ⟨fun k => a (k - j), (tendsto_atBot_add_const_right _ (-j) tendsto_id).eventually a0, fun s hs => ?_⟩
    rw [← (Equiv.addRight j).hasSum_iff]
    convert (h s hs).mul_left (qs v s ^ j) using 2 with k
    simp [zpow_add₀ (residueCardCpow_ne s)]; ring
  | zero => exact ⟨0, by simp, fun s _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, a0, ha⟩ := hx
    obtain ⟨b, b0, hb⟩ := hy
    exact ⟨a + b, (a0.and b0).mono fun k h => by simp [h], fun s hs => by simpa [add_mul] using (ha s hs).add (hb s hs)⟩
  | smul z x _ hx =>
    obtain ⟨a, a0, ha⟩ := hx
    exact ⟨z • a, a0.mono fun k h => by simp [h], fun s hs => by simpa [mul_assoc] using (ha s hs).mul_left z⟩

theorem zp (a : ℂ) (j : ℤ) : (fun s => a * qs v s ^ j) ∈ laurent v := (laurent v).smul_mem a (Submodule.subset_span ⟨j, rfl⟩)

theorem diff (hG : G ∈ laurent v) : Differentiable ℂ G := by
  induction hG using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact differentiable_residueCardCpow.zpow (.inl residueCardCpow_ne)
  | zero => exact differentiable_const _
  | add x y _ _ hx hy => exact hx.add hy
  | smul z x _ hx => exact hx.const_smul z

theorem poly (h : Ser v F) (h' : Ser v F') (e : ∀ s : ℂ, 0 < s.re → s.re < 1 → F' (1 - s) = F s) : ∃ G ∈ laurent v, ∀ s : ℂ, 0 < s.re → G s = F s := by
  obtain ⟨a, a0, ha⟩ := h
  obtain ⟨b, b0, hb⟩ := h'
  have l : (Real.log (q v) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.log_pos one_lt_q).ne'
  have w (t : ℝ) (k : ℤ) : qs v (1 / 2 - (t / Real.log (q v) : ℝ) * I) ^ k = qs v (1 / 2) ^ k * exp (k * t * I) := by
    rw [EpsilonFactors₂.Loc.residueCpow_eq_exp, EpsilonFactors₂.Loc.residueCpow_eq_exp, ← exp_int_mul, ← exp_int_mul, ← exp_add, ofReal_div]
    congr 1; field_simp; ring
  have z := fourier (c := fun k => a k * qs v (1 / 2) ^ k - b (-k) * qs v (1 / 2) ^ (-k)) fun t => by
    have r (t : ℝ) : (1 / 2 - t * I : ℂ).re = 1 / 2 := by simp
    have h1 := ha (1 / 2 - (t / Real.log (q v) : ℝ) * I) (by rw [r]; norm_num)
    have h2 := (Equiv.neg ℤ).hasSum_iff.2 (hb (1 / 2 - (-t / Real.log (q v) : ℝ) * I) (by rw [r]; norm_num))
    rw [← e _ (by rw [r]; norm_num) (by rw [r]; norm_num), show (1 - (1 / 2 - (t / Real.log (q v) : ℝ) * I) : ℂ) = 1 / 2 - (-t / Real.log (q v) : ℝ) * I by rw [neg_div, ofReal_neg]; ring] at h1
    convert h1.sub h2 using 2 with k
    · simp only [Function.comp, Equiv.neg_apply, w]
      push_cast; ring_nf
    · rw [sub_self]
  have fin : a.support.Finite := by
    rw [← compl_compl a.support, ← mem_cofinite, Int.cofinite_eq, mem_sup]
    refine ⟨a0.mono fun k h => by simpa using h, (tendsto_neg_atTop_atBot.eventually b0).mono fun k h => ?_⟩
    simpa [h, zpow_ne_zero k (residueCardCpow_ne (v := v) 2⁻¹)] using z k
  refine ⟨∑ k ∈ fin.toFinset, fun s => a k * qs v s ^ k, sum_mem fun k _ => zp _ _, fun s hs => ?_⟩
  rw [Finset.sum_apply]
  exact (hasSum_sum_of_ne_finset_zero fun k hk => by simp at hk; simp [hk]).unique (ha s hs)

theorem mul_mem {M : Submodule ℂ (ℂ → ℂ)} (h : ∀ k : ℤ, (fun s => qs v s ^ k) * F ∈ M) (hG : G ∈ laurent v) : G * F ∈ M := by
  induction hG using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h j
  | zero => rw [zero_mul]; exact M.zero_mem
  | add x y _ _ hx hy => rw [add_mul]; exact M.add_mem hx hy
  | smul z x _ hx => rw [smul_mul_assoc]; exact M.smul_mem z hx

theorem has (L : Place v) {n m} (le : m ≤ n) (𝒟 : Set (Datum v n m)) {β} (hβ : SmallRoots v β) {c : ℂ} (c0 : c ≠ 0) (N : ℤ)
    (ser : ∀ d ∈ 𝒟, ∀ A ∈ [d.left le, d.right L.μ L.ψ], Converges L.μ L.ϖ n A ∧ Ser v (zeta L.μ L.ϖ n A))
    (eq : ∀ d ∈ 𝒟, ∀ s : ℂ, 0 < s.re → s.re < 1 → EpsilonFactors₂.eul' v β (qs v s) * zeta L.μ L.ϖ n (d.right L.μ L.ψ) (1 - s) = c * qs v s ^ N * eulerFactorPolynomial β (qs v s) * zeta L.μ L.ϖ n (d.left le) s)
    (mon : ∀ k : ℤ, (∃ d ∈ 𝒟, ∀ s, zeta L.μ L.ϖ n (d.left le) s = qs v s ^ k) ∧ ∃ d ∈ 𝒟, ∀ s, zeta L.μ L.ϖ n (d.right L.μ L.ψ) s = qs v s ^ k) :
    HasFactors L.μ L.ψ L.ϖ le 𝒟 β fun s => c * qs v s ^ N := by
  have A := s_laurent K v
  have qq (s : ℂ) : qs v (1 - s) = (q v : ℂ)⁻¹ * (qs v s)⁻¹ := by
    rw [qs, qs, neg_sub, cpow_sub _ _ (EpsilonFactors₂.Loc.q0 v), cpow_neg, inv_inv, cpow_one, div_eq_inv_mul]
  have ee (s : ℂ) : eulerFactorPolynomial (β.map conj) (qs v (1 - s)) = EpsilonFactors₂.eul' v β (qs v s) := by rw [qq, EpsilonFactors₂.Loc.eul'_eq]
  have inv (s : ℂ) : c⁻¹ * qs v s ^ (-N) * (c * qs v s ^ N) = 1 := by
    have := zpow_ne_zero N (residueCardCpow_ne (v := v) s)
    rw [_root_.zpow_neg]; field_simp
  have E : ∀ d ∈ 𝒟, ∃ F F', IsRatio L.μ L.ϖ n β (d.left le) F ∧ IsRatio L.μ L.ϖ n (β.map conj) (d.right L.μ L.ψ) F' ∧ ∀ s, F' (1 - s) = c * qs v s ^ N * F s := fun d hd => by
    obtain ⟨c1, s1⟩ := ser d hd (d.left le) (by simp)
    obtain ⟨c2, s2⟩ := ser d hd (d.right L.μ L.ψ) (by simp)
    have s2 := s2.mul (A.euler (β.map conj)).1
    obtain ⟨G, hG, e⟩ := poly (s1.mul (A.euler β).1) (s2.mul (A.bar _ (zp c⁻¹ (-N))).2) fun s s0 s1 => by
      simp only [Pi.mul_apply, sub_sub_cancel, ee, eq d hd s s0 s1]
      linear_combination eulerFactorPolynomial β (qs v s) * zeta L.μ L.ϖ n (d.left le) s * inv s
    have g := (A.bar _ (A.mul _ (zp c N) _ hG)).2
    refine ⟨G, _, ⟨hG, c1, e⟩, ⟨g, c2, ?_⟩, fun s => by simp⟩
    refine ident (oGt 0) (convex_halfSpace_re_gt 0) ((oGt 0).inter (oLt 1)) (z := 1 / 2) (by simp) ⟨by simp, by norm_num⟩ (diff g).differentiableOn (series_diff s2.choose_spec.2) fun s hs => ?_
    have s0 : 0 < (1 - s).re := by simpa using hs.2
    have := eq d hd (1 - s) s0 (by simpa using hs.1)
    rw [← ee, sub_sub_cancel] at this
    simp only [Pi.mul_apply, this, e _ s0, mul_assoc]
  have U {β} {B : GLv v m → ℂ} {F F'} (h : IsRatio L.μ L.ϖ n β B F) (h' : IsRatio L.μ L.ϖ n β B F') : F = F' :=
    A.same 0 _ h.1 _ h'.1 fun s hs => (h.2.2 s hs).trans (h'.2.2 s hs).symm
  have l : Submodule.span ℂ {F | ∃ d ∈ 𝒟, IsRatio L.μ L.ϖ n β (d.left le) F} = laurent v := by
    refine le_antisymm (Submodule.span_le.2 fun F ⟨d, _, h⟩ => h.1) fun G hG => ?_
    obtain ⟨a, ha, b, hb, h⟩ := A.bezout β hβ
    rw [show G = (G * a) * (fun s => eulerFactorPolynomial β (qs v s)) + (G * b) * fun s => EpsilonFactors₂.eul' v β (qs v s) from funext fun s => by
      simp only [Pi.mul_apply, Pi.add_apply]; linear_combination -G s * h s]
    refine add_mem (mul_mem (fun k => ?_) (A.mul _ hG _ ha)) (mul_mem (fun k => ?_) (A.mul _ hG _ hb))
    · obtain ⟨d, hd, h⟩ := (mon k).1
      exact Submodule.subset_span ⟨d, hd, A.mul _ (Submodule.subset_span ⟨k, rfl⟩) _ (A.euler β).1, (ser d hd _ (by simp)).1, fun s _ => by rw [h, mul_comm]; rfl⟩
    · obtain ⟨d, hd, h⟩ := (mon (-(k + N))).2
      obtain ⟨F, F', h1, h2, e⟩ := E d hd
      obtain rfl := A.same 0 _ h2.1 _ (A.mul _ (A.euler (β.map conj)).1 _ (Submodule.subset_span ⟨-(k + N), rfl⟩)) fun s hs => by rw [h2.2.2 s hs, h]; rfl
      suffices (fun s => qs v s ^ k) * (fun s => EpsilonFactors₂.eul' v β (qs v s)) = (c * (q v : ℂ) ^ (-(k + N))) • F from this ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, hd, h1⟩)
      ext s
      have := e s
      simp only [Pi.mul_apply, ee] at this
      rw [qq, ← mul_inv, _root_.inv_zpow', neg_neg, mul_zpow, zpow_add₀ (residueCardCpow_ne s)] at this
      have q0 := zpow_ne_zero (k + N) (EpsilonFactors₂.Loc.q0 v)
      apply mul_left_cancel₀ (mul_ne_zero q0 (zpow_ne_zero N (residueCardCpow_ne (v := v) s)))
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, _root_.zpow_neg]
      linear_combination this - c * qs v s ^ N * F s * mul_inv_cancel₀ q0
  refine ⟨E, l, le_antisymm (Submodule.span_le.2 fun F ⟨d, _, h⟩ => h.1) fun G hG => ?_⟩
  have T : ∀ G ∈ laurent v, (fun s => c * qs v (1 - s) ^ N * G (1 - s)) ∈ Submodule.span ℂ {F | ∃ d ∈ 𝒟, IsRatio L.μ L.ϖ n (β.map conj) (d.right L.μ L.ψ) F} := fun G hG => by
    rw [← l] at hG
    induction hG using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, hd, h⟩ := hx
      obtain ⟨F, F', h1, h2, e⟩ := E d hd
      simp only [U h h1, ← e, sub_sub_cancel]
      exact Submodule.subset_span ⟨d, hd, h2⟩
    | zero => simp only [Pi.zero_apply, mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => simp only [Pi.add_apply, mul_add]; exact Submodule.add_mem _ hx hy
    | smul z x _ hx =>
      convert Submodule.smul_mem _ z hx using 2
      simp [mul_left_comm]
  convert T _ (A.mul _ (zp c⁻¹ (-N)) _ (A.bar _ hG).2) using 2 with s
  simp only [Pi.mul_apply, sub_sub_cancel]
  linear_combination -G s * inv (1 - s)

end FactorsLeaf
open FactorsLeaf Equation GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.GammaMultiplicativity (cu)

theorem s_factors (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] (h7 : St_monomials K) (h8 : St_series K) (h9 : St_models K) (h10 : St_twists K) (h20 : St_equation K) : St_factors K := by
  refine fun hP f f' le hf hf' => ⟨?_, fun Y D v μ ψ ϖ V V' _ _ _ _ π π' i i' hY hD hμ hϖ c c' => ?_⟩
  · obtain ⟨Y, -, u, h, -⟩ := hP.2.2.1.2.2.1 f f'
    exact ⟨Y, u, (hf.and hf').mono fun w hw => h w _ _ (FunctorialLifts₂.HasSatakeParameterAt.sat hw.1) (FunctorialLifts₂.HasSatakeParameterAt.sat hw.2)⟩
  obtain ⟨L, rfl, rfl, rfl⟩ := exists_place hμ hϖ
  obtain ⟨ω, c1, c2, -⟩ := (adelic_analysis_character_statement K).1 f'
  refine ⟨cu ω v (-1), LinearMap.ext fun x => ?_, ?_⟩
  · rw [show (-1 : GodementJacquetLocalFactors.GLv v f'.n) = blockScalarDiagonal f'.n (-1) from Units.ext (by simp [blockScalarDiagonal, ← diagonal_neg]), centre h10 ⟨c1, c2⟩ c']
    rfl
  have a := (h9 v L hμ f hf 1).2.1 V π i c
  have b := (h9 v L hμ f' hf' (-1)).2.1 V' π' i' c'
  simp only [mulShift_one', mulShift_neg_one] at a b
  obtain ⟨W, W', w0, w0', ew, ew', w, w', tm⟩ := models h9 hμ hf hf'
  have hA := hP.2.2.2.1.2.1
  obtain ⟨dd, hd, -⟩ := hA.dif
  obtain ⟨-, ⟨_, _, _, ⟨_, E⟩, -⟩, -⟩ := hP.2.2.2.2.1 Y _ hY
  have q0 : 0 < q v := one_pos.trans one_lt_q
  have r0 : EpsilonFactors₂.root Y v ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => norm_ne_zero_iff.1
    (((hA.loc (Y.f j) v (hY.2.mono fun w ⟨b, hb, _⟩ => ⟨b j, hb j⟩) _ _ _).2 ⟨rfl, rfl⟩).2.1.trans_ne one_ne_zero)
  have e (s : ℂ) : cu ω v (-1) ^ (f.n - 1) * epsilon Y D v s = cu ω v (-1) ^ (f.n - 1) * EpsilonFactors₂.root Y v * qs v (-(1 / 2)) ^ (EpsilonFactors₂.cond Y v + (dd v * Y.rank : ℕ)) * qs v s ^ (EpsilonFactors₂.cond Y v + (dd v * Y.rank : ℕ)) := by
    rw [epsilon, hd D hD, ← pow_mul, ← zpow_natCast (q v), ← zpow_add₀ q0.ne', sub_eq_add_neg, cpow_add _ _ (ofReal_ne_zero.2 (zpow_ne_zero _ q0.ne')), ← EpsilonFactors₂.Loc.cpow_neg_eq_residueCpow_zpow, ← EpsilonFactors₂.Loc.cpow_neg_eq_residueCpow_zpow, neg_neg]
    ring
  rw [a, b, funext e]
  refine has L le _ (fun z hz => ⟨((E v).2 z hz).1, (pow_le_one₀ (norm_nonneg _) ((E v).2 z hz).2).trans_lt one_lt_q⟩)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.1 ((c1.abs _).trans_ne one_ne_zero))) r0) (zpow_ne_zero _ (residueCardCpow_ne _))) _
    (fun d hd A hA => ((h8 v L _ _ le f'.pos).2 d (tm hP hd) A hA).2) (fun d hd s s0 s1 => ?_) fun k => ?_
  · have := h20 hP v L f f' le ω Y D hμ hf hf' ⟨c1, c2⟩ hY hD d hd s s0 s1
    rwa [e] at this
  · rw [← ew, ← ew']
    exact h7 v L _ _ le W W' k f'.pos w w' w0 w0'

end GeneralLinearForms.Pairs
