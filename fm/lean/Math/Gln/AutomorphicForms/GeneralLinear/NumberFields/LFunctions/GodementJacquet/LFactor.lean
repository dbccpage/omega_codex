import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GodementJacquet GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Main.Top
open GeneralLinearForms.SpinorDefinitions (TranslatedInnerProduct)
open GeneralLinearForms.EpsilonFactors₂ (eul')
open GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore (rationalRepresentation_single rationalRepresentation_mul_const ballChar_eq_indicatorChar)
namespace Factor
variable {K : Type} [Field K] [NumberField K] {v : Pl K}

theorem pow_mem (j : ℤ) : (fun s => qs v s ^ j) ∈ laurent v := Submodule.subset_span ⟨j, rfl⟩

theorem testFunction_mul_right {n : ℕ} {Φ} (hΦ : Φ ∈ TsF (v.adicCompletion K) n) (h : GLv v n) : (fun x => Φ (of.symm (of x * h.val))) ∈ TsF (v.adicCompletion K) n := by
  have c : ∀ g : GLv v n, Continuous fun x : Mx n (v.adicCompletion K) => of.symm (of x * g.val) := fun g => Continuous.matrix_mul continuous_id continuous_const
  let e : Mx n (v.adicCompletion K) ≃ₜ Mx n (v.adicCompletion K) :=
    { toFun x := of.symm (of x * h.val), invFun x := of.symm (of x * (h⁻¹).val)
      left_inv x := by simp only [Equiv.apply_symm_apply, mul_assoc, Units.mul_inv, mul_one, Equiv.symm_apply_apply]
      right_inv x := by simp only [Equiv.apply_symm_apply, mul_assoc, Units.inv_mul, mul_one, Equiv.symm_apply_apply]
      continuous_toFun := c h, continuous_invFun := c h⁻¹ }
  exact ⟨hΦ.1.comp_continuous (c h), hΦ.2.comp_homeomorph e⟩

theorem det_onto {n : ℕ} (hn : 0 < n) (j : ℤ) : ∃ h : GLv v n, ‖h.val.det‖ = q v ^ j := by
  obtain ⟨t, ht⟩ := v.valuedAdicCompletion_surjective K (WithZero.exp (- -j))
  have t0 : t ≠ 0 := fun z => by simp [z] at ht; exact WithZero.exp_ne_zero ht.symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨blockScalarDiagonal 1 (Units.mk0 t t0), ?_⟩
  rw [← neg_neg j, ← (((adelic_analysis_basis_statement K).nrm v t).2.1 (-j)).1 ht]
  simp [blockScalarDiagonal]

theorem all (L : LaurentRingRules v) {β} (hβ : SmallRoots v β) {J : Submodule ℂ (ℂ → ℂ)} (hJ : ∀ j : ℤ, ∀ F ∈ J, (fun s => qs v s ^ j) * F ∈ J)
    (h : (fun s => eulerFactorPolynomial β (qs v s)) ∈ J) (h' : (fun s => eul' v β (qs v s)) ∈ J) : laurent v ≤ J := by
  have m : ∀ A ∈ laurent v, ∀ F ∈ J, A * F ∈ J := fun A hA F hF => by
    induction hA using Submodule.span_induction with
    | mem _ h => obtain ⟨j, rfl⟩ := h; exact hJ j F hF
    | zero => simp
    | add _ _ _ _ a b => exact add_mul _ _ F ▸ J.add_mem a b
    | smul a _ _ b => exact smul_mul_assoc a _ F ▸ J.smul_mem a b
  obtain ⟨A, hA, B, hB, e⟩ := L.bezout β hβ
  have o : (1 : ℂ → ℂ) ∈ J := by
    have := J.add_mem (m A hA _ h) (m B hB _ h')
    rwa [show A * (fun s => eulerFactorPolynomial β (qs v s)) + B * (fun s => eul' v β (qs v s)) = 1 from _root_.funext e] at this
  exact fun A hA => mul_one A ▸ m A hA 1 o

variable [AdeleTopologyProperties K] {V : Type} [AddCommGroup V] [Module ℂ V] {f : Form K} {π : Representation ℂ (GLv v f.n) V} {i : V →ₗ[ℂ] G K f.n → ℂ}
  (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure]

theorem lin (C : MatrixCoefficientRules f π i) (y : V) : ∃ l : Module.Dual ℂ V, ∀ x, l x = TranslatedInnerProduct (i x) (i y) 1 := by
  obtain ⟨b, hb, -⟩ := C.form
  refine ⟨⟨⟨fun x => b.inner y x, fun x x' => ?_⟩, fun a x => ?_⟩, fun x => hb x y⟩
  · rw [← b.conj_inner_symm, b.add_left, map_add, b.conj_inner_symm, b.conj_inner_symm]
  · show b.inner y (a • x) = a * b.inner y x
    rw [← b.conj_inner_symm, b.smul_left, map_mul, b.conj_inner_symm, conj_conj]

theorem ex (h2 : St_series K) (H : IsComponent f π i) (M : LocalModelRules f π i) (C : MatrixCoefficientRules f π i) {β : Multiset ℂ} {o} (ho : HasRationalZetaIntegral v f o) (hβ : ∀ z ≠ 0, o z ≤ β.count z)
    {Φ} (hΦ : Φ ∈ TsF (v.adicCompletion K) f.n) (x y : V) : ∃ F, IsQuotient μ β Φ (coef f π i x y) F := by
  have : ∃ e₁ : ℤ, ∀ e > e₁, TA v μ β Φ e (i x) = 0 := by
    by_cases x0 : x = 0
    · refine ⟨0, fun e _ => Finset.sum_eq_zero fun k _ => smul_eq_zero_of_right _ (_root_.funext fun g => ?_)⟩
      simp [x0, LocalMatrixIntegral, ex0]
    · exact s_LocalZetaFunction_St_o2s K v μ f o β ho hβ _ (H.cl x x0) Φ hΦ
  obtain ⟨e₁, he⟩ := this
  choose x' hx hs using fun e => C.shells μ x e Φ hΦ
  obtain ⟨l, hl⟩ := lin C y
  refine (h2 v μ f.n Φ hΦ _ (C.bounded x y)).ex β ((eventually_gt_atTop e₁).mono fun e h => ?_)
  have z : ∑ k ∈ Finset.range (β.card + 1), ((eulerPolynomial₃ β).coeff k * qe v f.n 0 (-(k : ℤ))) • x' (e - k) = 0 :=
    M.inj (by rw [map_zero, ← he e h, TA, map_sum]; simp only [map_smul, hx])
  have := congrArg l z
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at this
  simpa only [hl, ← hs] using this

theorem scal (M : LocalModelRules f π i) (C : MatrixCoefficientRules f π i) {Φ} (hΦ : Φ ∈ TsF (v.adicCompletion K) f.n) {x : V} (y : V) {a : ℤ → ℂ}
    (h : ∀ e g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Φ) (i x) g = a e * i x g) : shell μ Φ (coef f π i x y) = fun e => a e * TranslatedInnerProduct (i x) (i y) 1 := by
  funext e
  obtain ⟨x', hx, hs⟩ := C.shells μ x e Φ hΦ
  obtain ⟨l, hl⟩ := lin C y
  have : x' = a e • x := M.inj (by rw [hx, map_smul]; exact _root_.funext (h e))
  rw [hs, ← hl, ← hl, this, map_smul, smul_eq_mul]

theorem ball_indicator_mem_testFunction {n : ℕ} {t : v.adicCompletion K} (t0 : t ≠ 0) (t1 : ‖t‖ < 1) : BallIndicator v t (of.symm 1) ∈ TsF (v.adicCompletion K) n :=
  have ⟨μ, _⟩ := (s_GodementJacquet_St_lcF K v).2.1
  (congruence_indicator_is_test_function K v n μ t t0 t1).1

theorem truncatedChar_mem_testFunction {n : ℕ} {D} (hD : IsDif D) {t : v.adicCompletion K} (t0 : t ≠ 0) (t1 : ‖t‖ < 1) : TruncatedTraceCharacter₂ v n (‖pv v D.val‖ / ‖t‖) ∈ TsF (v.adicCompletion K) n :=
  ballChar_eq_indicatorChar v n _ ▸ (s_LocalZetaFunction_St_ball K v n _ _ t _ (EpsilonFactors₂.Loc.chr hD) t1.le (div_pos (EpsilonFactors₂.Loc.chr (v := v) hD).pos (norm_pos_iff.2 t0))).1

theorem test (L : LaurentRingRules v) (h2 : St_series K) (h4 : St_fourier K) (H : IsComponent f π i) (M : LocalModelRules f π i) (C : MatrixCoefficientRules f π i) {o} (ho : HasRationalZetaIntegral v f o)
    (hβ : ∀ z ≠ 0, o z ≤ (Local.lr (FunctorialLifts₂.sat f) v).count z) {j c D} {t : v.adicCompletion K} {x} (y) (hG : HasGamma μ f j c) (hD : IsDif D) (t0 : t ≠ 0) (t1 : ‖t‖ < 1) (x0 : x ≠ 0)
    (hx : HasLevelAlong v (finitePlaceEmbedding v) t (i x)) :
    IsQuotient μ (Local.lr (FunctorialLifts₂.sat f) v) (BallIndicator v t (of.symm 1)) (coef f π i x y) (fun s => TranslatedInnerProduct (i x) (i y) 1 * ballVolume μ f.n ‖t‖ * eulerFactorPolynomial (Local.lr (FunctorialLifts₂.sat f) v) (qs v s)) ∧
    IsQuotient μ (Local.lr (FunctorialLifts₂.sat f) v) (TruncatedTraceCharacter₂ v f.n (‖pv v D.val‖ / ‖t‖)) (coef f π i x y) fun s => TranslatedInnerProduct (i x) (i y) 1 * c * qs v s ^ j * eul' v (Local.lr (FunctorialLifts₂.sat f) v) (qs v s) := by
  constructor
  · have hΦ := ball_indicator_mem_testFunction (n := f.n) t0 t1
    obtain ⟨F, hF⟩ := ex μ h2 H M C ho hβ hΦ x y
    have e := scal μ M C hΦ y (a := fun e => if e = 0 then (ballVolume μ f.n ‖t‖ : ℂ) else 0) fun e g => by
      rw [(h4 v μ f.n D t hD t0 t1).mean _ _ _ hx, ite_mul, zero_mul]
    simp only [ite_mul, zero_mul] at e
    have k := (h2 v μ f.n _ hΦ _ (C.bounded x y)).val _ F _ _ hF (e ▸ rationalRepresentation_single v f.n _)
    convert hF using 2 with s
    have := k s
    rw [eval_one, eval_C] at this
    linear_combination -this
  · have hΦ := truncatedChar_mem_testFunction (n := f.n) hD t0 t1
    obtain ⟨F, hF⟩ := ex μ h2 H M C ho hβ hΦ x y
    obtain ⟨a, P, Q, hG, hR, hr⟩ := hG
    have hc := H.cl x x0
    obtain ⟨ω, -, hA⟩ := s_LocalZetaFunction_St_cau K f _ {v} hc
    obtain ⟨B, hB⟩ := (hA _ (M.range x x0 ▸ LinearMap.mem_range_self i x)).1.2
    have tn := norm_pos_iff.2 t0
    have tR : ‖t‖ * (‖pv v D.val‖ / ‖t‖) = ‖pv v D.val‖ := mul_div_cancel₀ _ tn.ne'
    have sa : ∀ e g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n (‖pv v D.val‖ / ‖t‖))) (i x) g = a e * i x g := fun e g => by
      obtain ⟨R, hR, hR'⟩ := ((hG.2 _ hc).and (eventually_ge_atTop (‖pv v D.val‖ / ‖t‖))).exists
      rw [ballChar_eq_indicatorChar, s_LocalZetaFunction_St_stR K v f.n μ _ (finitePlaceEmbedding v) _ _ _ t B _ R (EpsilonFactors₂.Loc.chr hD) t0 t1 hx hB tR.ge (tR.ge.trans (mul_le_mul_of_nonneg_left hR' tn.le)) e g, ← ballChar_eq_indicatorChar]
      exact hR e g
    have k := (h2 v μ f.n _ hΦ _ (C.bounded x y)).val _ F _ _ hF (scal μ M C hΦ y sa ▸ rationalRepresentation_mul_const hR _)
    obtain ⟨σ, hσ⟩ := EpsilonFactors₂.Loc.far v hR.1
    have m := (laurent v).smul_mem (TranslatedInnerProduct (i x) (i y) 1 * c) (L.mul _ (pow_mem j) _ (L.euler (Local.lr (FunctorialLifts₂.sat f) v)).2)
    have := L.same σ F hF.1 _ m fun s hs => mul_left_cancel₀ (hσ s hs) (by
      have := hr _ (EpsilonFactors₂.Loc.residueCpow_ne_zero (v := v) s)
      rw [k, eval_mul, eval_C]
      simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      linear_combination TranslatedInnerProduct (i x) (i y) 1 * this)
    convert hF using 2 with s
    rw [this]
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, mul_assoc]

theorem dual (C : MatrixCoefficientRules f π i) : dualCoeffs π = {c | star c ∈ coeffs π} := by
  ext c
  simp only [dualCoeffs, Set.mem_ofPred_eq, C.mem]
  refine ⟨fun ⟨x, y, h⟩ => ⟨y, x, _root_.funext fun g => ?_⟩, fun ⟨x, y, h⟩ => ⟨y, x, _root_.funext fun g => ?_⟩⟩
  · have := congrFun h g⁻¹
    rw [inv_inv, C.inv] at this
    rw [Pi.star_apply, this, RCLike.star_def, conj_conj]
  · have := congrFun h g⁻¹
    rw [C.inv, Pi.star_apply, RCLike.star_def] at this
    exact star_injective this

theorem api (h1 : St_laurent K) (h2 : St_series K) (h3 : St_quotient K) (h4 : St_fourier K) (h5 : St_model K) (h6 : St_coeffs K) (h8 : St_roots K) (H : IsComponent f π i) :
    FactorProperties f π i (Local.lr (FunctorialLifts₂.sat f) v) := by
  obtain ⟨hf, M⟩ := h5 f v V π i H
  have C := h6 f v V π i H
  obtain ⟨sm, ⟨o, ho, hβ⟩, hG⟩ := (h8 v).2 f hf
  refine ⟨⟨fun z => (sm 0 z).1 rfl, fun μ _ => ⟨fun Φ hΦ c hc => ?_, le_antisymm (Submodule.span_le.2 fun F ⟨_, _, _, _, h⟩ => h.1) ?_⟩⟩,
    fun μ _ j c D t x y g hD t0 t1 x0 hx => test μ (h1 v) h2 h4 H M C ho hβ y g hD t0 t1 x0 hx⟩
  · obtain ⟨x, y, rfl⟩ := (C.mem c).1 hc
    exact ex μ h2 H M C ho hβ hΦ x y
  set J := Submodule.span ℂ {F | ∃ Φ ∈ TsF (v.adicCompletion K) f.n, ∃ c ∈ coeffs π, IsQuotient μ (Local.lr (FunctorialLifts₂.sat f) v) Φ c F}
  have mem : ∀ {Φ x y F}, Φ ∈ TsF (v.adicCompletion K) f.n → IsQuotient μ (Local.lr (FunctorialLifts₂.sat f) v) Φ (coef f π i x y) F → ∀ (a : ℂ) F', a ≠ 0 → (∀ s, F s = a * F' s) → F' ∈ J :=
    fun hΦ hF a F' a0 e => (J.smul_mem_iff a0).1 ((_root_.funext e : _ = a • F') ▸ Submodule.subset_span ⟨_, hΦ, _, (C.mem _).2 ⟨_, _, rfl⟩, hF⟩)
  have hJ : ∀ j : ℤ, ∀ F ∈ J, (fun s => qs v s ^ j) * F ∈ J := fun j F hF => by
    induction hF using Submodule.span_induction with
    | mem F h =>
      obtain ⟨Φ, hΦ, c, hc, h⟩ := h
      obtain ⟨x, y, rfl⟩ := (C.mem c).1 hc
      obtain ⟨g, hg⟩ := det_onto (v := v) f.pos j
      have := ((h3 v f.n).1 μ _ _ _ _ h).move g j hg
      rw [show (fun u => coef f π i x y (u * g)) = coef f π i (π g x) y from _root_.funext fun u => by simp only [coef, map_mul, Module.End.mul_apply]] at this
      exact mem (testFunction_mul_right hΦ g) this _ _ (zpow_ne_zero j (EpsilonFactors₂.Loc.residueCpow_ne_zero _)) fun s => mul_assoc _ _ _
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add]; exact J.add_mem a b
    | smul a _ _ b => rw [mul_smul_comm]; exact J.smul_mem a b
  have : Nontrivial V := by
    have := H.irr
    by_contra n
    have := not_nontrivial_iff_subsingleton.1 n
    exact bot_ne_top (α := Subrepresentation π) (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  obtain ⟨x, x0⟩ := exists_ne (0 : V)
  obtain ⟨S, N, -, hl, t1, -, hs⟩ := M.level x 1 x0 one_ne_zero
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  obtain ⟨j, c, c0, g⟩ := hG μ
  have t0 := (N.isUnit.map (pv v)).ne_zero
  obtain ⟨a, b⟩ := test μ (h1 v) h2 h4 H M C ho hβ x g hD t0 t1 x0 ((s_LocalZetaFunction_levelIffLocalLevel K v f.n N _).1 hs.1)
  have r0 : TranslatedInnerProduct (i x) (i x) 1 ≠ 0 := have ⟨b, hb, _⟩ := C.form; fun z => x0 (b.definite x ((hb x x).trans z))
  have v0 : (ballVolume μ f.n ‖pv v N.val‖ : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (pow_pos (mul_pos (norm_pos_iff.2 t0) (s_LocalZetaFunction_ballIndicatorTransform K v 0 μ D 1 0 0 ‹_› hD one_ne_zero).1) _).ne'
  refine all (h1 v) sm hJ (mem (ball_indicator_mem_testFunction t0 t1) a _ _ (mul_ne_zero r0 v0) fun _ => rfl) ?_
  have := hJ (-j) _ (mem (truncatedChar_mem_testFunction hD t0 t1) b _ (fun s => qs v s ^ j * eul' v _ (qs v s)) (mul_ne_zero r0 c0) fun _ => mul_assoc _ _ _)
  convert this using 2 with s
  rw [Pi.mul_apply, _root_.zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero j (EpsilonFactors₂.Loc.residueCpow_ne_zero _))]

end Factor

theorem s_factor (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] (h1 : St_laurent K) (h2 : St_series K) (h3 : St_quotient K) (h4 : St_fourier K) (h5 : St_model K) (h6 : St_coeffs K)
    (h8 : St_roots K) : St_factor K := by
  refine ⟨⟨fun f v V _ _ π i H β => ?_, fun Y γ v => (h8 v).1 Y γ⟩, fun f v V _ _ π i H => Factor.api h1 h2 h3 h4 h5 h6 h8 H⟩
  have a := (Factor.api h1 h2 h3 h4 h5 h6 h8 H).factor
  have b := (h3 v f.n).2 _ _ a
  rw [Factor.dual (h6 f v V π i H)]
  exact ⟨⟨b.1 β, fun e => e ▸ a⟩, ((h3 v f.n).2 _ _ b.2).1 β, fun e => e ▸ b.2⟩

end GeneralLinearForms.GodementJacquetLocalFactors
