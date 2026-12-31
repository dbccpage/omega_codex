import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalKernels

noncomputable section
namespace GeneralLinearForms.Arcs.LocalZetaIntegralTheory
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Matrix Filter Topology GeneralLinearForms.Main.Top
open MeasureTheory hiding integral
open GeneralLinearForms.LocalZetaFunction (eulerPolynomial₃ PrincipalCongruenceSubgroup₉ HasLevelAlong IsCongruenceBiInvariant LocalMatrixIntegral restrictToDetValuation qe ConjTransposeFourierTransform LocalMatrixFourierTransform₂ TA tc Rep LevelPartOfTranslateSpan)
open GeneralLinearForms.GodementJacquet (LocalGodementJacquetZeta TsF ex0 muM)
open RamanujanSelberg (finitePlaceEmbedding)
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties Lev pv)
open GeneralLinearForms.WhittakerRays (InCuspidalClass spn HasRationalZetaIntegral)
open GeneralLinearForms.SpinorDefinitions (TranslatedInnerProduct)
open GeneralLinearForms.LocalZetaFunction (Au LocalFunctionalEquationAt HasScalarZetaCoefficients IsSimpleVector)
open GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm GeneralLinearForms.Proofs₂.PoleOrderIdentity Polynomial
open scoped Classical ENNReal ComplexConjugate
variable {E : Type} [Field E] [NumberField E] {r : ℕ} {v : Place E}

def rho (y : LocalGeneralLinear₂ r v → ℂ) (f : GA r E → ℂ) (g : GA r E) : ℂ := intAt fun x => y x * f (g * matrixAt v x)

theorem on_mat (y : LocalGeneralLinear₂ r v) : GeneralLinearForms.ConverseTheoremPreliminaries.IsTrivialOffPlaces {v} (matrixAt v y) := by
  obtain ⟨j1, -, j3⟩ := (adelicAnalysis_aux_three_holds E r).jF v y
  exact ⟨j1, fun w hw => j3 w (by simpa using hw)⟩

theorem rho_sum (H : St_haar E) {y : LocalGeneralLinear₂ r v → ℂ} (h : IsStep y) (M : (RamanujanSelberg.Ad E)ˣ) : ∃ m : LocalGeneralLinear₂ r v →₀ ℂ, ∀ F : GA r E → ℂ, Lev {v} M F →
    (∀ g, rho y F g = Finsupp.linearCombination ℂ (fun x => F (g * matrixAt v x)) m) ∧ rho y F = ∑ x ∈ m.support, m x • fun g => F (g * matrixAt v x) := by
  obtain ⟨m, hm⟩ := intAt_eq_linearCombination H h (t := pv v M.val) (M.isUnit.map (pv v)).ne_zero
  refine ⟨m, fun F hF => ?_⟩
  have : ∀ g, rho y F g = Finsupp.linearCombination ℂ (fun x => F (g * matrixAt v x)) m := fun g => hm _ fun κ hκ x => by
    rw [_root_.map_mul, ← mul_assoc]; exact (s_LocalZetaFunction_levelIffLocalLevel E v r M F).1 hF κ hκ _
  refine ⟨this, funext fun g => ?_⟩
  rw [this, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]; rfl

theorem rho_lev (H : St_haar E) {y : LocalGeneralLinear₂ r v → ℂ} {M : (RamanujanSelberg.Ad E)ˣ} (h : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v r (pv v M.val), ∀ x, y (κ * x) = y x) (F : GA r E → ℂ) :
    Lev {v} M (rho y F) := by
  refine (s_LocalZetaFunction_levelIffLocalLevel E v r M _).2 fun κ hκ g => ?_
  have := int_left H (fun x => F (g * matrixAt v x)) (h κ hκ)
  simp only [_root_.map_mul, ← mul_assoc] at this
  exact this

variable [AdeleTopologyProperties E]

theorem pi_smul (c : ℂ) (a b : GA r E → ℂ) : TranslatedInnerProduct (fun g => c * a g) b 1 = c * TranslatedInnerProduct a b 1 := by
  unfold TranslatedInnerProduct GeneralLinearForms.RankinSelbergDefinitions.per
  rw [← integral_const_mul]
  congr 1; funext x; ring

theorem pi_rho (H : St_haar E) {f : RamanujanSelberg.Form E} {φ ψ : GA f.n E → ℂ} (hφ : InCuspidalClass f φ) {M : (RamanujanSelberg.Ad E)ˣ} (hψ : ψ ∈ LevelPartOfTranslateSpan v M φ) {y : LocalGeneralLinear₂ f.n v → ℂ} (h : IsStep y) :
    TranslatedInnerProduct (rho y ψ) ψ 1 = intAt fun x => y x * TranslatedInnerProduct ψ ψ (matrixAt v x) := by
  obtain ⟨m, hm⟩ := rho_sum H h M
  obtain ⟨ω, hω, hAu⟩ := s_LocalZetaFunction_St_cau E f φ {v} hφ
  have hL : Lev {v} M (TranslatedInnerProduct ψ ψ) := fun κ g hκ => by
    unfold TranslatedInnerProduct
    simp only [← mul_assoc, hψ.2 κ _ hκ]
  have := (hm _ hL).1 1
  simp only [rho, one_mul] at this
  rw [this, (hm ψ hψ.2).2, piSum s_LocalZetaFunction_St_pi f.pos ω hω _ hAu ψ hψ.1 _ _ _ fun x => translate_mem_translateSpan {v} φ ψ _ (on_mat x) hψ.1,
    Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [TranslatedInnerProduct, mul_one, smul_eq_mul]

theorem kill (H : St_haar E) {f : RamanujanSelberg.Form E} {φ : GA f.n E → ℂ} (hφ : InCuspidalClass f φ) {M : (RamanujanSelberg.Ad E)ˣ} {y : LocalGeneralLinear₂ f.n v → ℂ} (h : IsStep y)
    (hy : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v f.n (pv v M.val), ∀ x, y (κ * x) = y x) (h0 : ∀ ψ ∈ LevelPartOfTranslateSpan v M φ, (intAt fun x => y x * TranslatedInnerProduct ψ ψ (matrixAt v x)) = 0)
    {ψ : GA f.n E → ℂ} (hψ : InCuspidalClass f ψ) (hL : Lev {v} M ψ) : rho y ψ = 0 := by
  obtain ⟨m, hm⟩ := rho_sum H h M
  let W : Submodule ℂ (RamanujanSelberg.G E f.n → ℂ) :=
    { carrier := LevelPartOfTranslateSpan v M φ
      add_mem' := fun {a b} ha hb => ⟨(spn {v} φ).add_mem ha.1 hb.1, fun y g hy => by show a (g * y) + b (g * y) = a g + b g; rw [ha.2 y g hy, hb.2 y g hy]⟩
      zero_mem' := ⟨(spn {v} φ).zero_mem, fun y g _ => rfl⟩
      smul_mem' := fun c {a} ha => ⟨(spn {v} φ).smul_mem c ha.1, fun y g hy => by show c • a (g * y) = c • a g; rw [ha.2 y g hy]⟩ }
  have TW : ∀ a ∈ W, rho y a ∈ W := fun a ha => ⟨by
    rw [(hm a ha.2).2]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (translate_mem_translateSpan {v} φ a _ (on_mat x) ha.1), rho_lev H hy a⟩
  have Tadd : ∀ a ∈ W, ∀ b ∈ W, rho y (a + b) = rho y a + rho y b := fun a ha b hb => by
    rw [(hm _ (W.add_mem ha hb).2).2, (hm a ha.2).2, (hm b hb.2).2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← smul_add]; rfl
  have Tsm : ∀ (c : ℂ), ∀ a ∈ W, rho y (c • a) = c • rho y a := fun c a ha => by
    rw [(hm _ (W.smul_mem c ha).2).2, (hm a ha.2).2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_comm c]; rfl
  obtain ⟨ω, hω, hAu⟩ := s_LocalZetaFunction_St_cau E f φ {v} hφ
  obtain ⟨p1, p2, p3, p4⟩ := matrixCoefficient_one_sesquilinear s_LocalZetaFunction_St_pi f.pos ω hω W (fun a ha => hAu a ha.1)
  have hz := sesquilinear_eq_zero_of_polarization W (fun a b => TranslatedInnerProduct (rho y a) b 1)
    (fun a a' b ha ha' hb => by show TranslatedInnerProduct (rho y (a + a')) b 1 = _; rw [Tadd a ha a' ha', p1 _ _ _ (TW a ha) (TW a' ha') hb])
    (fun c a b ha hb => by show TranslatedInnerProduct (rho y (c • a)) b 1 = _; rw [Tsm c a ha, p2 _ _ _ (TW a ha) hb])
    (fun a b b' ha hb hb' => p3 _ _ _ (TW a ha) hb hb') (fun c a b ha hb => p4 _ _ _ (TW a ha) hb) W (Submodule.span_eq W) (by
      intro a ha b hb c _
      have := W.add_mem ha (W.smul_mem c hb)
      exact (pi_rho H hφ this h).trans (h0 _ this))
  have hact : ∀ F, Lev {v} M F → GeneralLinearForms.WhittakerRays.act (m.mapDomain (finitePlaceEmbedding v)) F = rho y F := fun F hF => funext fun g => by
    rw [GeneralLinearForms.Proofs₂.LocalZetaLinearCombination.act_mapDomain_eq_linearCombination, (hm F hF).1]; rfl
  rw [← hact ψ hL]
  refine s_WhittakerRays_St_adm2 E v f φ ψ M _ hφ hψ (fun x hx => ?_) (fun F hF => by rw [hact F hF]; exact rho_lev H hy F) (fun a ha hL' => ?_) hL
  · obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
    exact on_mat y'
  · have ha' : a ∈ W := ⟨ha, hL'⟩
    have hA' := hAu _ (TW a ha').1
    rw [hact a hL']
    exact (s_LocalZetaFunction_St_pi E f.n ω _ _ _ f.pos hω hA' hA' hA').2.2.2.2.1 (hz a ha' _ (TW a ha'))

theorem matrixCoefficient_bounded_and_conj_eq_inv {f : RamanujanSelberg.Form E} {φ ψ : GA f.n E → ℂ} (hφ : InCuspidalClass f φ) (hψ : ψ ∈ spn {v} φ) : Continuous ψ ∧ Continuous (fun x : LocalGeneralLinear₂ f.n v => TranslatedInnerProduct ψ ψ (matrixAt v x)) ∧
    (∃ C, ∀ x : LocalGeneralLinear₂ f.n v, ‖TranslatedInnerProduct ψ ψ (matrixAt v x)‖ ≤ C) ∧ ∀ x : LocalGeneralLinear₂ f.n v, conj (TranslatedInnerProduct ψ ψ (matrixAt v x)) = TranslatedInnerProduct ψ ψ (matrixAt v x⁻¹) := by
  obtain ⟨ω, hω, hAu⟩ := s_LocalZetaFunction_St_cau E f φ {v} hφ
  have hA := hAu ψ hψ
  obtain ⟨⟨c, C, hC⟩, -, h, -⟩ := s_LocalZetaFunction_St_pi E f.n ω _ _ _ f.pos hω hA hA hA
  exact ⟨hA.1.1, c.comp continuous_matrixAt, ⟨C, fun x => hC _⟩, fun x => by rw [h, _root_.map_inv]⟩

theorem rep_of (H : St_haar E) {f : RamanujanSelberg.Form E} {φ ψ : GA f.n E → ℂ} (hφ : InCuspidalClass f φ) {M : (RamanujanSelberg.Ad E)ˣ} (hψ : ψ ∈ LevelPartOfTranslateSpan v M φ) {Ψ : Mv f.n v → ℂ} (h : IsStep Ψ)
    {β : Multiset ℂ} {e₁ : ℤ} (h1 : ∀ e > e₁, TranslatedInnerProduct (TA v (mu v) β Ψ e ψ) ψ 1 = 0) {A : ℤ → ℂ} (hA : ∀ e, A e = intAt fun x => yk β Ψ e x * TranslatedInnerProduct ψ ψ (matrixAt v x)) :
    (Function.support A).Finite ∧ ∃ (N : ℕ) (P : ℂ[X]), (∀ X : ℂ, X ≠ 0 → P.eval X = X ^ N * ∑' e, X ^ e * A e) ∧
      Rep v f.n (tc v (mu v) Ψ ψ) (C (vW f.n v : ℂ) * P) (X ^ N * eulerPolynomial₃ β) := by
  obtain ⟨c1, c2, ⟨B, hB⟩, -⟩ := matrixCoefficient_bounded_and_conj_eq_inv hφ hψ.1
  obtain ⟨e₀, h0⟩ := exists_yk_eq_zero_of_lt h
  have fin : (Function.support A).Finite := (Set.finite_Icc e₀ e₁).subset fun e he => by
    refine ⟨by_contra fun h2 => he ?_, by_contra fun h2 => he ?_⟩
    · rw [hA, h0 β e (not_le.1 h2), H.int]; simp
    · have := h1 e (not_le.1 h2)
      rw [funext (localZetaOperator_eq_kernel_integral H β h e c1), pi_smul] at this
      rw [hA, ← pi_rho H hφ hψ (isStep_normalizedZetaCoeff β h e)]
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (vW_ne_zero H) (Complex.exp_ne_zero _))
  obtain ⟨N, P, hP, -⟩ := exists_polynomial_eval_eq_laurent fin
  refine ⟨fin, N, P, hP, mul_ne_zero (pow_ne_zero _ X_ne_zero) (eulerPolynomial_ne_zero₃ β), f.n, fun s hs => ?_⟩
  obtain ⟨x0, x1⟩ := normNegPow_ne_zero_and_norm_mul_le_one (v := v) hs
  have s1 := hasSum_localZetaCoeff H f.pos h x0 x1 c2 hB
  have s2 := hasSum_normalizedZetaCoeff H f.pos β h x0 x1 c2 hB
  simp only [← hA] at s2
  have := s1.mul_left (vW f.n v * (GeneralLinearForms.SatakeSystemBackground.qs v s ^ N * pol β (GeneralLinearForms.SatakeSystemBackground.qs v s)))
  convert this using 1
  · funext e
    rw [tc, funext (integralOperator_restrictToDetValuation_eq H Ψ e ψ), pi_smul, ← pi_rho H hφ hψ (isStep_localZetaCoeff h e), ← residuePower_mul_residuePower_neg (r := f.n) s e, eval_mul, eval_pow, eval_X, eval_eulerPolynomial₃]
    unfold rho
    ring
  · rw [eval_mul, eval_C, hP _ x0, s2.tsum_eq]; ring

theorem reidx (B : ℤ → ℂ) {X q : ℂ} (hX : X ≠ 0) (hq : q ≠ 0) (κ : ℂ) (δ : ℤ) :
    ∑' e : ℤ, X ^ e * (κ * q ^ (e - δ) * B (δ - e)) = κ * X ^ δ * ∑' e : ℤ, (q * X)⁻¹ ^ e * B e := by
  rw [← tsum_mul_left, ← (Equiv.subLeft δ).tsum_eq]
  refine tsum_congr fun e => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel, sub_sub_cancel_left, _root_.zpow_neg, _root_.inv_zpow, mul_zpow, zpow_sub₀ hX]
  have := zpow_ne_zero e hX
  have := zpow_ne_zero e hq
  field_simp

theorem isStep_fourier_and_biinvariant {Ψ : Mv r v → ℂ} (h : IsStep Ψ) : IsStep (ft Ψ) ∧ IsStep (fun y => conj (ft Ψ y)) ∧
    ∀ t : Loc v, t ≠ 0 → ‖t‖ < 1 → IsCongruenceBiInvariant v t Ψ → IsCongruenceBiInvariant v t (ft Ψ) ∧ IsCongruenceBiInvariant v t fun y => conj (ft Ψ y) := by
  obtain ⟨ρ, hρ⟩ := s_LocalZetaFunction_St_chr E v
  obtain ⟨t, t0, t1, -⟩ := s_LocalZetaFunction_St_bit E v r Ψ ⟨h.1, h.2⟩
  have h1 := ((s_LocalZetaFunction_St_loc2 E v r (mu v) t ρ hρ t0 t1).1 Ψ ⟨h.1, h.2⟩).2.1
  rw [fb_eq] at h1
  refine ⟨⟨?_, ?_⟩, ⟨h1.1, h1.2⟩, fun t t0 t1 hB => ?_⟩
  · simpa [Function.comp_def] using h1.1.comp conj
  · simpa [Function.comp_def] using h1.2.comp_left (g := conj) (map_zero _)
  · have h2 := ((s_LocalZetaFunction_St_loc2 E v r (mu v) t ρ hρ t0 t1).1 Ψ ⟨h.1, h.2⟩).2.2 hB
    rw [fb_eq] at h2
    exact ⟨fun κ hκ x => ⟨(starRingEnd ℂ).injective (h2 κ hκ x).1, (starRingEnd ℂ).injective (h2 κ hκ x).2⟩, h2⟩

theorem quad (H : St_haar E) {f : RamanujanSelberg.Form E} {φ ψ : GA f.n E → ℂ} {M : (RamanujanSelberg.Ad E)ˣ} {o : ℂ → ℤ} {β : Multiset ℂ} {c : ℤ → ℂ} {K a : ℂ} {δ : ℤ} {Pg Qg : ℂ[X]}
    (hg : HasRationalZetaIntegral v f o) (hG : HasScalarZetaCoefficients v (mu v) f c) (hβ : ∀ z ≠ 0, o z ≤ β.count z) (hφ : InCuspidalClass f φ) (hL : Lev Set.univ M φ) (hS : IsSimpleVector v M φ) (hlt : ‖pv v M.val‖ < 1)
    (hK : K ≠ 0) (hE : LocalFunctionalEquationAt v (mu v) f c M φ K) (hR : Rep v f.n c Pg Qg) (hP : Pg ≠ 0)
    (hs : ∀ x ≠ 0, Pg.eval x * pol β x = a * x ^ δ * pol (β.map conj) ((RamanujanSelberg.q v : ℂ) * x)⁻¹ * Qg.eval x)
    (hψ : ψ ∈ LevelPartOfTranslateSpan v M φ) {Ψ : Mv f.n v → ℂ} (h : IsStep Ψ) (hB : IsCongruenceBiInvariant v (pv v M.val) Ψ) (e : ℤ) :
    (intAt fun x => yk β Ψ e x * TranslatedInnerProduct ψ ψ (matrixAt v x)) =
      a / K * (RamanujanSelberg.q v : ℂ) ^ (e - δ) * intAt fun x => yk (β.map conj) (ft Ψ) (δ - e) x⁻¹ * TranslatedInnerProduct ψ ψ (matrixAt v x) := by
  obtain ⟨-, h', hB'⟩ := isStep_fourier_and_biinvariant h
  have hB' := (hB' _ (M.isUnit.map (pv v)).ne_zero hlt hB).2
  have o2 := s_LocalZetaFunction_St_o2q E v (mu v) f o β c M φ K hg hG hβ hφ hL hS hlt hK hE
  obtain ⟨e₁, h1⟩ := o2 Ψ ⟨h.1, h.2⟩ hB ψ hψ
  obtain ⟨e₂, h2⟩ := o2 _ ⟨h'.1, h'.2⟩ hB' ψ hψ
  obtain ⟨f1, N, P, p1, r1⟩ := rep_of H hφ hψ h h1 fun _ => rfl
  set B : ℤ → ℂ := fun e => intAt fun x => yk (β.map conj) (ft Ψ) e x⁻¹ * TranslatedInnerProduct ψ ψ (matrixAt v x) with hBd
  obtain ⟨f2, N', P', p2, r2⟩ := rep_of H hφ hψ h' h2 (A := fun e => conj (B e)) fun e => by
    refine (starRingEnd ℂ).injective ?_
    rw [Complex.conj_conj, int_conj H, hBd]
    simp only [_root_.map_mul, conj_yk_conj, (matrixCoefficient_bounded_and_conj_eq_inv hφ hψ.1).2.2.2]
    exact (int_inv H _ fun x => TranslatedInnerProduct ψ ψ (matrixAt v x)).symm
  have hq : (RamanujanSelberg.q v : ℂ) ≠ 0 := by
    have : (2 : ℝ) ≤ RamanujanSelberg.q v := q_two v
    exact_mod_cast (by linarith : RamanujanSelberg.q v ≠ 0)
  have key := hE ψ hψ Ψ ⟨h.1, h.2⟩ hB _ _ _ _ Pg Qg r1 (by rw [fb_eq]; exact r2) hR
  have f3 : (Function.support fun e => a / K * (RamanujanSelberg.q v : ℂ) ^ (e - δ) * B (δ - e)).Finite := by
    refine (f2.preimage (f := fun e => δ - e) sub_right_injective.injOn).subset fun e he => ?_
    simpa using right_ne_zero_of_mul he
  have n0 : X * (Pg * eulerPolynomial₃ β) ≠ 0 := mul_ne_zero X_ne_zero (mul_ne_zero hP (eulerPolynomial_ne_zero₃ β))
  refine congrFun (laurent_coeff_eq_of_infinite f1 f3 (finite_setOf_isRoot n0).infinite_compl fun x hx => ?_) e
  have hx' : x * (Pg.eval x * pol β x) ≠ 0 := by simpa only [Set.mem_compl_iff, Set.mem_setOf_eq, IsRoot, eval_mul, eval_X, eval_eulerPolynomial₃] using hx
  have x0 := left_ne_zero_of_mul hx'
  refine ⟨x0, ?_⟩
  have y0 : ((RamanujanSelberg.q v : ℂ) * x)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hq x0)
  have k := key x x0
  have s := hs x x0
  have s0 := right_ne_zero_of_mul hx'
  rw [s] at s0
  rw [reidx B x0 hq]
  rw [one_div] at k
  generalize ((RamanujanSelberg.q v : ℂ) * x)⁻¹ = Y at *
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_eulerPolynomial₃, p1 x x0, p2 _ ((_root_.map_ne_zero _).2 y0), _root_.map_mul, _root_.map_pow, pol_conj, Complex.conj_conj,
    Complex.conj_ofReal, Complex.conj_tsum, map_zpow₀] at k
  have n1 : (vW f.n v : ℂ) * x ^ N * Y ^ N' * pol (β.map conj) Y * Qg.eval x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (vW_ne_zero H) (pow_ne_zero _ x0)) (pow_ne_zero _ y0)) (right_ne_zero_of_mul (left_ne_zero_of_mul s0))) (right_ne_zero_of_mul s0)
  refine mul_left_cancel₀ n1 ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc, eq_div_iff hK]
  linear_combination k + (vW f.n v * x ^ N * Y ^ N' * ∑' e : ℤ, Y ^ e * B e) * s

end GeneralLinearForms.Arcs.LocalZetaIntegralTheory
