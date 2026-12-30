import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.FunctionalEquationQuadraticForms

noncomputable section
namespace GeneralLinearForms.Arcs.LocalZetaIntegralTheory
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Matrix Filter Topology GeneralLinearForms.Main.Top
open MeasureTheory hiding integral
open GeneralLinearForms.LocalZetaFunction (eulerPolynomial₃ PrincipalCongruenceSubgroup₉ HasLevelAlong IsCongruenceBiInvariant LocalMatrixIntegral restrictToDetValuation qe ConjTransposeFourierTransform LocalMatrixFourierTransform₂ TA tc Rep LevelPartOfTranslateSpan)
open GeneralLinearForms.GodementJacquet (LocalGodementJacquetZeta TsF ex0 muM)
open RamanujanSelberg (finitePlaceEmbedding)
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties Lev pv)
open GeneralLinearForms.WhittakerRays (InCuspidalClass spn HasRationalZetaIntegral TruncatedTraceCharacter₂)
open GeneralLinearForms.SpinorDefinitions (TranslatedInnerProduct)
open GeneralLinearForms.LocalZetaFunction (Au LocalFunctionalEquationAt HasScalarZetaCoefficients IsSimpleVector)
open GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore GeneralLinearForms.Proofs₂.LocalZetaRootMultiplicities GeneralLinearForms.Proofs₂.PoleOrderIdentity Polynomial
open scoped Classical ENNReal ComplexConjugate
variable {E : Type} [Field E] [NumberField E] {r : ℕ} {v : Place E}
variable [AdeleTopologyProperties E]

theorem sym {f : RamanujanSelberg.Form E} (hf : GeneralLinearForms.SatakeSystemBackground.Eigen f) {c : ℤ → ℂ} (hG : HasScalarZetaCoefficients v (mu v) f c) {P Q : ℂ[X]} (hRg : Rep v f.n c P Q) (hP : P ≠ 0) (x : ℂ) (hx : x ≠ 0) :
    Q.rootMultiplicity x + Q.rootMultiplicity (conj (1 / (RamanujanSelberg.q v * x))) = P.rootMultiplicity x + P.rootMultiplicity (conj (1 / (RamanujanSelberg.q v * x))) := by
  obtain ⟨-, M, φ, -, hlt, ht0, hCl, hSmp, K, hC, hid⟩ := localZetaFunction_lfe_holds E v (mu v) f c 1 hf hG
  obtain ⟨ρ, hρ⟩ := s_LocalZetaFunction_St_chr E v
  obtain ⟨hIKT, hIKB, V, hV, hIo⟩ := congruence_indicator_is_test_function E v f.n (mu v) (pv v M.val) ht0 hlt
  obtain ⟨-, c₁, c₂, hc₁, hc₂, hF0, -⟩ := s_LocalZetaFunction_St_loc2 E v f.n (mu v) (pv v M.val) ρ hρ ht0 hlt
  set t := pv v M.val with htdef
  set IKf : Mv f.n v → ℂ := fun x => if ‖x - of.symm 1‖ ≤ ‖t‖ then (1 : ℂ) else 0 with hIKf
  set R₁ := ρ / ‖t‖ with hR₁
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have hLj : HasLevelAlong v (finitePlaceEmbedding v) t φ := (s_LocalZetaFunction_levelIffLocalLevel E v f.n M φ).1 hSmp.1
  obtain ⟨hcf, -, -⟩ := id hCl
  obtain ⟨Cb, hCb⟩ := hcf.bdd
  have htR : ‖t‖ * R₁ = ρ := by rw [hR₁]; field_simp
  have sa0 : ∀ e g, LocalMatrixIntegral (mu v) (finitePlaceEmbedding v) (restrictToDetValuation e IKf) φ g = (if e = 0 then (V : ℂ) else 0) * φ g := by
    intro e g; rw [hIo (RamanujanSelberg.G E f.n) (finitePlaceEmbedding v) φ hLj]; split_ifs <;> simp
  have sa1 : ∀ e g, LocalMatrixIntegral (mu v) (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R₁)) φ g = c e * φ g := by
    intro e g
    obtain ⟨R, hRR, hRge⟩ := ((hG.2 φ hCl).and (eventually_ge_atTop R₁)).exists
    have := s_LocalZetaFunction_St_stR E v f.n (mu v) (RamanujanSelberg.G E f.n) (finitePlaceEmbedding v) φ _ ρ t Cb R₁ R hρ ht0 hlt hLj hCb htR.ge (by rw [← htR]; exact mul_le_mul_of_nonneg_left hRge htn.le) e g
    rw [ballChar_eq_indicatorChar, this, ← ballChar_eq_indicatorChar]; exact hRR e g
  have sa0b : ∀ e g, LocalMatrixIntegral (mu v) (finitePlaceEmbedding v) (restrictToDetValuation e (ConjTransposeFourierTransform v (mu v) IKf)) φ g = (c₁ * c e) * φ g := by
    intro e g; rw [hF0, ioC, sa1]; ring
  set N := TranslatedInnerProduct φ φ 1 with hN
  obtain ⟨ω, hω, hAu⟩ := s_LocalZetaFunction_St_cau E f φ {v} hCl
  have hφs : φ ∈ spn {v} φ := Submodule.subset_span ⟨1, ⟨by simp, fun u _ => by simp⟩, by simp⟩
  have hA := hAu φ hφs
  obtain ⟨-, -, -, -, hnz, -⟩ := s_LocalZetaFunction_St_pi E f.n ω φ φ φ f.pos hω hA hA hA
  have hN0 : N ≠ 0 := fun h => hcf.ne (hnz h)
  have t0 : tc v (mu v) IKf φ = fun e => if e = 0 then (V : ℂ) * N else 0 := by
    rw [tcS (mu v) IKf φ _ sa0]; funext e; rw [← hN]; split_ifs <;> simp
  have t0b : tc v (mu v) (ConjTransposeFourierTransform v (mu v) IKf) φ = fun e => c e * (c₁ * N) := by
    rw [tcS (mu v) _ φ _ sa0b]; funext e; ring
  have r0 : Rep v f.n (tc v (mu v) IKf φ) (C ((V : ℂ) * N)) 1 := by rw [t0]; exact rationalRepresentation_single v f.n _
  have r0b : Rep v f.n (tc v (mu v) (ConjTransposeFourierTransform v (mu v) IKf) φ) (C (c₁ * N) * P) Q := by rw [t0b]; exact rationalRepresentation_mul_const hRg _
  have hq2 : 2 ≤ RamanujanSelberg.q v := q_two v
  have hVc : (V : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
  have hc₁c : (c₁ : ℂ) ≠ 0 := by exact_mod_cast hc₁.ne'
  refine rootMultiplicity_reflected_eq P Q hP hRg.1 (K * (V * N)) (conj (c₁ * N)) (mul_ne_zero hC (mul_ne_zero hVc hN0)) (by simpa using mul_ne_zero hc₁c hN0) (RamanujanSelberg.q v) (by linarith) x hx fun X hX => ?_
  have := hid φ ⟨hφs, hSmp.1⟩ IKf hIKT hIKB _ _ _ _ P Q r0 r0b hRg X hX
  simp only [eval_mul, eval_C, eval_one, _root_.map_mul] at this ⊢
  linear_combination this

def Eqn (β : Multiset ℂ) (κ : ℂ) (δ : ℤ) (Ψ : Mv r v → ℂ) (ψ : GA r E → ℂ) : Prop :=
  ∀ e g, rho (yk β Ψ e) ψ g = κ * (RamanujanSelberg.q v : ℂ) ^ (e - δ) * rho (fun x => yk (β.map conj) (ft Ψ) (δ - e) x⁻¹) ψ g

theorem int_lin (H : St_haar E) {y y' F : LocalGeneralLinear₂ r v → ℂ} (h : IsStep y) (h' : IsStep y') (c : ℂ) (hF : Continuous F) :
    (intAt fun x => (y x + -c * y' x) * F x) = (intAt fun x => y x * F x) - c * intAt fun x => y' x * F x := by
  simp only [H.int, add_mul]
  rw [integral_add (int_step H h hF) (int_step H (step_mul _ h') hF)]
  simp only [mul_assoc, integral_const_mul]; ring

theorem eqn_level (H : St_haar E) {f : RamanujanSelberg.Form E} (hf : InCuspidalClass f f.φ) {o : ℂ → ℤ} (hg : HasRationalZetaIntegral v f o) {β : Multiset ℂ} (h0 : 0 ∉ β)
    (hβ : ∀ z ≠ 0, β.count z = (o z).toNat) : ∃ δ : ℤ, ∀ t₀ : Loc v, t₀ ≠ 0 → ‖t₀‖ ≤ 1 → ∃ (t : Loc v) (κ : ℂ), ‖t‖ ≤ ‖t₀‖ ∧
      ∀ Ψ ψ, IsStep Ψ → IsCongruenceBiInvariant v t Ψ → InCuspidalClass f ψ → HasLevelAlong v (finitePlaceEmbedding v) t ψ → Eqn β κ δ Ψ ψ := by
  have he : GeneralLinearForms.SatakeSystemBackground.Eigen f := hf.2.1.mono fun u ⟨a, ha, _⟩ => ⟨a, ha⟩
  obtain ⟨ψ₀, c, hψ₀, hev⟩ := s_LocalZetaFunction_St_gs1 E v (mu v) f _ hf
  have hG := s_LocalZetaFunction_St_gs2 E v (mu v) f ψ₀ c hψ₀ hev
  obtain ⟨P, Q, σ, hP, hQ, ho, hS⟩ := s_LocalZetaFunction_seriesQuotientWithOrders E v (mu v) f o c _ hf hg hG
  have hRg : Rep v f.n c P Q := ⟨hQ, σ, hS⟩
  have hq2 : 2 ≤ RamanujanSelberg.q v := q_two v
  obtain ⟨a, δ, -, hs⟩ := shape_of hP hQ (q := RamanujanSelberg.q v) (by linarith) h0 (fun z hz => by rw [hβ z hz, ho z hz]) (sym he hG hRg hP)
  refine ⟨δ, fun t₀ t0 t1 => ?_⟩
  obtain ⟨M₀, -, hM₀⟩ := s_LocalZetaFunction_modulusWithGivenComponent E v t₀ t0 t1
  obtain ⟨M, φ, hle, hlt, hCl, hLev, hSmp, K, hK, hL⟩ := s_LocalZetaFunction_localFunctionalEquationOfLevel E v (mu v) f c M₀ he hG
  refine ⟨pv v M.val, a / K, hM₀ ▸ hle v, fun Ψ ψ h hB hψ hl e g => ?_⟩
  obtain ⟨h', -, hB'⟩ := isStep_fourier_and_biinvariant h
  have hB' := (hB' _ (M.isUnit.map (pv v)).ne_zero hlt hB).1
  have s1 := isStep_normalizedZetaCoeff β h e
  have s2 := step_inv (isStep_normalizedZetaCoeff (β.map conj) h' (δ - e))
  have := kill H hCl (M := M) (step_add s1 (step_mul (-(a / K * (RamanujanSelberg.q v : ℂ) ^ (e - δ))) s2)) (fun κ hκ x => by
    rw [(normalizedZetaCoeff_biinvariant β hB e hκ x).1, ← (normalizedZetaCoeff_biinvariant _ hB' _ hκ (κ * x)⁻¹).2, _root_.mul_inv_rev, inv_mul_cancel_right]) (fun ψ' hψ' => by
    rw [int_lin H s1 s2 _ (matrixCoefficient_bounded_and_conj_eq_inv hCl hψ'.1).2.1, sub_eq_zero]
    exact quad H hg hG (fun z hz => by rw [hβ z hz]; omega) hCl hLev hSmp hlt hK hL hRg hP hs hψ' h hB e) hψ ((s_LocalZetaFunction_levelIffLocalLevel E v f.n M ψ).2 hl)
  have := congrFun this g
  rw [rho, int_lin H s1 s2 _ (F := fun x => ψ (g * matrixAt v x)) (hψ.1.cont.comp' (continuous_const.mul continuous_matrixAt))] at this
  exact sub_eq_zero.1 this

theorem cl_lev {f : RamanujanSelberg.Form E} {ψ : GA f.n E → ℂ} (h : InCuspidalClass f ψ) : ∃ t : Loc v, t ≠ 0 ∧ ∀ t' : Loc v, ‖t'‖ ≤ ‖t‖ → HasLevelAlong v (finitePlaceEmbedding v) t' ψ := by
  obtain ⟨-, -, M, -, hM⟩ := h
  have : HasLevelAlong v (finitePlaceEmbedding v) (pv v M.val) ψ := (s_LocalZetaFunction_levelIffLocalLevel E v f.n M ψ).1 fun y g hy => hM y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  exact ⟨_, (M.isUnit.map (pv v)).ne_zero, fun t' ht κ hκ => this κ ⟨hκ.1, fun a b => (hκ.2 a b).trans ht⟩⟩

theorem two_lev {t t' : Loc v} (h : t ≠ 0) (h' : t' ≠ 0) : ∃ u : Loc v, u ≠ 0 ∧ ‖u‖ ≤ ‖t‖ ∧ ‖u‖ ≤ ‖t'‖ := by
  rcases le_total ‖t‖ ‖t'‖ with e | e
  · exact ⟨t, h, le_rfl, e⟩
  · exact ⟨t', h', e, le_rfl⟩

theorem eqn_all (H : St_haar E) {f : RamanujanSelberg.Form E} (hf : InCuspidalClass f f.φ) {o : ℂ → ℤ} (hg : HasRationalZetaIntegral v f o) {β : Multiset ℂ} (h0 : 0 ∉ β)
    (hβ : ∀ z ≠ 0, β.count z = (o z).toNat) : ∃ (κ : ℂ) (δ : ℤ), κ ≠ 0 ∧ ∀ (Ψ : Mv f.n v → ℂ) ψ, IsStep Ψ → InCuspidalClass f ψ → Eqn β κ δ Ψ ψ := by
  obtain ⟨δ, h⟩ := eqn_level H hf hg h0 hβ
  obtain ⟨t₁, n1, l1⟩ := cl_lev (v := v) hf
  obtain ⟨t₂, n2, s2, -⟩ := s_LocalZetaFunction_St_bit E v f.n 0 ⟨IsLocallyConstant.const _, HasCompactSupport.zero⟩
  obtain ⟨t₀, n0, a1, a2⟩ := two_lev n1 n2
  have s0 := a2.trans_lt s2
  obtain ⟨hT, hB, V, hV, hIo⟩ := congruence_indicator_is_test_function E v f.n (mu v) t₀ n0 s0
  set Ψ₀ : Mv f.n v → ℂ := fun x => if ‖x - of.symm 1‖ ≤ ‖t₀‖ then (1 : ℂ) else 0
  have hT' : IsStep Ψ₀ := ⟨hT.1, hT.2⟩
  obtain ⟨g, hg0⟩ := Function.ne_iff.1 f.cusp.ne
  have nz : rho (yk β Ψ₀ 0) f.φ g ≠ 0 := by
    have := localZetaOperator_eq_kernel_integral H β hT' 0 f.cusp.cont g
    rw [TA, Finset.sum_apply, Finset.sum_eq_single 0] at this
    · refine right_ne_zero_of_mul (this.symm.trans_ne ?_)
      rw [Pi.smul_apply, hIo _ _ _ (l1 _ a1), if_pos (by simp), coeff_zero_eq_eval_zero, eulerPolynomial_eval_zero, one_mul]
      exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (by exact_mod_cast hV.ne') hg0)
    · intro i _ hi
      rw [Pi.smul_apply, hIo _ _ _ (l1 _ a1), if_neg (by omega), smul_zero]
    · simp
  have key : ∀ t κ, ‖t‖ ≤ ‖t₀‖ → (∀ Ψ ψ, IsStep Ψ → IsCongruenceBiInvariant v t Ψ → InCuspidalClass f ψ → HasLevelAlong v (finitePlaceEmbedding v) t ψ → Eqn β κ δ Ψ ψ) → Eqn β κ δ Ψ₀ f.φ := fun t κ ht h =>
    h _ _ hT' (fun κ hκ => hB κ ⟨hκ.1, fun a b => (hκ.2 a b).trans ht⟩) hf (l1 _ (ht.trans a1))
  obtain ⟨t, κ, ht, hκ⟩ := h t₀ n0 s0.le
  have k1 := key t κ ht hκ 0 g
  rw [mul_assoc] at k1
  refine ⟨κ, δ, left_ne_zero_of_mul (k1.symm.trans_ne nz), fun Ψ ψ hΨ hψ => ?_⟩
  obtain ⟨u₁, m1, l2⟩ := cl_lev (v := v) hψ
  obtain ⟨u₂, m2, -, l3⟩ := s_LocalZetaFunction_St_bit E v f.n Ψ ⟨hΨ.1, hΨ.2⟩
  obtain ⟨u₃, m3, b1, b2⟩ := two_lev m1 m2
  obtain ⟨u, m, b3, b4⟩ := two_lev m3 n0
  obtain ⟨t', κ', ht', hκ'⟩ := h u m (b4.trans s0.le)
  have k2 := key t' κ' (ht'.trans b4) hκ' 0 g
  rw [mul_assoc] at k2
  rw [mul_right_cancel₀ (right_ne_zero_of_mul (k1.symm.trans_ne nz)) (k1.symm.trans k2)]
  exact hκ' Ψ ψ hΨ (l3 _ (ht'.trans (b3.trans b2))) hψ (l2 _ (ht'.trans (b3.trans b1)))

end GeneralLinearForms.Arcs.LocalZetaIntegralTheory
