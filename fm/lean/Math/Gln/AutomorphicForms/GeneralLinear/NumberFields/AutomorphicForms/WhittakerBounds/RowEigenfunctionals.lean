import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.DerivativeWords
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.WhittakerBounds.AdelicCubeMeans
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.WhittakerBounds.SquareZeroMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (nm)
namespace RootExchange₄
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem tr_ge (w : EE k) : ∃ y : EE k, ‖y‖ ≤ 1 ∧ ‖w‖ ≤ Algebra.trace ℝ (EE k) (y * w) := by
  have e : Algebra.trace ℝ (EE k) (star w * w) = ∑ i, ‖w.1 i‖ ^ 2 + ∑ i, 2 * ‖w.2 i‖ ^ 2 := by
    rw [Algebra.trace_prod_apply, ProductAlgebraTrace.tr_pi, ProductAlgebraTrace.trace_real_pi_complex₂]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · simp [sq]
    · simp [Complex.sq_norm, normSq_apply]
  have p1 : 0 ≤ ∑ i, ‖w.1 i‖ ^ 2 := by positivity
  have p2 : 0 ≤ ∑ i, 2 * ‖w.2 i‖ ^ 2 := by positivity
  have h : ‖w‖ ^ 2 ≤ Algebra.trace ℝ (EE k) (star w * w) := by
    rw [e, ← Real.le_sqrt (norm_nonneg _) (add_nonneg p1 p2), norm_prod_le_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _), pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    refine ⟨fun i => Real.le_sqrt_of_sq_le ?_, fun i => Real.le_sqrt_of_sq_le ?_⟩
    · linarith [Finset.single_le_sum (f := fun i => ‖w.1 i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)]
    · linarith [Finset.single_le_sum (f := fun i => 2 * ‖w.2 i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i), sq_nonneg ‖w.2 i‖]
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · exact ⟨0, by simp, by simp [← h0]⟩
  · refine ⟨‖w‖⁻¹ • star w, by rw [norm_smul, norm_star, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'], ?_⟩
    rwa [smul_mul_assoc, map_smul, smul_eq_mul, le_inv_mul_iff₀ h0, ← sq]

theorem der_path (L : AdelicBoundedContinuous k n →L[ℂ] ℂ) {φ : AdelicBoundedContinuous k n} (s : IsSmoothVector₃ φ) (X : ArchimedeanMatrix₂ k n) : HasDerivAt (fun τ : ℝ => L (orb φ (1 + τ • X))) (L (der X φ)) 0 := by
  have h1 : HasDerivAt (fun τ : ℝ => orb φ (1 + τ • X)) (der X φ) 0 :=
    ((s.contDiffAt (Units.isOpen.mem_nhds isUnit_one)).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt X
  exact (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1

theorem der_eq (L L' : AdelicBoundedContinuous k n →L[ℂ] ℂ) {φ : AdelicBoundedContinuous k n} (s : IsSmoothVector₃ φ) (X) (h : ∀ y, L (RightTranslationOperator₂ (jE y) φ) = L' (RightTranslationOperator₂ (jE y) φ)) : L (der X φ) = L' (der X φ) := by
  refine (der_path L s X).unique ?_
  convert der_path L' s X using 2
  unfold orb; split_ifs <;> simp [h]

theorem der_eig (L : AdelicBoundedContinuous k n →L[ℂ] ℂ) {φ : AdelicBoundedContinuous k n} (s : IsSmoothVector₃ φ) {X : ArchimedeanMatrix₂ k n} (hX : X * X = 0) (c : ℂ)
    (h : ∀ τ : ℝ, L (RightTranslationOperator₂ (jE (el (τ • X))) φ) = exp (c * τ) * L φ) : L (der X φ) = c * L φ := by
  refine (der_path L s X).unique ?_
  have := ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul c).cexp).mul_const (L φ)
  convert this using 1
  · funext τ
    rw [← onePlus_val (by simp [hX]), DerivativeWords.orb_unit, h]; rfl
  · simp

theorem commute_archEmbedding {κ : G k n} (h : glInfiniteComponent κ = 1) (y) : κ * jE y = jE y * κ := by
  have C := adelicAnalysis_aux_three_holds k n
  exact C.ext _ _ (by simp [h]) fun v => by simp [(C.jE y).2]

variable [AdeleTopologyProperties k] {N t : (Ad k)ˣ} {φ : AdelicBoundedContinuous k (m + 1)}
theorem cs_der (H : St_lie k) (h : IsSmoothCuspidalOfLevel N t φ) (X) : IsSmoothCuspidalOfLevel N t (der X φ) := by
  have ev := fun g g' => der_eq (BoundedContinuousFunction.evalCLM ℂ g) (BoundedContinuousFunction.evalCLM ℂ g') h.2.1 X
  refine ⟨⟨fun γ g e => ev _ _ fun y => ?_, fun i a b g => ?_⟩, (H.sm _ φ h.2.1).1 X, h.2.2.1, fun κ g a b => ev _ _ fun y => ?_⟩
  · show φ (_ * _) = φ (_ * _)
    rw [mul_assoc, h.1.1 γ _ e]
  · have c : Continuous (blk : (Blk (m + 1) i → Ad k) → _) := continuous_matrix fun a b => by
      simp only [blk, of_apply]; split_ifs; exacts [continuous_apply _, continuous_const]
    obtain ⟨L, -, e⟩ := op (uni : (Blk (m + 1) i → Ad k) → G k (m + 1)) (fun _ => 1) (Units.continuous_iff.2 ⟨continuous_const.add c, continuous_const.sub c⟩)
      continuous_const (by simp)
    simp only [mul_one] at e
    rw [← e]
    refine der_eq ((BoundedContinuousFunction.evalCLM ℂ g).comp L) 0 h.2.1 X fun y => ((e _ g).trans ?_).trans (h.1.2 i a b (g * jE y))
    simp only [← mul_assoc]; rfl
  · show φ (_ * _) = φ (_ * _)
    rw [mul_assoc, commute_archEmbedding a, ← mul_assoc, h.2.2.2 κ _ a b]

theorem one_add_le {K : Type} [NormedField K] [IsUltrametricDist K] {Z : Matrix (Fin n) (Fin n) K} {β : ℝ} (h1 : 1 ≤ β) (h : ∀ a b, ‖Z a b‖ ≤ β) (a b) : ‖(1 + Z) a b‖ ≤ β := by
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (h a b))
  rw [one_apply]; split_ifs <;> simp [h1, zero_le_one.trans h1]

theorem modulus_mul_different_inv {D : (Ad k)ˣ} (hD : IsDif D) (hN : IsModulus₂ Set.univ N) : IsModulus₂ Set.univ (N * D⁻¹) := by
  have : pinf D.val * pinf (D⁻¹).val = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel]; simp
  rw [hD.1, one_mul] at this
  exact ⟨by rw [Units.val_mul, map_mul, hN.1, this, one_mul], IntegrabilityTorusMajorant.isIntegralAdele_mul hN.2.1 hD.2.1, fun v hv => absurd trivial hv⟩

def Eig (L : AdelicBoundedContinuous k (m + 1) →L[ℂ] ℂ) (q : ℕ) (t : (Ad k)ˣ) (w : Fin n → Ad k) : Prop :=
  ∀ ψ : AdelicBoundedContinuous k (m + 1), IsInvariantRationalUnipotentFromRow (m + 1) ψ → ∀ x, L (RightTranslationOperator₂ (el (rw q ((if q = m then t.val else 1) • x))) ψ) = psi (x ⬝ᵥ w) * L ψ
variable {L : AdelicBoundedContinuous k (m + 1) →L[ℂ] ℂ} {q : ℕ} {w : Fin n → Ad k}

theorem gain_fin {D : (Ad k)ˣ} (hD : IsDif D) (hN : IsModulus₂ Set.univ N) (hq : n ≤ q) (hL : Eig L q t w) (h : IsSmoothCuspidalOfLevel N t φ) (h0 : L φ ≠ 0) (a) : IsIntegralAdele₂ ((N * D⁻¹).val * w a) := by
  have B := adelic_analysis_basis_statement k
  refine fun v => (hD.2.2 v _).1 fun x hx => ?_
  have e := hL φ h.1.1 (Pi.single a (N.val * ev v x))
  have e1 : (Pi.single a (N.val * ev v x) : Fin n → Ad k) ⬝ᵥ w = D.val * ev v (pv v ((N * D⁻¹).val * w a) * x) := by
    have : ev v (pv v ((N * D⁻¹).val * w a) * x) = (N * D⁻¹).val * w a * ev v x := B.ext _ _ (by simp [(B.ev v _).1]) fun u => by
      by_cases c : u = v
      · subst c; simp [(B.ev u _).2.1]
      · simp [(B.ev v _).2.2 u c]
    rw [this, single_dotProduct, Units.val_mul]
    linear_combination (-N.val * w a * ev v x) * D.mul_inv
  rw [e1, show RightTranslationOperator₂ _ φ = φ from ?_] at e
  · exact (mul_eq_right₀ h0).1 e.symm
  ext g
  refine h.2.2.2 _ g ?_ fun u => ?_
  · rw [glInfiniteComponent, onePlus_map _ (rw_sq hq _), ← onePlus_zero]
    refine congrArg el (Matrix.ext fun b c => ?_)
    simp only [map_apply, rw_ap, Pi.smul_apply, Pi.single_apply]
    split_ifs <;> simp [(B.ev v _).1]
  · have hx' : ‖pv u (ev v x)‖ ≤ 1 := by
      by_cases c : u = v
      · subst c; rwa [(B.ev u _).2.1]
      · simp [(B.ev v _).2.2 u c]
    have b1 : ∀ b c : Fin (m + 1), ‖rw q (pv u ∘ ((if q = m then t.val else 1) • (Pi.single a (N.val * ev v x) : Fin n → Ad k))) b c‖ ≤
        ‖pv u N.val‖ * if b = Fin.last m then ‖pv u t.val‖ else 1 := fun b c => by
      rw [rw_ap]
      by_cases c1 : b.val = q ∧ c.val < n
      · have : (b = Fin.last m) = (q = m) := by rw [Fin.ext_iff, c1.1]; rfl
        simp only [dif_pos c1, this, Function.comp, Pi.smul_apply, Pi.single_apply, smul_eq_mul, map_mul, norm_mul]
        rw [mul_comm]
        refine mul_le_mul ?_ (by split_ifs <;> simp) (norm_nonneg _) (norm_nonneg _)
        split_ifs
        · rw [map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hx'
        · simp
      · rw [dif_neg c1, norm_zero]; split_ifs <;> positivity
    have b2 := fun b c => (b1 b c).trans (mul_le_one₀ (hN.2.1 u) (by split_ifs <;> positivity) (by split_ifs; exacts [h.2.2.1.2 u, le_rfl]))
    rw [gv, onePlus_map _ (rw_sq hq _), rw_map, (adelicAnalysis_aux_three_holds k _).ko, onePlus_val (rw_sq hq _), onePlus_inv (rw_sq hq _), add_sub_cancel_left, sub_eq_add_neg]
    exact ⟨fun b c => ⟨one_add_le le_rfl b2 b c, one_add_le le_rfl (by simpa only [Matrix.neg_apply, norm_neg] using b2) b c⟩, b1⟩

theorem gain_one (hn : 0 < n) (hq : n ≤ q) (hL : Eig L q t w) : ∃ X, ‖X‖ ≤ 1 ∧ ∀ ψ, IsSmoothCuspidalOfLevel N t ψ → ‖pinf ∘ w‖ * ‖L ψ‖ ≤ ‖L (der (dl (pinf t.val) * X) ψ)‖ := by
  have B := adelic_analysis_basis_statement k
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖pinf (w a)‖
  obtain ⟨y, h1, h2⟩ := tr_ge (pinf (w a))
  refine ⟨rw q (Pi.single a y), ?_, fun ψ h => ?_⟩
  · rw [linfty_opNorm_def, NNReal.coe_le_one]
    refine Finset.sup_le fun b _ => ?_
    refine (Finset.sum_le_sum (g := fun c : Fin (m + 1) => if c.val = a.val then 1 else 0) fun c _ => ?_).trans ?_
    · simp only [rw_ap, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | exact h1 | simp
    · rw [Finset.sum_boole, Nat.cast_le_one, Finset.card_le_one]
      intro c hc d hd
      exact Fin.ext ((Finset.mem_filter.1 hc).2.trans (Finset.mem_filter.1 hd).2.symm)
  · have sp : HasEntriesSupportedIn (fun a b => a = q ∧ b < n) (dl (pinf t.val) * rw q (Pi.single a y) : ArchimedeanMatrix₂ k (m + 1)) := fun b c d => by rw [dl, diagonal_mul, supported_rowMatrix q _ b c d, mul_zero]
    have sq := sp.zero sp (ab_rw hq)
    rw [der_eig L h.2.1 sq (2 * Real.pi * I * Algebra.trace ℝ (EE k) (y * pinf (w a))) fun τ => ?_, norm_mul]
    · refine mul_le_mul_of_nonneg_right (((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ha).trans (h2.trans ?_)) (norm_nonneg _)
      have := Real.two_le_pi
      simp only [norm_mul, Complex.norm_real, norm_I, Real.norm_eq_abs, Complex.norm_ofNat, abs_of_pos Real.pi_pos]
      exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith))
    · have e := hL ψ h.1.1 (Pi.single a (infiniteInclusion (τ • y)))
      rw [single_dotProduct, (adelic_analysis_additive_character k).2.2.2.2 _ (fun v => by simp [(B.infiniteEmbeddingComponents _).2]), map_mul, (B.infiniteEmbeddingComponents _).1, ee, smul_mul_assoc, LinearMap.map_smul] at e
      convert e using 3
      · rw [jE, emb_el_eq_el_map _ (by simp only [smul_mul_assoc, mul_smul_comm, sq, smul_zero])]
        refine congrArg (fun Z => RightTranslationOperator₂ (el Z)) (Matrix.ext fun b c => ?_)
        simp only [map_apply, Matrix.smul_apply, dl, diagonal_mul, rw_ap, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Fin.ext_iff, Fin.val_last]
        refine B.ext _ _ ?_ fun v => ?_ <;> split_ifs <;> first | omega | simp [(B.infiniteEmbeddingComponents _).1, (B.infiniteEmbeddingComponents _).2]
      · simp only [smul_eq_mul]; push_cast; ring

theorem gain (H : St_lie k) {D : (Ad k)ˣ} (hD : IsDif D) (hN : IsModulus₂ Set.univ N) (hn : 0 < n) (hq : n ≤ q) (hL : Eig L q t w) (h : IsSmoothCuspidalOfLevel N t φ) {r i A}
    (hA : IsSobolevNormLe (r + i * n) (pinf t.val) A φ) : ∃ ψ, IsSmoothCuspidalOfLevel N t ψ ∧ IsSobolevNormLe r (pinf t.val) A ψ ∧ ‖L φ‖ ≤ 2 ^ (i * n) * (∏ a, gz i (N * D⁻¹) (w a)) * ‖L ψ‖ := by
  by_cases h0 : L φ = 0
  · exact ⟨φ, h, DerivativeWords.wordNormBound_mono hA (by omega) le_rfl, by simp [h0]⟩
  obtain ⟨X, hX, e⟩ := gain_one (N := N) hn hq hL
  have key : ∀ j φ, IsSmoothCuspidalOfLevel N t φ → IsSobolevNormLe (r + j) (pinf t.val) A φ → ∃ ψ, IsSmoothCuspidalOfLevel N t ψ ∧ IsSobolevNormLe r (pinf t.val) A ψ ∧ (1 + ‖pinf ∘ w‖) ^ j * ‖L φ‖ ≤ 2 ^ j * ‖L ψ‖ := fun j => by
    induction j with
    | zero => exact fun φ a b => ⟨φ, a, b, by simp⟩
    | succ j ih =>
      intro φ a b
      obtain ⟨φ', a', b', c'⟩ : ∃ φ', IsSmoothCuspidalOfLevel N t φ' ∧ IsSobolevNormLe (r + j) (pinf t.val) A φ' ∧ (1 + ‖pinf ∘ w‖) * ‖L φ‖ ≤ 2 * ‖L φ'‖ := by
        rcases le_total ‖pinf ∘ w‖ 1 with c | c
        · exact ⟨φ, a, DerivativeWords.wordNormBound_mono b (by omega) le_rfl, by gcongr; linarith⟩
        · exact ⟨_, cs_der H a _, DerivativeWords.wordNormBound_deriv_of_norm_le_one b hX, by nlinarith [e φ a, norm_nonneg (L φ)]⟩
      obtain ⟨ψ, p1, p2, p3⟩ := ih φ' a' b'
      refine ⟨ψ, p1, p2, ?_⟩
      rw [pow_succ, pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left c' (by positivity)).trans (by linarith)
  obtain ⟨ψ, p1, p2, p3⟩ := key _ φ h hA
  refine ⟨ψ, p1, p2, ?_⟩
  rw [← le_inv_mul_iff₀ (by positivity)] at p3
  refine p3.trans ?_
  rw [mul_comm (2 ^ _) (Finset.prod _ _), mul_assoc]
  exact mul_le_mul_of_nonneg_right (ContinuationEqualRank.inv_pow_le_prod_gauge i _ w (gain_fin hD hN hq hL h h0)) (by positivity)

end RootExchange₄
end GeneralLinearForms.Growth
