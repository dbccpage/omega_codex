import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.PointwiseBound
import Gln.AutomorphicForms.GeneralLinear.HarishChandraFunction.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_endF
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.FiniteTemperedness_rec GeneralLinearForms.Proofs₂.FiniteTemperedness_ptF

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m n : ℕ}

theorem card_blk {i : ℕ} (h : i ≤ n) : Fintype.card (Blk n i) = i * (n - i) := by
  have e : Blk n i ≃ Fin i × Fin (n - i) :=
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2 - i, by have := p.1.2.2; have := p.2.2; omega⟩)
      invFun := fun p => ⟨(⟨p.1, by have := p.1.2; omega⟩, ⟨p.2 + i, by have := p.2.2; omega⟩), p.1.2, by simp⟩
      left_inv := fun p => by have := p.2.2; ext <;> simp; omega
      right_inv := fun p => by ext <;> simp }
  rw [Fintype.card_congr e]; simp

theorem conj_unipotent_mem_maximalCompact (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {i : ℕ} {z : (v.adicCompletion k)ˣ} (hz : ‖z.val‖ ≤ 1) {b : Blk n i → v.adicCompletion k} (hb : ∀ p, ‖b p‖ ≤ 1) :
    blockScalarDiagonal i z * uni b * (blockScalarDiagonal i z)⁻¹ ∈ KO v n := by
  have e : blockScalarDiagonal i z * uni b = uni (fun p => z.val * b p) * blockScalarDiagonal i z := by
    refine Units.ext (Matrix.ext fun a c => ?_)
    show (Matrix.diagonal _ * (uni b).val : Matrix (Fin n) (Fin n) _) a c = ((uni fun p => z.val * b p).val * Matrix.diagonal _ : Matrix (Fin n) (Fin n) _) a c
    rw [diagonal_mul, mul_diagonal, uni_val, uni_val]
    by_cases h : a.val < i ∧ i ≤ c.val
    · have : a ≠ c := fun e => by subst e; omega
      simp [h, this, not_lt.2 h.2]
    · by_cases h' : a = c
      · subst h'; simp [h]
      · simp [h, h']
  rw [e, mul_inv_cancel_right]
  have hx : ∀ a c, ‖blk (fun p => z.val * b p) a c‖ ≤ 1 := fun a c => by
    simp only [blk, of_apply]; split_ifs
    · rw [norm_mul]; exact mul_le_one₀ hz (norm_nonneg _) (hb _)
    · simp
  have o1 : ∀ a b, ‖(1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b‖ ≤ 1 := fun a b => by rw [one_apply]; split_ifs <;> simp
  refine (C.ko v _).2 fun a c => ⟨norm_add_le_of_le_adicCompletion B _ _ (o1 a c) (hx a c), ?_⟩
  show ‖(1 - blk (fun p => z.val * b p)) a c‖ ≤ 1
  rw [Matrix.sub_apply, sub_eq_add_neg]; exact norm_add_le_of_le_adicCompletion B _ _ (o1 a c) (by rw [norm_neg]; exact hx a c)

variable [AdeleTopologyProperties k]
def TranslatePairing (v : Pl k) (ψ φ : G k n → ℂ) (x y : GL (Fin n) (v.adicCompletion k)) : ℂ := ∫ g, ψ (g * finitePlaceEmbedding v x) * conj (φ (g * finitePlaceEmbedding v y)) ∂mu0 k n

theorem integrable_cuspForm_translate_mul_conj (slz : SliceMeasureIntegration) (hn : 0 < n) {ψ φ : G k n → ℂ} (hψ : IsCuspForm ψ) (hφ : IsCuspForm φ) (x y : G k n) : Integrable (fun g => ψ (g * x) * conj (φ (g * y))) (mu0 k n) := by
  have := (slz k n hn).1
  obtain ⟨B, hB⟩ := hψ.bdd
  obtain ⟨B', hB'⟩ := hφ.bdd
  refine (integrable_const (B * B')).mono' ((hψ.cont.comp (continuous_id.mul continuous_const)).mul
    (continuous_conj.comp (hφ.cont.comp (continuous_id.mul continuous_const)))).aestronglyMeasurable (ae_of_all _ fun g => ?_)
  rw [norm_mul, norm_conj]
  exact mul_le_mul (hB _) (hB' _) (norm_nonneg _) ((norm_nonneg _).trans (hB 1))

omit [AdeleTopologyProperties k] in
theorem tw_pair (u : ℝ) (ψ φ : G k n → ℂ) (g : G k n) : ClassicalMaassForms.tw u ψ g * conj (ClassicalMaassForms.tw u φ g) = ψ g * conj (φ g) := by
  unfold ClassicalMaassForms.tw
  have : exp (u * lnd g * I) * conj (exp (u * lnd g * I)) = 1 := by rw [← exp_conj, ← Complex.exp_add]; simp
  rw [map_mul]; linear_combination ψ g * conj (φ g) * this

theorem translatePairing_left_invariant (slz : SliceMeasureIntegration) (sa2 : KernelsHeckeCharacters.St_sa2) (hln : AdelicAnalysis.AllIdeleLogNormProperties) (hn : 0 < n) {ψ φ : G k n → ℂ} (hψ : IsCuspForm ψ) (hφ : IsCuspForm φ) {u : ℝ} (zψ : IsPositiveScalarInvariant (ClassicalMaassForms.tw u ψ)) (zφ : IsPositiveScalarInvariant (ClassicalMaassForms.tw u φ))
    (x y z) : TranslatePairing v ψ φ (z * x) (z * y) = TranslatePairing v ψ φ x y := by
  have tz : ∀ (F : G k n → ℂ), IsPositiveScalarInvariant (ClassicalMaassForms.tw u F) → ∀ a, IsPositiveScalarInvariant (ClassicalMaassForms.tw u fun g => F (g * a)) := fun F h a r g => by
    have := h r (g * a)
    unfold ClassicalMaassForms.tw lnd at this ⊢
    simp only [map_mul, (hln k).mul, ← mul_assoc] at this ⊢
    apply mul_right_cancel₀ (Complex.exp_ne_zero (u * ln (GeneralLinearGroup.det a) * I))
    rw [mul_assoc, mul_assoc (F _), ← Complex.exp_add, ← Complex.exp_add]
    convert this using 3 <;> (push_cast; ring)
  have := (sa2 k n (fun g => ψ (g * finitePlaceEmbedding v x) * conj (φ (g * finitePlaceEmbedding v y))) 1 hn ((hψ.cont.comp (continuous_id.mul continuous_const)).mul
    (continuous_conj.comp (hφ.cont.comp (continuous_id.mul continuous_const)))) (fun γ g _ => by
      show ψ (_ * g * _) * conj (φ (_ * g * _)) = _
      rw [mul_assoc, mul_assoc]; exact congrArg₂ (fun a b => a * conj b) (hψ.inv γ _) (hφ.inv γ _)) (fun r g => by
      beta_reduce
      rw [← tw_pair u (fun g => ψ (g * finitePlaceEmbedding v x)) (fun g => φ (g * finitePlaceEmbedding v y)), tz ψ zψ, tz φ zφ, tw_pair]) (integrable_cuspForm_translate_mul_conj slz hn hψ hφ _ _) (fun _ _ _ => rfl) (fun _ _ => rfl)).1 (finitePlaceEmbedding v z)
  simpa only [TranslatePairing, map_mul (finitePlaceEmbedding v), BoundedContinuousFunction.coe_one, Pi.one_apply, mul_one, mul_assoc] using this

theorem sum_pairing_eq_zero_of_act_eq_zero (C : AdelicGLComponentProperties k n) (slz : SliceMeasureIntegration) (hn : 0 < n) {ψ φ : G k n → ℂ} (hψ : IsCuspForm ψ) (hφ : IsCuspForm φ) (κ y) (μ : GL (Fin n) (v.adicCompletion k) →₀ ℂ)
    (h : aJ v μ (LocalRightTranslation₂ v n κ ψ) = 0) : μ.sum (fun x a => a * TranslatePairing v ψ φ (x * κ) y) = 0 := by
  have inj : Function.Injective (finitePlaceEmbedding v : GL (Fin n) _ → G k n) := fun a b h => by rw [← (C.jF v a).2.1, h, (C.jF v b).2.1]
  unfold TranslatePairing Finsupp.sum
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun x _ => (integrable_cuspForm_translate_mul_conj slz hn hψ hφ _ _).const_mul _]
  refine (integral_congr_ae (ae_of_all _ fun g => ?_)).trans (integral_zero _ _)
  have := congrFun h g
  unfold aJ act at this
  rw [Finsupp.sum_mapDomain_index_inj inj] at this
  simp only [Finsupp.sum, localRightTranslation_apply, mul_assoc, ← map_mul] at this
  simp only [← mul_assoc, ← Finset.sum_mul] at this ⊢
  rw [this]; simp

omit [AdeleTopologyProperties k] in
theorem orbit (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (hF : AdicCompletionProperMeasure) {t : v.adicCompletion k} (t0 : t ≠ 0) (P : GL (Fin n) (v.adicCompletion k) → ℝ → Prop)
    (h1 : ∀ x c c', c ≤ c' → P x c → P x c') (h2 : ∀ x c, ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, P x c → P (x * κ) c) (h3 : ∀ x, ∃ c, P x c) : ∃ c, ∀ x ∈ KO v n, P x c := by
  have := (hF k v).1
  choose D hD using h3
  obtain ⟨s, hs⟩ := (ZonalSphericalFunction.isCompact_integralGL₈ C v).elim_finite_subcover (fun g => {x | g⁻¹ * x ∈ KlS B C v t}) (fun g => (isOpen_congruenceSubgroup₄ B C v t0).preimage (continuous_const.mul continuous_id))
    fun x _ => Set.mem_iUnion.2 ⟨x, by simp⟩
  refine ⟨∑ g ∈ s, |D g|, fun x hx => ?_⟩
  obtain ⟨g, hg, hx⟩ := Set.mem_iUnion₂.1 (hs hx)
  have := h2 g _ _ hx (hD g)
  rw [mul_inv_cancel_left] at this
  exact h1 _ _ _ ((le_abs_self _).trans (Finset.single_le_sum (f := fun g => |D g|) (fun _ _ => abs_nonneg _) hg)) this

theorem iter (hb : St_bas) (C : AdelicGLComponentProperties k n) (hm : St_mat) (slz : SliceMeasureIntegration) (hr : IwahoriForms.St_res) (hn : 0 < n) {ψ φ : G k n → ℂ} (hψ : IsCuspForm ψ) (hφ : IsCuspForm φ)
    (inv : ∀ x y z, TranslatePairing v ψ φ (z * x) (z * y) = TranslatePairing v ψ φ x y) {i : ℕ} (hi : i ≤ n) {c : ℂ} (hU : IsUOperatorEigenfunction v i φ c) :
    ∃ ϖ, Unif v ϖ ∧ ∀ j : ℕ, ∃ κ ∈ KO v n, ‖c‖ ^ j * ‖TranslatePairing v ψ φ 1 1‖ ≤ (q v ^ (i * (n - i))) ^ j * ‖TranslatePairing v ψ φ κ (blockScalarDiagonal i (ϖ ^ j))‖ := by
  obtain ⟨-, -, ϖ, hϖ, h⟩ := hU
  obtain ⟨r0, r1, -⟩ := hr k v
  let _ := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
  have hq := TorusLaurentExpansion.q_gt v
  have w1 : ‖ϖ.val‖ ≤ 1 := by rw [TorusLaurentExpansion.nrm_unif hb v hϖ]; exact inv_le_one_of_one_le₀ hq.le
  have cd : (Fintype.card (Blk n i → 𝓞 k ⧸ v.asIdeal) : ℝ) = q v ^ (i * (n - i)) := by
    rw [Fintype.card_fun, card_blk hi, q, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]; simp
  refine ⟨ϖ, hϖ, fun j => ?_⟩
  induction j with
  | zero => exact ⟨1, one_mem _, by rw [← partialScalar_pow₂ hm]; simp⟩
  | succ j ih =>
    obtain ⟨κ, hκ, ih⟩ := ih
    have e : conj c * TranslatePairing v ψ φ κ (blockScalarDiagonal i (ϖ ^ j)) = ∑ b : Blk n i → 𝓞 k ⧸ v.asIdeal, TranslatePairing v ψ φ κ (blockScalarDiagonal i (ϖ ^ j) * (uni (fun p => algebraMap (𝓞 k) _ (b p).out) * blockScalarDiagonal i ϖ)) := by
      unfold TranslatePairing
      rw [← integral_const_mul, ← integral_finsetSum _ fun x _ => integrable_cuspForm_translate_mul_conj slz hn hψ hφ _ _]
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      have := h (g * finitePlaceEmbedding v (blockScalarDiagonal i (ϖ ^ j)))
      rw [finsum_eq_sum_of_fintype] at this
      simp only [← Finset.mul_sum, ← map_sum, map_mul (finitePlaceEmbedding v) (blockScalarDiagonal i (ϖ ^ j)), ← mul_assoc g, this]
      rw [map_mul]; ring
    obtain ⟨b, -, hb'⟩ := Finset.exists_max_image Finset.univ (fun b : Blk n i → 𝓞 k ⧸ v.asIdeal =>
      ‖TranslatePairing v ψ φ κ (blockScalarDiagonal i (ϖ ^ j) * (uni (fun p => algebraMap (𝓞 k) _ (b p).out) * blockScalarDiagonal i ϖ))‖) ⟨0, Finset.mem_univ _⟩
    have e2 := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ hb')
    rw [← e, norm_mul, norm_conj, Finset.card_univ, nsmul_eq_mul, cd] at e2
    have k1 := conj_unipotent_mem_maximalCompact (hb k) C (i := i) (z := ϖ ^ j) (by rw [Units.val_pow_eq_pow_val, norm_pow]; exact pow_le_one₀ (norm_nonneg _) w1) fun p => r1 (b p).out
    refine ⟨_, mul_mem (inv_mem k1) hκ, ?_⟩
    rw [← inv (_⁻¹ * κ) _ (blockScalarDiagonal i (ϖ ^ j) * uni (fun p => algebraMap (𝓞 k) _ (b p).out) * (blockScalarDiagonal i (ϖ ^ j))⁻¹), mul_inv_cancel_left, pow_succ ϖ, TorusLaurentExpansion.partialScalar_mul₅ hm, mul_assoc (_ * _), inv_mul_cancel_left, mul_assoc (blockScalarDiagonal _ _)]
    calc _ = ‖c‖ * (‖c‖ ^ j * ‖TranslatePairing v ψ φ 1 1‖) := by ring
      _ ≤ ‖c‖ * (_ * _) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = (q v ^ (i * (n - i))) ^ j * (‖c‖ * _) := by ring
      _ ≤ (q v ^ (i * (n - i))) ^ j * (_ * _) := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = _ := by ring

end GeneralLinearForms.Proofs₂.FiniteTemperedness_endF
