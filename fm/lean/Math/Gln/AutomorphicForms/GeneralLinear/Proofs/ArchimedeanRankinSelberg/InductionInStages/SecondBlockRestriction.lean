import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InductionInStages.SecondBlockDerivatives
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InductionInStages.BlockEmbedding

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SecondBlockRestriction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.LeviFunctionalBound GeneralLinearForms.Proofs₂.JacquetIntegralConvergence GeneralLinearForms.Proofs₂.InductionInStagesFunctional

variable {n₁ n₂ : ℕ}

def emc (n₁ : ℕ) (x : Fin n₂ → Fin n₂ → ℝ) : Fin (n₁ + n₂) → Fin (n₁ + n₂) → ℝ := fun a b =>
  (fromBlocks (1 : Matrix (Fin n₁) (Fin n₁) ℝ) 0 0 (of x)) (finSumFinEquiv.symm a) (finSumFinEquiv.symm b)

theorem bl_one_val_eq_emc (h : GL (Fin n₂) ℝ) : (bl (1 : GL (Fin n₁) ℝ) h).val = of (emc n₁ h.val) := by
  ext a b
  simp [bl, emc]
  rfl

theorem contDiff_emc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (emc n₁ : (Fin n₂ → Fin n₂ → ℝ) → _) := by
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
  unfold emc
  rcases finSumFinEquiv.symm a with a' | a' <;> rcases finSumFinEquiv.symm b with b' | b'
  · simp only [fromBlocks_apply₁₁]; exact contDiff_const
  · simp only [fromBlocks_apply₁₂]; exact contDiff_const
  · simp only [fromBlocks_apply₂₁]; exact contDiff_const
  · simp only [fromBlocks_apply₂₂, of_apply]; exact contDiff_apply_apply ℝ ℝ a' b'

theorem det_emc_ne_zero (x : Fin n₂ → Fin n₂ → ℝ) (hx : (of x).det ≠ 0) : (of (emc n₁ x)).det ≠ 0 := by
  have hu : IsUnit (of x) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hx)
  have := bl_one_val_eq_emc (n₁ := n₁) hu.unit
  rw [IsUnit.unit_spec] at this
  have e : of (emc n₁ x) = of (emc n₁ (of x)) := rfl
  rw [e, ← this]
  exact det_ne _

theorem sm_comp_bl_one_mul (k1 : JacquetFunctionals.St_k1) {Q : GL (Fin (n₁ + n₂)) ℝ → ℂ} (hQ : Sm Q) (g : GL (Fin (n₁ + n₂)) ℝ) :
    Sm fun m : GL (Fin n₂) ℝ => Q (bl (1 : GL (Fin n₁) ℝ) m * g) := by
  intro g₁
  obtain ⟨Φ, h1, h2⟩ := ((k1 ℝ _ Q Q hQ hQ).2.1 g).1 (bl 1 g₁)
  refine ⟨fun x => Φ (emc n₁ x), h1.comp contDiff_emc.contDiffOn (fun x hx => det_emc_ne_zero x hx), fun h => ?_⟩
  simp only [MonoidHom.id_apply] at h2 ⊢
  have := h2 (bl 1 h)
  rw [blockDiag_mul₃, mul_one, bl_one_val_eq_emc] at this
  exact this

theorem torusDiag_const_one_real {n : ℕ} : dg (fun _ : Fin n => (1 : ℝˣ)) = 1 := by
  apply Units.ext; simp [dg]

theorem uni_one {n : ℕ} : Uni (1 : GL (Fin n) ℝ) := fun a b _ => by simp [Matrix.one_apply]

theorem triv (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) {n : ℕ} (x : Fin n → CharacterEntry) (s : Fin n → ℂ) : ∏ k : Fin n, ch (x k) (1 : ℝˣ) * mp ((1 : ℝˣ) : ℝ) (s k) = 1 := by
  refine Finset.prod_eq_one fun k _ => ?_
  rw [((hch ℝ).2.2.2.1 (x k)).2.1, Units.val_one, mp_one, one_mul]

theorem eqv {L₁ L₂ : List CharacterEntry} (h₁ : L₁.length = n₁) {f : GL (Fin (n₁ + n₂)) ℝ → ℂ} (hf : f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂))
    (y₁ : GL (Fin n₁) ℝ) (y₂ : GL (Fin n₂) ℝ) (t₁ : Fin n₁ → ℝˣ) (t₂ : Fin n₂ → ℝˣ) (g) (u₁ : Uni y₁) (u₂ : Uni y₂) :
    f (bl (y₁ * dg t₁) (y₂ * dg t₂) * g) = ((∏ i : Fin n₁, ch (L₁.getD i 0) (t₁ i) * mp (t₁ i).val (((n₁ : ℂ) - 1) / 2 - i.val + (n₂ : ℂ) / 2)) *
      ∏ k : Fin n₂, ch (L₂.getD k 0) (t₂ k) * mp (t₂ k).val (((n₂ : ℂ) - 1) / 2 - k.val - (n₁ : ℂ) / 2)) * f g := by
  rw [← blockDiag_mul₃, blockDiag_torusDiag_addCases, hf.2 _ _ _ (unipotent_blockDiag₂ u₁ u₂), Fin.prod_univ_add]
  congr 2
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.addCases_left, Fin.val_castAdd, List.getD_append _ _ _ _ (by rw [h₁]; exact i.isLt)]
    congr 2
    push_cast; ring
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fin.addCases_right, Fin.val_natAdd, List.getD_append_right _ _ _ _ (by rw [h₁]; omega), h₁, Nat.add_sub_cancel_left]
    congr 2
    push_cast; ring

theorem main : JacquetFunctionals.St_k1 → JacquetFunctionals.LieDerivativeRules → JacquetFunctionals.St_k2 → JacquetFunctionals.SmoothNormPolynomialGrowth → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → St_rs2 := by
  intro k1 k1b _ k3 hch n₁ n₂ L₁ L₂ h₁ h₂
  have k1d := GeneralLinearForms.Proofs₂.InducedSpaceStability₂.main k1 k1b
  refine ⟨fun f hf => ⟨fun u g => ?_, fun g => ⟨?_, fun y t m hy => ?_⟩, fun y t g hy => ?_⟩, fun N => ?_⟩
  · have := hf.2 (hi u) (fun _ => 1) g (uni_hi u)
    rw [torusDiag_const_one_real, mul_one, triv hch, one_mul] at this
    exact this
  · exact (k1 ℝ _ _ _ (sm_comp_bl_one_mul k1 hf.1 g) (smooth_modulusPow_det ((n₁ : ℂ) / 2))).2.2.2.1
  · have e1 : bl (1 : GL (Fin n₁) ℝ) (y * dg t * m) * g = bl (1 * dg fun _ => 1) (y * dg t) * (bl 1 m * g) := by
      rw [← mul_assoc, blockDiag_mul₃, torusDiag_const_one_real]; simp
    simp only []
    rw [e1, eqv h₁ hf 1 y _ t _ uni_one hy, triv hch, one_mul, mp_det y t m hy]
    have e3 : (∏ k : Fin n₂, ch (L₂.getD k 0) (t k) * mp (t k).val (((n₂ : ℂ) - 1) / 2 - k.val - (n₁ : ℂ) / 2)) * ∏ k, mp (t k).val ((n₁ : ℂ) / 2) =
        ∏ k : Fin n₂, ch (L₂.getD k 0) (t k) * mp (t k).val (((n₂ : ℂ) - 1) / 2 - k.val) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_assoc]
      congr 1
      simp only [mp, ← Complex.exp_add]
      congr 1
      ring
    rw [← e3]
    ring
  · have e1 : bl (y * dg t) (1 : GL (Fin n₂) ℝ) = bl (y * dg t) (1 * dg fun _ => 1) := by rw [torusDiag_const_one_real, mul_one]
    rw [e1, eqv h₁ hf y 1 t _ _ hy uni_one, triv hch, mul_one]
  · obtain ⟨A, r, h3⟩ := k3 ℝ (n₁ + n₂) (L₁ ++ L₂) 0 N
    have nr := GeneralLinearForms.Proofs₂.UniquenessOpenCellFormula.nr_self (n₁ + n₂) (L₁ ++ L₂)
    refine ⟨(1 + SecondBlockCoefficientSum n₁ n₂) ^ N * A, r, fun f hf B hB g C hC hg w hw x hx => ?_⟩
    have hG : (fun x => f (x * g)) ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂) := (k1d ℝ _ _ f f hf hf).2.2.2.2 g
    have hGB := (h3 _ nr f hf).2 B g C hC hg hB
    obtain ⟨G', -, e, hb⟩ := word k1b k1d (L₁ ++ L₂) w _ hG
    have e' : wordDerivative w (fun m₂ : GL (Fin n₂) ℝ => f (bl (1 : GL (Fin n₁) ℝ) m₂ * g) * mp m₂.val.det ((n₁ : ℂ) / 2)) = r0 n₁ G' := e
    rw [e']
    have b0 := hb 0 _ (seminormBound_of_order_le hGB (by omega)) [] (by simp) (bl 1 x) (uk_bl_of_uk unitary_one_real hx)
    have hm : mp x.val.det ((n₁ : ℂ) / 2) = 1 := by simp [mp, modulus_real_eq_abs, abs_det_eq_one_of_unitary hx]
    unfold r0
    rw [hm, mul_one]
    refine b0.trans ?_
    have := nonneg_of_pbk hGB
    calc (1 + SecondBlockCoefficientSum n₁ n₂) ^ w.length * (A * C ^ r * B) ≤ (1 + SecondBlockCoefficientSum n₁ n₂) ^ N * (A * C ^ r * B) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [Cq_nonneg (n₁ := n₁) (n₂ := n₂)]) hw) this
      _ = _ := by ring

end GeneralLinearForms.Proofs₂.SecondBlockRestriction
