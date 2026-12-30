import Gln.Functoriality.TensorProducts.PairFamilies.Convergence
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.ApproximateIdentity
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.P
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections SymplecticTransfer
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem localHeight_inv₂ (y : G 𝕜 n) : ArchimedeanWhittakerTheory.Jac.hL y⁻¹ = ArchimedeanWhittakerTheory.Jac.hL y := by
  simp only [ArchimedeanWhittakerTheory.Jac.hL, inv_inv]; ring
theorem localHeight_mul_le₂ (x y : G 𝕜 n) : ArchimedeanWhittakerTheory.Jac.hL (x * y) ≤ ArchimedeanWhittakerTheory.Jac.hL x * ArchimedeanWhittakerTheory.Jac.hL y := by
  unfold ArchimedeanWhittakerTheory.Jac.hL
  have a : ‖(x * y).val‖ ≤ ‖x.val‖ * ‖y.val‖ := by rw [Units.val_mul]; exact norm_mul_le _ _
  have b : ‖((x * y)⁻¹).val‖ ≤ ‖(y⁻¹).val‖ * ‖(x⁻¹).val‖ := by rw [_root_.mul_inv_rev, Units.val_mul]; exact norm_mul_le _ _
  nlinarith [norm_nonneg x.val, norm_nonneg y.val, norm_nonneg (x⁻¹).val, norm_nonneg (y⁻¹).val]
theorem sphericalSection_le_height_pow : ∃ Cd : ℝ, 1 ≤ Cd ∧ ∀ (ν : Fin n → ℝ) (N : ℕ), (∀ a, |(dk 𝕜 : ℝ) * (ν a + (rhoB n a).re)| ≤ N) →
    ∀ x : G 𝕜 n, ph ν x ≤ (Cd * ArchimedeanWhittakerTheory.Jac.hL x) ^ (n * N) := by
  obtain ⟨Cd, C1, hC⟩ := ArchimedeanWhittakerTheory.HolomorphicParameterIntegrals.dI_and_inv_dI_le_linear (𝕜 := 𝕜) (n := n)
  refine ⟨Cd, C1, fun ν N hN x => ?_⟩
  have T1 : 1 ≤ Cd * ArchimedeanWhittakerTheory.Jac.hL x := one_le_mul_of_one_le_of_one_le C1 (ArchimedeanWhittakerTheory.Jac.one_le_hL₂ x)
  unfold ph
  calc ∏ a, dI x a ^ ((dk 𝕜 : ℝ) * (ν a + (rhoB n a).re)) ≤ ∏ _a : Fin n, (Cd * ArchimedeanWhittakerTheory.Jac.hL x) ^ N :=
        Finset.prod_le_prod₀ (fun a _ => Real.rpow_nonneg (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos x a).le _) fun a _ =>
          ArchimedeanWhittakerTheory.HolomorphicParameterIntegrals.rpow_le_pow_of_abs_le (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos x a) (hC x a).1 (hC x a).2 T1 (hN a)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
variable {C : CF 𝕜}
theorem fbd {p : Fin n → PP C} {d : Fin n → ℝ} {f : ℂ → Fn 𝕜 n} (hsec : ∀ τ, IsLowerBorelSection (inducingCharacterOnLine C p d τ) (f τ))
    (hfc : Continuous (Function.uncurry f)) (R : ℝ) : ∃ (K₀ : ℝ) (N : ℕ), 0 ≤ K₀ ∧ ∀ τ : ℂ, ‖τ‖ ≤ R → ∀ y : G 𝕜 n,
    ‖f τ y‖ ≤ K₀ * ArchimedeanWhittakerTheory.Jac.hL y ^ N := by
  obtain ⟨K₁, hK₁⟩ := ((isCompact_closedBall (0 : ℂ) R).prod (Loc.isCompact_unitaryMaximalCompact (𝕜 := 𝕜) (ι := Fin n))).exists_bound_of_continuousOn
    hfc.continuousOn
  obtain ⟨Cd, C1, hph⟩ := sphericalSection_le_height_pow (𝕜 := 𝕜) (n := n)
  set N₀ : ℕ := ⌈(dk 𝕜 : ℝ) * (∑ a, ‖(p a).2‖ + |R| * ∑ a, |d a| + ∑ a, ‖rhoB n a‖)⌉₊ with hN₀
  set K₁' := max K₁ 0
  set cJ := ArchimedeanWhittakerTheory.Jac.hL (Jn n 𝕜)
  have cJ1 := ArchimedeanWhittakerTheory.Jac.one_le_hL₂ (Jn n 𝕜)
  refine ⟨K₁' * (Cd * cJ) ^ (n * N₀), n * N₀, by positivity, fun τ hτ y => ?_⟩
  set μ : Fin n → ℝ := fun a => ((p a.rev).2 + τ * (d a.rev : ℝ)).re with hμ
  have low := G4.low_norm_of_lsec (hsec τ) (μ := μ) fun a x hx => norm_lineCharacter p d τ a hx
  have hK : ∀ k ∈ MaximalCompactGL 𝕜 n, ENNReal.ofReal ‖f τ k‖ ≤ ENNReal.ofReal K₁' := fun k hk =>
    ENNReal.ofReal_le_ofReal ((hK₁ (τ, k) ⟨by simpa using hτ, hk⟩).trans (le_max_left _ _))
  have b1 := G4.low_bd low hK y
  rw [← ENNReal.ofReal_mul (le_max_right _ _), ENNReal.ofReal_le_ofReal_iff (by
    have := LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos (𝕜 := 𝕜) (n := n); unfold ph; exact mul_nonneg (le_max_right _ _)
      (Finset.prod_nonneg fun a _ => Real.rpow_nonneg (this _ a).le _))] at b1
  have hN : ∀ a, |(dk 𝕜 : ℝ) * ((μ ∘ Fin.rev) a + (rhoB n a).re)| ≤ N₀ := fun a => by
    refine le_trans ?_ (Nat.le_ceil _)
    have d0 : (0 : ℝ) ≤ dk 𝕜 := Nat.cast_nonneg _
    rw [abs_mul, abs_of_nonneg d0]
    refine mul_le_mul_of_nonneg_left ?_ d0
    have e1 : (μ ∘ Fin.rev) a = (p a).2.re + τ.re * d a := by simp [hμ, Fin.rev_rev]
    rw [e1]
    have s1 : ‖(p a).2‖ ≤ ∑ a, ‖(p a).2‖ := Finset.single_le_sum (f := fun a => ‖(p a).2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    have s2 : |d a| ≤ ∑ a, |d a| := Finset.single_le_sum (f := fun a => |d a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have s3 : ‖rhoB n a‖ ≤ ∑ a, ‖rhoB n a‖ := Finset.single_le_sum (f := fun a => ‖rhoB n a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    have r1 : |τ.re| ≤ |R| := (Complex.abs_re_le_norm τ).trans (hτ.trans (le_abs_self R))
    have q1 := Complex.abs_re_le_norm (p a).2
    have q2 := Complex.abs_re_le_norm (rhoB n a)
    calc |(p a).2.re + τ.re * d a + (rhoB n a).re| ≤ |(p a).2.re| + |τ.re| * |d a| + |(rhoB n a).re| := by
          rw [← abs_mul]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add (q1.trans s1) (mul_le_mul r1 s2 (abs_nonneg _) (abs_nonneg _))) (q2.trans s3)
  have b2 := hph _ N₀ hN (Jn n 𝕜 * y)
  have b3 : ArchimedeanWhittakerTheory.Jac.hL (Jn n 𝕜 * y) ≤ cJ * ArchimedeanWhittakerTheory.Jac.hL y := localHeight_mul_le₂ _ _
  have hy1 := ArchimedeanWhittakerTheory.Jac.one_le_hL₂ y
  calc ‖f τ y‖ ≤ K₁' * ph (μ ∘ Fin.rev) (Jn n 𝕜 * y) := b1
    _ ≤ K₁' * (Cd * ArchimedeanWhittakerTheory.Jac.hL (Jn n 𝕜 * y)) ^ (n * N₀) := mul_le_mul_of_nonneg_left b2 (le_max_right _ _)
    _ ≤ K₁' * (Cd * (cJ * ArchimedeanWhittakerTheory.Jac.hL y)) ^ (n * N₀) := by
        have hJy := ArchimedeanWhittakerTheory.Jac.one_le_hL₂ (Jn n 𝕜 * y)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by nlinarith) (mul_le_mul_of_nonneg_left b3 (by linarith)) _)
          (le_max_right _ _)
    _ = _ := by rw [← mul_assoc, mul_pow]; ring
theorem fr_eps {Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ} (hΦ : HasFullRankSupport Φ) {S : Set (G 𝕜 (n + 1))} (hS : IsCompact S) :
    ∃ ε > (0 : ℝ), ∀ g ∈ S, ∀ h : G 𝕜 n, Φ (hy h 0 g) ≠ 0 → ε ≤ ‖dt h‖ := by
  obtain ⟨ε, ε0, hε⟩ := hΦ
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (f := fun g => ‖(GodementApproximateIdentity.LeftSquareBlock (GodementApproximateIdentity.topRows g)).det‖)
    ((GodementApproximateIdentity.continuous_LK.comp GodementApproximateIdentity.continuous_topRows).matrix_det.norm.continuousOn)
  refine ⟨ε / (|M| + 1), by positivity, fun g hg h hne => ?_⟩
  have e1 := hε _ hne
  have e2 : (of fun a c : Fin n => hy h 0 g a c.castSucc) = h.val * GodementApproximateIdentity.LeftSquareBlock (GodementApproximateIdentity.topRows g) := by
    rw [← GodementApproximateIdentity.squareBlock_mul, ← GodementApproximateIdentity.hy_eq]; rfl
  rw [e2, det_mul, norm_mul] at e1
  have := hM g hg
  rw [norm_norm] at this
  rw [div_le_iff₀ (by positivity)]
  calc ε ≤ ‖h.val.det‖ * ‖(GodementApproximateIdentity.LeftSquareBlock (GodementApproximateIdentity.topRows g)).det‖ := e1
    _ ≤ ‖dt h‖ * (|M| + 1) := mul_le_mul_of_nonneg_left (this.trans ((le_abs_self M).trans (by linarith))) (norm_nonneg _)
end FontaineMazurTheory.Z.P
