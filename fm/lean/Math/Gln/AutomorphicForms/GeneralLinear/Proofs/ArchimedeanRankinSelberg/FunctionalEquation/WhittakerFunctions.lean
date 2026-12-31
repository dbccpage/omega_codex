import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FunctionalEquation.Products
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.Determinant

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerWeakFunctionalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.MatrixEntryBounds₂

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem zeroExtension_mul_div (A B : GL (Fin n) 𝕜 → ℂ) (x : Mx n 𝕜) (m : ℂ) : ex0 (fun y => A y * B y) x / m = ex0 A x / m * B (gm x) := by
  unfold ex0 gm
  split_ifs <;> ring

theorem continuous_matrixSize₄ : Continuous (sz : GL (Fin n) 𝕜 → ℝ) := by
  unfold sz
  refine continuous_const.add (continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ?_)
  refine (Units.continuous_val.matrix_elem a b).norm.add ?_
  have : (fun x : GL (Fin n) 𝕜 => ‖x.inv a b‖) = fun x => ‖(x⁻¹).val a b‖ := rfl
  rw [this]
  exact ((Units.continuous_val.comp continuous_inv).matrix_elem a b).norm

theorem szb (y : GL (Fin n) 𝕜) (D : ℝ) (h : HasEntriesBoundedBy D y) : sz y ≤ 1 + 2 * (n : ℝ) * n * D := by
  unfold sz
  have : ∑ a : Fin n, ∑ b : Fin n, (‖y.val a b‖ + ‖y.inv a b‖) ≤ ∑ _a : Fin n, ∑ _b : Fin n, (2 * D) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by linarith [(h a b).1, (h a b).2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  nlinarith

theorem sz1 (y : GL (Fin n) 𝕜) : 1 ≤ sz y := by
  unfold sz
  have : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, (‖y.val a b‖ + ‖y.inv a b‖) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  linarith

theorem moderateGrowth_size_pow (r : ℕ) : LG (MonoidHom.id _) fun y : GL (Fin n) 𝕜 => ((sz y : ℝ) : ℂ) ^ r := by
  refine ⟨r, fun g => ⟨?_, ?_⟩⟩
  · exact ((Complex.continuous_ofReal.comp continuous_matrixSize₄).pow r).comp (continuous_const.mul continuous_id)
  · obtain ⟨D, hD1, hD⟩ := exists_entryBound g
    refine ⟨(1 + 2 * (n : ℝ) * n * (((n : ℝ) + 1) * D)) ^ r, fun x C hC hx => ?_⟩
    simp only [MonoidHom.id_apply]
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith [sz1 (g * x)]), ← mul_pow]
    refine pow_le_pow_left₀ (by linarith [sz1 (g * x)]) ?_ r
    have := szb _ _ (entryBound_mul g x D C (by linarith) hD hx)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h2 : 0 ≤ 2 * (n : ℝ) * n * (((n : ℝ) + 1) * D) := by positivity
    nlinarith

theorem shiftList_zero (L : List CharacterEntry) (hL : L.length = n) : auxiliaryItem₄ L (0 : Fin n → ℂ) = L := by
  apply List.ext_getElem
  · simp [auxiliaryItem₄, hL]
  · intro i h1 h2
    simp [auxiliaryItem₄, List.getElem?_eq_getElem h2]

theorem main : ArchimedeanWhittaker.St_lam → ArchimedeanWhittaker.St_wf → JacquetFunctionals.ExponentListShiftRules → JacquetFunctionals.InducedSpaceStability → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.St_gi → ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion → ArchimedeanWhittakerIntegrals.St_kl → ArchimedeanRankinSelberg.St_lin → WhittakerTypeModerateGrowth → PrincipalSeriesWeakEquation → St_lint → WhittakerFunctionWeakEquation := by
  intro hlam hwf _ _ hch hgi hfm hkl _ hwlg hggf hlint 𝕜 _ _ _ μ hμ n L hL f hf c hc
  have hWT : IsWhittakerTypeWithGauges c (Wf μ c L f) := (hwf 𝕜 μ n c hμ hc L).1 f hf
  refine ⟨hwlg 𝕜 n c _ hWT, fun i k₀ hk a Ψ g => ?_⟩
  obtain ⟨c₀, -, K⟩ := hkl 𝕜 μ hμ.1
  have hkL := (K i k₀ hk L).1
  have hkR := (K i k₀ hk L).2.1
  set kL := leftListKernel μ i k₀ L
  set kR := rightListKernel μ i k₀ L
  have KDa : ∀ k : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity fun t => k (a * t) := fun k hk => ((hch 𝕜).2.2.2.2.2.2.2 k hk).2.2.1 a
  have hCt : Ctk (NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L) (lam μ c L) := by
    obtain ⟨N, C, h⟩ := (hlam 𝕜 μ n c hμ hc).cts L 0
    refine ⟨N, C, fun f' hf' B hB => ?_⟩
    have := h 0 (by simp) f' (by rw [shiftList_zero L hL]; exact hf') B hB
    rwa [shiftList_zero L hL] at this
  obtain ⟨Ψ', hΨ', -⟩ := hfm 𝕜 μ hμ n Ψ
  let AL : GL (Fin n) 𝕜 → ℂ := fun y => Ψ y.val * kL (a * dt y) * ((md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)
  let AR : GL (Fin n) 𝕜 → ℂ := fun y => MatrixFourierTransform₂ μ Ψ y.val * kR (a / dt y) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ)
  let κL : Mx n 𝕜 → ℂ := fun x => ex0 AL x / md (of x).det ^ n
  let κR : Mx n 𝕜 → ℂ := fun x => ex0 AR x / md (of x).det ^ n
  have iL' : ∀ r : ℕ, Integrable (fun x => κL x * ((sz (g * gm x) : ℝ) : ℂ) ^ r) (muM μ n n) := by
    intro r
    obtain ⟨σ, -, -, -, H⟩ := hgi 𝕜 μ hμ.1 n _ (MonoidHom.id _) _ (moderateGrowth_size_pow (𝕜 := 𝕜) (n := n) r) (((n : ℝ) - 1) / 2) Ψ g
    have := (H _ (KDa kL hkL)).1
    unfold IGc at this
    convert this using 2 with x
    have e : κL x * ((sz (g * gm x) : ℝ) : ℂ) ^ r = ex0 (fun y => AL y * ((sz (g * y) : ℝ) : ℂ) ^ r) x / md (of x).det ^ n := (zeroExtension_mul_div AL (fun y => ((sz (g * y) : ℝ) : ℂ) ^ r) x _).symm
    rw [e]
    congr 2; funext y; simp only [AL, MonoidHom.id_apply]; ring
  have iR' : ∀ r : ℕ, Integrable (fun x => κR x * ((sz (g * (gm x)⁻¹) : ℝ) : ℂ) ^ r) (muM μ n n) := by
    intro r
    obtain ⟨σ, -, -, -, H⟩ := hgi 𝕜 μ hμ.1 n _ (MonoidHom.id _) _ (moderateGrowth_size_pow (𝕜 := 𝕜) (n := n) r) (((n : ℝ) + 1) / 2) Ψ' g
    have := (H _ (KDa kR hkR)).2
    unfold IGc at this
    convert this using 2 with x
    have e : κR x * ((sz (g * (gm x)⁻¹) : ℝ) : ℂ) ^ r = ex0 (fun y => AR y * ((sz (g * y⁻¹) : ℝ) : ℂ) ^ r) x / md (of x).det ^ n := (zeroExtension_mul_div AR (fun y => ((sz (g * y⁻¹) : ℝ) : ℂ) ^ r) x _).symm
    rw [e]
    congr 2; funext y
    have hy : Ψ' y.val = MatrixFourierTransform₂ μ Ψ y.val := hΨ' _
    simp only [AR, MonoidHom.id_apply, hy, div_eq_mul_inv]; ring
  have mL : AEStronglyMeasurable κL (muM μ n n) := by simpa using (iL' 0).aestronglyMeasurable
  have mR : AEStronglyMeasurable κR (muM μ n n) := by simpa using (iR' 0).aestronglyMeasurable
  have gmm : Measurable (gm : Mx n 𝕜 → GL (Fin n) 𝕜) := GeneralLinearForms.Proofs₂.LastRowIntegrationFormula.gm_meas
  have SL := (hlint 𝕜 n L _ hCt (Mx n 𝕜) (muM μ n n) (fun x => g * gm x) κL (gmm.const_mul g) mL iL' f hf).2
  have SR := (hlint 𝕜 n L _ hCt (Mx n 𝕜) (muM μ n n) (fun x => g * (gm x)⁻¹) κR (gmm.inv.const_mul g) mR iR' f hf).2
  have hFE : (fun g₀ => ∫ x, κL x * f (g₀ * (g * gm x)) ∂muM μ n n) = fun g₀ => ∫ x, κR x * f (g₀ * (g * (gm x)⁻¹)) ∂muM μ n n := by
    funext g₀
    have T := (hggf 𝕜 μ hμ n L hL f hf).2 i k₀ hk a Ψ (g₀ * g)
    unfold GeneralLinearIntegral at T
    convert T using 2
    · funext x
      have e : κL x * f (g₀ * (g * gm x)) = ex0 (fun y => AL y * f (g₀ * (g * y))) x / md (of x).det ^ n := (zeroExtension_mul_div AL (fun y => f (g₀ * (g * y))) x _).symm
      rw [e]
      congr 2; funext y; simp only [AL, MonoidHom.id_apply, mul_assoc]; ring
    · funext x
      have e : κR x * f (g₀ * (g * (gm x)⁻¹)) = ex0 (fun y => AR y * f (g₀ * (g * y⁻¹))) x / md (of x).det ^ n := (zeroExtension_mul_div AR (fun y => f (g₀ * (g * y⁻¹))) x _).symm
      rw [e]
      congr 2; funext y; simp only [AR, MonoidHom.id_apply, mul_assoc]; ring
  rw [hFE, SR] at SL
  unfold GeneralLinearIntegral
  convert SL.symm using 2
  · funext x
    have e : κL x * (lam μ c L fun g₀ => f (g₀ * (g * gm x))) = ex0 (fun y => AL y * lam μ c L fun g₀ => f (g₀ * (g * y))) x / md (of x).det ^ n := (zeroExtension_mul_div AL (fun y => lam μ c L fun g₀ => f (g₀ * (g * y))) x _).symm
    rw [e]
    congr 2; funext y; simp only [AL, Wf, MonoidHom.id_apply]; ring
  · funext x
    have e : κR x * (lam μ c L fun g₀ => f (g₀ * (g * (gm x)⁻¹))) = ex0 (fun y => AR y * lam μ c L fun g₀ => f (g₀ * (g * y⁻¹))) x / md (of x).det ^ n := (zeroExtension_mul_div AR (fun y => lam μ c L fun g₀ => f (g₀ * (g * y⁻¹))) x _).symm
    rw [e]
    congr 2; funext y; simp only [AR, Wf, MonoidHom.id_apply]; ring

end GeneralLinearForms.Proofs₂.WhittakerWeakFunctionalEquation
