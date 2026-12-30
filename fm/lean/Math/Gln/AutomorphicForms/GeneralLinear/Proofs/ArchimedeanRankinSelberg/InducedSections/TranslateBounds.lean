import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InducedSections.DerivativeEmbedding

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedSectionFunctionalIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem nonneg_of_seminormBound {N : ℕ} {f : GL (Fin n) 𝕜 → ℂ} {B : ℝ} (h : PBk N f B) : 0 ≤ B := (norm_nonneg _).trans (h [] (Nat.zero_le _) 1 uk1)

def Tr (k1d : InducedSpaceStability) (L : List CharacterEntry) (f : GL (Fin n) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries L) (h : GL (Fin n) 𝕜) : InducedSectionSubmodule k1d 𝕜 n L :=
  ⟨fun x => f (x * h), (k1d 𝕜 n L f f hf hf).2.2.2.2 h⟩

theorem tr_bd (k1d : InducedSpaceStability) (k3 : SmoothNormPolynomialGrowth) (L : List CharacterEntry) (f : GL (Fin n) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries L) (N : ℕ) :
    ∃ (K : ℝ) (r : ℕ), ∀ h, PBk N (Tr k1d L f hf h).1 (sz h ^ r * K) := by
  obtain ⟨A, r, H⟩ := k3 𝕜 n L 0 N
  obtain ⟨B, hB⟩ := (H L (nr L) f hf).1
  refine ⟨A * B, r, fun h => ?_⟩
  have := (H L (nr L) f hf).2 B h (sz h) (one_sz h) (entryBound_size h) hB
  rwa [show A * sz h ^ r * B = sz h ^ r * (A * B) by ring] at this

theorem J_cont (k1d : InducedSpaceStability) (k3 : SmoothNormPolynomialGrowth) (k4 : SmoothNormTranslationLipschitz) (auxiliary_property_holds : LieDerivativeUnderIntegral) (L : List CharacterEntry) (f : GL (Fin n) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries L) (N : ℕ) :
    Continuous fun h => io k1d k3 auxiliary_property_holds L N (Tr k1d L f hf h) := by
  refine continuous_iff_continuousAt.2 fun h0 => ?_
  obtain ⟨A, δ, hδ, H⟩ := k4 𝕜 n L 0 N
  obtain ⟨B, hB⟩ := exB k3 L (N + 1) _ (Tr k1d L f hf h0).2
  set ε : GL (Fin n) 𝕜 → ℝ := fun h => ∑ a, ∑ b, ‖((h * h0⁻¹).val - 1) a b‖ with hε
  have hεc : Continuous ε := continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (((Units.continuous_val.comp (continuous_id.mul continuous_const)).sub continuous_const).matrix_elem a b).norm
  have hε0 : Tendsto ε (𝓝 h0) (𝓝 0) := by
    have := hεc.tendsto h0
    rwa [show ε h0 = 0 by simp [hε]] at this
  have hle : ∀ h a b, ‖((h * h0⁻¹).val - 1) a b‖ ≤ ε h := fun h a b =>
    le_trans (Finset.single_le_sum (f := fun b => ‖((h * h0⁻¹).val - 1) a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b))
      (Finset.single_le_sum (f := fun a => ∑ b, ‖((h * h0⁻¹).val - 1) a b‖) (fun _ _ => by positivity) (Finset.mem_univ a))
  have hε1 : ∀ h, 0 ≤ ε h := fun h => by positivity
  show Tendsto _ _ _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa using (hε0.const_mul A).mul_const B)
  filter_upwards [hε0.eventually (Iio_mem_nhds hδ)] with h hh
  have h1 := H L (nr L) _ (Tr k1d L f hf h0).2 B (h * h0⁻¹) (ε h) (hε1 h) (le_of_lt hh) (hle h) hB
  rw [← map_sub]
  refine norm_io_le k1d k3 auxiliary_property_holds L N _ _ (nonneg_of_seminormBound h1) ?_
  have e : (Tr k1d L f hf h - Tr k1d L f hf h0).1 = fun x => (Tr k1d L f hf h0).1 (x * (h * h0⁻¹)) - (Tr k1d L f hf h0).1 x := by
    funext x
    show f (x * h) - f (x * h0) = f (x * (h * h0⁻¹) * h0) - f (x * h0)
    rw [mul_assoc x, inv_mul_cancel_right]
  rw [e]; exact h1

theorem w_mem (k1d : InducedSpaceStability) (L : List CharacterEntry) (v : InducedSectionSubmodule k1d 𝕜 n L) (w) : wordDerivative w v.1 ∈ NormalisedPrincipalSeries L := (k1d 𝕜 n L v.1 v.1 v.2 v.2).2.2.2.1 w

def dx {N : ℕ} (w : List (Fin n × Fin n × Bool)) (o : GL (Fin n) 𝕜) (hw : w.length ≤ N) (ho : IsUnitaryGL o) : WordUnitaryIndex 𝕜 n N := ⟨(w, o), hw, ho⟩

theorem pt_cont (k1d : InducedSpaceStability) (k2 : St_k2) (k3 : SmoothNormPolynomialGrowth) (k4 : SmoothNormTranslationLipschitz) (auxiliary_property_holds : LieDerivativeUnderIntegral) (L : List CharacterEntry) (f : GL (Fin n) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries L) (w) (g : GL (Fin n) 𝕜) :
    Continuous fun h => wordDerivative w (Tr k1d L f hf h).1 g := by
  obtain ⟨y, t, o, hy, ho, hd, -⟩ := (k2 𝕜 n).2.2 g _ (entryBound_size g)
  have e : ∀ h, wordDerivative w (Tr k1d L f hf h).1 g = (∏ i : Fin n, ch (L.getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val)) *
      io k1d k3 auxiliary_property_holds L w.length (Tr k1d L f hf h) (dx w o le_rfl ho) := fun h => by
    rw [derivativeEmbedding_apply]
    show wordDerivative w (Tr k1d L f hf h).1 g = _ * wordDerivative w (Tr k1d L f hf h).1 o
    rw [hd, ← mul_one (y * dg t * o), mul_assoc (y * dg t), (w_mem k1d L _ w).2 y t _ hy, mul_one]
  simp only [e]
  exact continuous_const.mul ((continuous_eval_const (dx w o le_rfl ho)).comp (J_cont k1d k3 k4 auxiliary_property_holds L f hf w.length))

theorem pt_bd (k1d : InducedSpaceStability) (k3 : SmoothNormPolynomialGrowth) (L : List CharacterEntry) (f : GL (Fin n) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries L) (w) (C : ℝ) :
    ∃ (K : ℝ) (r : ℕ), ∀ h g, HasEntriesBoundedBy C g → ‖wordDerivative w (Tr k1d L f hf h).1 g‖ ≤ sz h ^ r * K := by
  obtain ⟨A, r0, H⟩ := pt (𝕜 := 𝕜) (n := n) k3 L
  obtain ⟨K, r, hK⟩ := tr_bd k1d k3 L f hf w.length
  refine ⟨A * max C 1 ^ r0 * K, r, fun h g hg => ?_⟩
  have h0 : PBk 0 (wordDerivative w (Tr k1d L f hf h).1) (sz h ^ r * K) := fun w' hw' x hx => by
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw')]
    exact hK h w le_rfl x hx
  have := H _ (w_mem k1d L _ w) _ h0 (max C 1) (le_max_right _ _) g (entryBound_mono_of_le (le_max_left _ _) hg)
  rwa [show A * max C 1 ^ r0 * (sz h ^ r * K) = sz h ^ r * (A * max C 1 ^ r0 * K) by ring] at this

end GeneralLinearForms.Proofs₂.InducedSectionFunctionalIntegral
