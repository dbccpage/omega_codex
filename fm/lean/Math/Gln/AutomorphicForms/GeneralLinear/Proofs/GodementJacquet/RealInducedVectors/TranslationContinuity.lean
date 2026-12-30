import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealInducedVectors.HahnBanach

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionRealPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {n : ℕ}

theorem ent_le {ι : Type} [Fintype ι] (F : ι → ι → ℝ) (hF : ∀ a b, 0 ≤ F a b) (a b : ι) : F a b ≤ ∑ a, ∑ b, F a b :=
  (Finset.single_le_sum (f := fun b => F a b) (fun _ _ => hF a _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, F a b) (fun _ _ => Finset.sum_nonneg fun _ _ => hF _ _) (Finset.mem_univ a))

theorem exists_one_le_entryBound₂ (z : GL (Fin n) ℝ) : ∃ C, 1 ≤ C ∧ HasEntriesBoundedBy C z := by
  refine ⟨1 + ∑ a, ∑ b, (‖z.val a b‖ + ‖z.inv a b‖), le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity), fun a b => ⟨?_, ?_⟩⟩
  · have := ent_le (fun a b => ‖z.val a b‖ + ‖z.inv a b‖) (fun _ _ => by positivity) a b
    linarith [norm_nonneg (z.inv a b)]
  · have := ent_le (fun a b => ‖z.val a b‖ + ‖z.inv a b‖) (fun _ _ => by positivity) a b
    linarith [norm_nonneg (z.val a b)]

variable [CompactSpace (O n)]

section r1
variable (h1 : ConverseTheoremPreliminaries.St_r1)
include h1

theorem norm_ph_le_max_of_PB {N : ℕ} {F : GL (Fin n) ℝ → ℂ} (hF : IsSmoothOnRealGroup F) {B : ℝ} (h : HasOrthogonalDerivativeBound N F B) : ‖ph N F‖ ≤ max B 0 :=
  norm_wordDerivFamily_le h1 hF (le_max_right _ _) fun w hw x hx => (h w hw x hx).trans (le_max_left _ _)

theorem wordDerivFamily_translate_sub {N : ℕ} {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (z z₀ : GL (Fin n) ℝ) :
    ph N (fun x => f (x * z)) - ph N (fun x => f (x * z₀)) = ph N (fun x => f (x * z) - f (x * z₀)) := by
  have := wordDerivFamily_smul_add h1 (N := N) (smooth_rightTranslate₃ h1 hf z₀) (smooth_rightTranslate₃ h1 hf z) (-1)
  calc ph N (fun x => f (x * z)) - ph N (fun x => f (x * z₀))
      = (-1 : ℂ) • ph N (fun x => f (x * z₀)) + ph N (fun x => f (x * z)) := by rw [neg_one_smul, neg_add_eq_sub]
    _ = ph N ((-1 : ℂ) • (fun x => f (x * z₀)) + fun x => f (x * z)) := this.symm
    _ = _ := by congr 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem continuous_seminorm_right_translate (h3 : ConverseTheoremPreliminaries.InducedDerivativeBounds) (h4 : ConverseTheoremPreliminaries.InducedDerivativeTranslateBounds) {χ : ℕ → ℝˣ → ℂ} (hm : Mod χ) {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f)
    (hi : Ind χ f) (N : ℕ) : Continuous fun z : GL (Fin n) ℝ => ph N (fun x => f (x * z)) := by
  obtain ⟨A, r, hA⟩ := h3 n χ N hm
  obtain ⟨A', δ, hδ, hA'⟩ := h4 n χ N hm
  obtain ⟨A1, r1, hA1⟩ := h3 n χ (N + 1) hm
  obtain ⟨B, hB⟩ := (hA1 f hi hf).1
  rw [continuous_iff_continuousAt]; intro z₀
  obtain ⟨C, hC1, hC⟩ := exists_one_le_entryBound₂ z₀
  set e : GL (Fin n) ℝ → ℝ := fun z => ∑ a, ∑ b, ‖((z₀⁻¹ * z).val - 1) a b‖ with he_def
  have hec : Continuous e := by
    have : Continuous fun z : GL (Fin n) ℝ => (z₀⁻¹ * z).val := Units.continuous_val.comp (continuous_const.mul continuous_id)
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((this.sub continuous_const).matrix_elem a b).norm
  have he0 : e z₀ = 0 := by simp [he_def]
  have hbd : ∀ z, e z < δ → ‖ph N (fun x => f (x * z)) - ph N (fun x => f (x * z₀))‖ ≤ max (A * C ^ r * (A' * e z * B)) 0 := by
    intro z hz
    set y := z₀⁻¹ * z
    have hy : ∀ a b, ‖(y.val - 1) a b‖ ≤ e z := fun a b => ent_le (fun a b => ‖(y.val - 1) a b‖) (fun _ _ => norm_nonneg _) a b
    have hH := hA' f B y (e z) hi hf (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hz.le hy hB
    have hsH : IsSmoothOnRealGroup fun x => f (x * y) - f x := by
      have := smooth_smul_add₂ h1 hf (smooth_rightTranslate₃ h1 hf y) (-1)
      convert this using 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hiH : Ind χ fun x => f (x * y) - f x := by
      have := ind_lin hi (ind_R hi y) (-1)
      convert this using 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h2 := (hA _ hiH hsH).2 _ z₀ C hC1 hC hH
    have hz : z₀ * y = z := mul_inv_cancel_left z₀ z
    have heq : (fun x => (fun x => f (x * y) - f x) (x * z₀)) = fun x => f (x * z) - f (x * z₀) := by
      funext x; simp only [mul_assoc, hz]
    rw [heq] at h2
    rw [wordDerivFamily_translate_sub h1 hf]
    have hs2 : IsSmoothOnRealGroup fun x => f (x * z) - f (x * z₀) := by
      have := smooth_smul_add₂ h1 (smooth_rightTranslate₃ h1 hf z₀) (smooth_rightTranslate₃ h1 hf z) (-1)
      convert this using 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    exact norm_ph_le_max_of_PB h1 hs2 h2
  have hev : ∀ᶠ z in 𝓝 z₀, ‖ph N (fun x => f (x * z)) - ph N (fun x => f (x * z₀))‖ ≤ max (A * C ^ r * (A' * e z * B)) 0 := by
    have : ∀ᶠ z in 𝓝 z₀, e z < δ := (hec.tendsto z₀).eventually (gt_mem_nhds (by rw [he0]; exact hδ))
    exact this.mono hbd
  have hlim : Tendsto (fun z => max (A * C ^ r * (A' * e z * B)) 0) (𝓝 z₀) (𝓝 0) := by
    have : Continuous fun z => max (A * C ^ r * (A' * e z * B)) 0 := by fun_prop
    simpa [he0] using this.tendsto z₀
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hev hlim)

end r1

end GeneralLinearForms.GodementJacquet.ConvolutionRealPlace
