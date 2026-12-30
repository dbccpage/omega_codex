import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.GrowthBounds.CosetTerm

open Filter MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.CosetSumTermBound
open GeneralLinearForms.Proofs₂

section pure
variable {H ι : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (f : ι → H → ℂ) (Ω : Set H)

def LocalMajorant₂ (x : H) (i : ι) : ℝ≥0∞ := ⨆ o ∈ Ω, ‖f i (o * x)‖ₑ

theorem nb (hΩ : Ω ∈ 𝓝 (1 : H)) (x : H) : {g : H | g * x⁻¹ ∈ Ω} ∈ 𝓝 x := by
  have h0 : Continuous (fun g : H => g * x⁻¹) := continuous_mul_const _
  have := h0.tendsto x
  rw [mul_inv_cancel] at this
  exact this hΩ

theorem loc (x : H) (hs : ∑' i, LocalMajorant₂ f Ω x i ≠ ⊤) (i : ι) (g : H) (hg : g * x⁻¹ ∈ Ω) : ‖f i g‖ ≤ (LocalMajorant₂ f Ω x i).toReal := by
  have hle : ‖f i g‖ₑ ≤ LocalMajorant₂ f Ω x i := by
    refine le_trans ?_ (le_iSup₂ (f := fun o (_ : o ∈ Ω) => ‖f i (o * x)‖ₑ) (g * x⁻¹) hg)
    simp
  have := ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hs i) hle
  simpa using this

theorem cpt_bd (hΩ : Ω ∈ 𝓝 (1 : H)) (hs : ∀ x, ∑' i, LocalMajorant₂ f Ω x i ≠ ⊤) (K : Set H) (hK : IsCompact K) :
    ∃ b : ι → ℝ, Summable b ∧ ∀ g ∈ K, ∀ i, ‖f i g‖ ≤ b i := by
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => {g : H | g * x⁻¹ ∈ Ω}) fun x _ => nb Ω hΩ x
  refine ⟨fun i => ∑ x ∈ t, (LocalMajorant₂ f Ω x i).toReal, summable_sum fun x _ => ENNReal.summable_toReal (hs x), fun g hg i => ?_⟩
  obtain ⟨x, hx, hgx⟩ := Set.mem_iUnion₂.1 (ht hg)
  exact (loc f Ω x (hs x) i g hgx).trans
    (Finset.single_le_sum (f := fun x => (LocalMajorant₂ f Ω x i).toReal) (fun _ _ => ENNReal.toReal_nonneg) hx)

theorem sum_bd (u : ι → ℂ) (F : ι → ℝ≥0∞) (Z B : ℝ) (hZ : 0 ≤ Z) (hu : ∀ i, ‖u i‖ₑ ≤ ENNReal.ofReal Z * F i)
    (hF : ∑' i, F i ≤ ENNReal.ofReal B) (hB : 0 ≤ B) : ‖∑' i, u i‖ ≤ Z * B := by
  have h1 : ‖∑' i, u i‖ₑ ≤ ENNReal.ofReal (Z * B) := by
    refine (enorm_tsum_le_tsum_enorm).trans ?_
    refine (ENNReal.tsum_le_tsum hu).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hZ]
    gcongr
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hZ hB)).1 h1
end pure

end GeneralLinearForms.GodementJacquet.CosetSumTermBound
