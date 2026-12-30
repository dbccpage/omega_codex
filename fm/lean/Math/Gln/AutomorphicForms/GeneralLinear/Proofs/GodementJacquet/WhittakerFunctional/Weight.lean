import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.WhittakerFunctional.InducedFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates (rowReplacedIdentity₂ inverseRowEntry e0 NonzeroCoordinateSet isOpen_nonzeroCoordinateSet)

section
variable {n l : ℕ} (L : Fin n) (hL : L.val + 1 = l) (p0 : Fin l) (hp : p0.val + 1 = l)
include hL hp

def wt (ω : GL (Fin n) ℝ → ℂ) (γ : GL (Fin n) ℝ) (ξ : Fin l → ℝ) : ℂ :=
  ω ((gam n l ξ)⁻¹ * γ) * ((|((gam n l ξ)⁻¹ * γ).val.det| : ℝ) : ℂ)

theorem e0_U : e0 l ∈ NonzeroCoordinateSet p0 := by
  show e0 l p0 ≠ 0; simp [e0, hp]

theorem gam_e0 : gam n l (e0 l) = 1 := by
  apply Units.ext
  rw [GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.gam_val L hL p0 hp _ (e0_U L hL p0 hp), Units.val_one]
  ext a b
  simp only [rowReplacedIdentity₂, of_apply, one_apply, GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.ext, e0]
  by_cases ha : a.val + 1 = l
  · rw [if_pos ha]
    by_cases hb : b.val < l
    · rw [dif_pos hb]
      by_cases hab : a = b
      · subst hab; simp [ha]
      · have : ¬ b.val + 1 = l := fun e => hab (Fin.ext (by omega))
        simp [this, hab]
    · rw [dif_neg hb]; have : a ≠ b := fun e => hb (by rw [← e]; omega)
      simp [this]
  · rw [if_neg ha]

theorem wt_cont (hm : St_mat) (ω : GL (Fin n) ℝ → ℂ) (hω : ContinuousOn ω {γ | Low l γ}) :
    ContinuousOn (fun q : GL (Fin n) ℝ × (Fin l → ℝ) => wt ω q.1 q.2) ({γ | Low (l - 1) γ} ×ˢ NonzeroCoordinateSet p0) := by
  have hg : ContinuousOn (fun q : GL (Fin n) ℝ × (Fin l → ℝ) => (gam n l q.2)⁻¹ * q.1) ({γ | Low (l - 1) γ} ×ˢ NonzeroCoordinateSet p0) :=
    ((gi_cont L hL p0 hp).comp continuous_snd.continuousOn (fun q hq => hq.2)).mul continuous_fst.continuousOn
  have hd : Continuous fun g : GL (Fin n) ℝ => ((|g.val.det| : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_abs.comp (Units.continuous_val.matrix_det))
  exact (hω.comp hg (fun q hq => Low_gam_inv_mul L hL p0 hp hm q.2 hq.2 q.1 hq.1)).mul (hd.comp_continuousOn hg)

theorem continuousOn_integral_mul_wt (hm : St_mat) (ω : GL (Fin n) ℝ → ℂ) (hω : ContinuousOn ω {γ | Low l γ})
    (F : (Fin l → ℝ) → ℂ) (hF : Bump l F) :
    ContinuousOn (fun γ => ∫ ξ, F ξ * wt ω γ ξ) {γ | Low (l - 1) γ} := by
  refine continuousOn_integral_of_compact_support (k := tsupport F) (GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.bump_cs hF) ?_ ?_
  · intro q hq
    by_cases hqU : q.2 ∈ NonzeroCoordinateSet p0
    · have h1 : ContinuousWithinAt (fun q : GL (Fin n) ℝ × (Fin l → ℝ) => F q.2 * wt ω q.1 q.2)
          ({γ | Low (l - 1) γ} ×ˢ NonzeroCoordinateSet p0) q :=
        ((hF.1.continuous.comp continuous_snd).continuousAt.continuousWithinAt).mul
          (wt_cont L hL p0 hp hm ω hω q ⟨hq.1, hqU⟩)
      refine h1.mono_of_mem_nhdsWithin ?_
      exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (((isOpen_nonzeroCoordinateSet p0).preimage continuous_snd).mem_nhds hqU))
        (fun r hr => ⟨hr.1.1, hr.2⟩)
    · have hnt : q.2 ∉ tsupport F := fun h => hqU (GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.bump_U p0 hp hF h)
      have hz : F =ᶠ[𝓝 q.2] 0 := notMem_tsupport_iff_eventuallyEq.mp hnt
      have hz2 : (Function.uncurry fun γ ξ => F ξ * wt ω γ ξ) =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [continuous_snd.continuousAt.eventually hz] with r hr
        simp [Function.uncurry, hr]
      refine (continuousWithinAt_const (b := (0 : ℂ))).congr_of_eventuallyEq (nhdsWithin_le_nhds hz2) ?_
      exact hz2.self_of_nhds
  · intro γ ξ _ hξ
    rw [image_eq_zero_of_notMem_tsupport hξ, zero_mul]

end
end GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
