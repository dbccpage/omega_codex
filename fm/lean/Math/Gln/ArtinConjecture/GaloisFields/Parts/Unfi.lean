import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertTestFunctions.MeasurableAction
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open NumberField MeasureTheory Matrix Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertUnfolding
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs

section
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
  {m : ℕ}

def TranslatedWhittakerPeriod (t : Q.x.G (m + 1)) (W : Q.x.G (m + 1) → ℂ) (u : RamanujanSelberg.KO Q.x.v (m + 1)) : ℂ := Q.per (Q.tr (u.1 * t⁻¹) W)

def hf (t : Q.x.G (m + 1)) (W : Q.x.G (m + 1) → ℂ) (s : Q.BorelMatrixSpace (m + 1)) : ℂ :=
  if s ∈ SymmetricSpaceIntegralPoints Q then conj (Q.InertTestFunctionOfWhittaker W (Q.act s (t⁻¹).val)) else 0

variable (σ : LocalCorrespondence.Irr Q.x (m + 1)) (hD : Q.Dist σ) (W : Q.x.G (m + 1) → ℂ) (hW : W ∈ σ.Wh Q.Dx.ψ)
  (t : Q.x.G (m + 1))
include hD hW t

theorem integrand_act_one_eq_conj_translatedWhittakerPeriod (u : RamanujanSelberg.KO Q.x.v (m + 1)) : hf Q t W (Q.act 1 u.1.val) = conj (TranslatedWhittakerPeriod Q t W u) := by
  rw [hf, if_pos (act_one_mem_symmetricSpaceIntegralPoints Q u), ← ArtinGaloisProofs.InertUnramifiedVector.act_mul, ← Units.val_mul, whittakerOrbitFunction_act_eq_period Q σ hD W hW]; rfl

theorem hf_act (u k : RamanujanSelberg.KO Q.x.v (m + 1)) :
    hf Q t W (Q.act (Q.act 1 u.1.val) k.1.val) = conj (TranslatedWhittakerPeriod Q t W (u * k)) := by
  rw [← ArtinGaloisProofs.InertUnramifiedVector.act_mul, ← Units.val_mul]; exact integrand_act_one_eq_conj_translatedWhittakerPeriod Q σ hD W hW t (u * k)

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
omit hD in
theorem isLocallyConstant_Fk : IsLocallyConstant (TranslatedWhittakerPeriod Q t W) := by
  obtain ⟨V, hVo, hV1, hVW⟩ := whittaker_right_invariant_open Q σ _ W hW
  rw [IsLocallyConstant.iff_eventually_eq]
  intro u
  have hc : Continuous (fun y : RamanujanSelberg.KO Q.x.v (m + 1) => t * (u.1⁻¹ * y.1) * t⁻¹) :=
    (continuous_const.mul (continuous_const.mul continuous_subtype_val)).mul continuous_const
  have hev : ∀ᶠ y in 𝓝 u, t * (u.1⁻¹ * y.1) * t⁻¹ ∈ V :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hVo.mem_nhds hV1)
  filter_upwards [hev] with y hy
  unfold TranslatedWhittakerPeriod
  congr 1
  funext x
  simp only [QL.tr]
  rw [show x * (y.1 * t⁻¹) = x * (u.1 * t⁻¹) * (t * (u.1⁻¹ * y.1) * t⁻¹) by group]
  exact hVW _ _ hy

variable (hL : ∀ s : Q.BorelMatrixSpace (m + 1), s ∈ SymmetricSpaceIntegralPoints Q → ∃ u : RamanujanSelberg.KO Q.x.v (m + 1), Q.act 1 u.1.val = s)
include hL

theorem pre_eq (U : Set ℂ) : SymmetricSpaceIntegralPoints Q ∩ hf Q t W ⁻¹' U =
      (fun u : RamanujanSelberg.KO Q.x.v (m + 1) => (Q.act 1 u.1.val : Q.BorelMatrixSpace (m + 1))) '' ((fun u => conj (TranslatedWhittakerPeriod Q t W u)) ⁻¹' U) := by
  apply Set.Subset.antisymm
  · intro s hs
    obtain ⟨u, hu⟩ := hL s hs.1
    refine ⟨u, ?_, hu⟩
    have h2 : hf Q t W s ∈ U := hs.2
    rw [← hu, integrand_act_one_eq_conj_translatedWhittakerPeriod Q σ hD W hW t u] at h2
    exact h2
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨act_one_mem_symmetricSpaceIntegralPoints Q u, ?_⟩
    have h2 : conj (TranslatedWhittakerPeriod Q t W u) ∈ U := hu
    show hf Q t W (Q.act 1 u.1.val) ∈ U
    rw [integrand_act_one_eq_conj_translatedWhittakerPeriod Q σ hD W hW t u]; exact h2

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
omit hD hL in
theorem isClosed_preimage_conj_Fk (U : Set ℂ) : IsClosed ((fun u => conj (TranslatedWhittakerPeriod Q t W u)) ⁻¹' U) := by
  have hlc : IsLocallyConstant (fun u => conj (TranslatedWhittakerPeriod Q t W u)) := (isLocallyConstant_Fk Q σ W hW t).comp (fun z : ℂ => conj z)
  have ho : IsOpen ((fun u => conj (TranslatedWhittakerPeriod Q t W u)) ⁻¹' Uᶜ) := hlc Uᶜ
  rw [Set.preimage_compl] at ho
  exact isOpen_compl_iff.1 ho

omit hD hL hW in
theorem continuous_act_one_glIntegers : Continuous (fun u : RamanujanSelberg.KO Q.x.v (m + 1) => (Q.act 1 u.1.val : Q.BorelMatrixSpace (m + 1))) := by
  have e : (fun u : RamanujanSelberg.KO Q.x.v (m + 1) => (Q.act 1 u.1.val : Q.BorelMatrixSpace (m + 1))) =
      fun u => ((u.1)⁻¹).val * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) * (u.1.val.map Q.σ) := by
    funext u; simp only [QL.act, QL.entrywiseConjugate, Matrix.coe_units_inv]
  rw [e]
  have h1 : Continuous fun u : RamanujanSelberg.KO Q.x.v (m + 1) => u.1 := continuous_subtype_val
  exact ((Units.continuous_coe_inv.comp h1).matrix_mul continuous_const).matrix_mul
    ((Units.continuous_val.comp h1).matrix_map Q.cont)

theorem closed_pre (U : Set ℂ) : IsClosed (SymmetricSpaceIntegralPoints Q ∩ hf Q t W ⁻¹' U) := by
  rw [pre_eq Q σ hD W hW t hL U]
  exact ((isClosed_preimage_conj_Fk Q σ W hW t U).isCompact.image (continuous_act_one_glIntegers Q t)).isClosed

theorem B_closed : IsClosed (SymmetricSpaceIntegralPoints Q : Set (Q.BorelMatrixSpace (m + 1))) := by
  have := closed_pre Q σ hD W hW t hL Set.univ
  rwa [Set.preimage_univ, Set.inter_univ] at this

theorem hf_meas : Measurable (hf Q t W) := by
  intro U _
  rw [← Set.inter_union_compl (hf Q t W ⁻¹' U) (SymmetricSpaceIntegralPoints Q), Set.inter_comm, Set.inter_comm _ (SymmetricSpaceIntegralPoints Q)ᶜ]
  refine ((closed_pre Q σ hD W hW t hL U).measurableSet).union ?_
  have e : (SymmetricSpaceIntegralPoints Q)ᶜ ∩ hf Q t W ⁻¹' U = (SymmetricSpaceIntegralPoints Q)ᶜ ∩ {_s | (0 : ℂ) ∈ U} := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hs, h⟩; rw [hf, if_neg hs] at h; exact ⟨hs, h⟩
    · rintro ⟨hs, h⟩; rw [hf, if_neg hs]; exact ⟨hs, h⟩
  rw [e]
  exact (B_closed Q σ hD W hW t hL).measurableSet.compl.inter (MeasurableSet.const _)

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem hf_bdd : ∃ C : ℝ, ∀ s, ‖hf Q t W s‖ ≤ C := by
  obtain ⟨C, hC⟩ := (((isLocallyConstant_Fk Q σ W hW t).range_finite).image (fun z : ℂ => ‖z‖)).bddAbove
  refine ⟨max C 0, fun s => ?_⟩
  by_cases hs : s ∈ SymmetricSpaceIntegralPoints Q
  · obtain ⟨u, rfl⟩ := hL s hs
    rw [integrand_act_one_eq_conj_translatedWhittakerPeriod Q σ hD W hW t u, Complex.norm_conj]
    exact le_max_of_le_left (hC ⟨_, ⟨u, rfl⟩, rfl⟩)
  · rw [hf, if_neg hs, norm_zero]; exact le_max_right _ _

end
end ArtinGaloisProofs.InertUnfolding
