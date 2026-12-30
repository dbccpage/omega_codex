import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.MirabolicSubgroup
import Gln.ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.ColumnSupport
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.Injectivity
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.Uniqueness
set_option autoImplicit false
open MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitMirabolicAverage
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup ArtinGaloisProofs.WhittakerUnipotentIntegral₂
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem zero_mem_whittaker₂ (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle) : (fun _ : x.G n => (0 : ℂ)) ∈ σ.Wh ψ :=
  ⟨0, 0, fun u _ _ b => by simp, by funext g; simp⟩

theorem const_mul_mem_whittaker {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ) (c : ℂ) :
    (fun g => c * W g) ∈ σ.Wh ψ := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  exact ⟨Λ, c • a, hΛ, funext fun g => by simp⟩

theorem add_mem_whittaker {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} (hc : Continuous ψ) (hψ : ψ ≠ 1) {W₁ W₂ : x.G n → ℂ}
    (h₁ : W₁ ∈ σ.Wh ψ) (h₂ : W₂ ∈ σ.Wh ψ) : (fun g => W₁ g + W₂ g) ∈ σ.Wh ψ := by
  obtain ⟨Λ₁, a₁, hΛ₁, rfl⟩ := h₁
  obtain ⟨Λ₂, a₂, hΛ₂, rfl⟩ := h₂
  by_cases h0 : Λ₁ = 0
  · subst h0
    exact ⟨Λ₂, a₂, hΛ₂, funext fun g => by simp⟩
  · obtain ⟨c, rfl⟩ := ArtinGalois.EllipticWhittakerLocal.whittakerFunctionalUnique_holds x ψ hc hψ n σ Λ₁ Λ₂ hΛ₁ hΛ₂ h0
    exact ⟨Λ₁, a₁ + c • a₂, hΛ₁, funext fun g => by simp⟩

theorem rightTranslate_mem_whittaker₂ {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ) (y : x.G n) :
    (fun g => W (g * y)) ∈ σ.Wh ψ := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  exact ⟨Λ, σ.π y a, hΛ, funext fun g => by simp [map_mul]⟩

theorem sum_mem_whittaker {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} (hc : Continuous ψ) (hψ : ψ ≠ 1) {ι : Type} (s : Finset ι)
    (c : ι → ℂ) (W : ι → x.G n → ℂ) (hW : ∀ i ∈ s, W i ∈ σ.Wh ψ) :
    (fun g => ∑ i ∈ s, c i * W i g) ∈ σ.Wh ψ := by
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_whittaker₂ σ ψ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact add_mem_whittaker hc hψ (const_mul_mem_whittaker (hW a (Finset.mem_insert_self a s)) (c a))
      (ih fun i hi => hW i (Finset.mem_insert_of_mem hi))

theorem int_fam_mem {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} (hc : Continuous ψ) (hψ : ψ ≠ 1)
    {H : x.G n → x.G n → ℂ} (hH : ∀ y, (fun a => H a y) ∈ σ.Wh ψ) {U : Set (x.G n)} (hU : IsOpen U) (hU1 : (1 : x.G n) ∈ U)
    (hinv : ∀ a y, ∀ k ∈ U, H a (y * k) = H a y) (μ : Measure (x.G n)) [IsFiniteMeasure μ] {S : Set (x.G n)}
    (hS : IsCompact S) (hμ : μ Sᶜ = 0) {c : x.G n → ℂ} (hcc : Continuous c) (y : x.G n) :
    (fun a => ∫ z, c z * H a (y * z) ∂μ) ∈ σ.Wh ψ := by
  have : BorelSpace (x.G n) := ⟨rfl⟩
  let F : x.G n → x.G n → ℂ := fun z a => H a (y * z)
  have lf : IsLocallyConstant F := by
    refine (IsLocallyConstant.iff_exists_open F).2 fun z => ?_
    refine ⟨(fun z' => z⁻¹ * z') ⁻¹' U, hU.preimage (continuous_const.mul continuous_id), by simpa using hU1,
      fun z' hz' => ?_⟩
    funext a
    show H a (y * z') = H a (y * z)
    have e : y * z' = (y * z) * (z⁻¹ * z') := by group
    rw [e, hinv a (y * z) _ hz']
  have fin : (F '' S).Finite := by
    have : CompactSpace S := isCompact_iff_compactSpace.1 hS
    rw [Set.image_eq_range]
    exact (lf.comp_continuous continuous_subtype_val).range_finite
  have mv : ∀ v, MeasurableSet (F ⁻¹' {v}) := fun v => (lf.isOpen_fiber v).measurableSet
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hcc.continuousOn
  have ae : ∀ᵐ z ∂μ, z ∈ S := mem_ae_iff.2 hμ
  have ic : Integrable c μ := Integrable.of_bound hcc.aestronglyMeasurable M (by
    filter_upwards [ae] with z hz using hM z hz)
  have key : ∀ a, ∫ z, c z * H a (y * z) ∂μ = ∑ v ∈ fin.toFinset, (∫ z in F ⁻¹' {v}, c z ∂μ) * v a := by
    intro a
    calc ∫ z, c z * H a (y * z) ∂μ
        = ∫ z, ∑ v ∈ fin.toFinset, (F ⁻¹' {v}).indicator c z * v a ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [ae] with z hz
          rw [Finset.sum_eq_single (F z)]
          · rw [Set.indicator_of_mem (show z ∈ F ⁻¹' {F z} from rfl)]
          · intro v _ hv
            rw [Set.indicator_of_notMem (show z ∉ F ⁻¹' {v} from fun e => hv (Eq.symm e)), zero_mul]
          · exact fun e => absurd (fin.mem_toFinset.2 ⟨z, hz, rfl⟩) e
      _ = _ := by
          rw [integral_finsetSum _ fun v _ => (ic.indicator (mv v)).mul_const _]
          exact Finset.sum_congr rfl fun v _ => by rw [integral_mul_const, integral_indicator (mv v)]
  have hmem := sum_mem_whittaker hc hψ fin.toFinset (fun v => ∫ z in F ⁻¹' {v}, c z ∂μ) (fun v => v) (fun v hv => by
    obtain ⟨z, -, rfl⟩ := fin.mem_toFinset.1 hv
    exact hH (y * z))
  convert hmem using 1
  funext a
  exact key a

end ArtinGaloisProofs.SplitMirabolicAverage
