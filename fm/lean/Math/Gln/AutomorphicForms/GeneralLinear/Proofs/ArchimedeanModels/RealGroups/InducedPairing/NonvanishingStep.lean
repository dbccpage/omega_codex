import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InducedPairing.NonzeroAlmostEverywhere

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CommutingActionsContinuousFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {ι : Type}
  {R : ι → GL (Fin n) 𝕜 →* (X →L[ℂ] X)} {𝒱 : Submodule ℂ X} {𝔑 : ℕ → X → ℝ → Prop}

def Law (r : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (L : List CharacterEntry) (τ : X →ₗ[ℂ] ℂ) : Prop :=
  ∀ v ∈ 𝒱, ∀ (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ), Uni y →
    τ (r (y * dg t) v) = (∏ i : Fin n, ch (L.getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val)) * τ v

theorem getD_fst_eq_mir_getD_fst (L : List CharacterEntry) (j : ℕ) : (L.getD j 0).1 = ((mir L).getD j 0).1 := by
  have hf0 : (((0 : CharacterEntry).1, -conj (0 : CharacterEntry).2) : CharacterEntry) = 0 := by simp [Prod.ext_iff]
  have := List.getD_map (l := L) (n := j) (d := (0 : CharacterEntry)) (fun e : CharacterEntry => (e.1, -conj e.2))
  rw [hf0] at this
  unfold mir
  rw [this]

theorem law_keep {ν : Measure (GL (Fin n) 𝕜)} {i j : ι} (hR : ∀ i, SmoothVectorSpace (R i) 𝒱 𝔑) (hc : ∀ g h v, R i g (R j h v) = R j h (R i g v)) {L : List CharacterEntry}
    {τ τ' : X →ₗ[ℂ] ℂ} {φ : GL (Fin n) 𝕜 → ℂ} (hl : Law (R j) 𝒱 L τ) (hf : ∀ v ∈ 𝒱, τ' v = ∫ g, τ (R i g v) * conj (φ g) ∂ν) :
    Law (R j) 𝒱 L τ' := by
  intro v hv y t hy
  rw [hf _ ((hR j).tr v hv _), hf v hv, ← integral_const_mul]
  congr 1; funext g
  rw [hc, hl _ ((hR i).tr v hv g) y t hy, mul_assoc]

theorem step (hres : St_res) (hR : ∀ i, SmoothVectorSpace (R i) 𝒱 𝔑) (ν : Measure (GL (Fin n) 𝕜)) (hν : NuK ν) (i : ι) (L : List CharacterEntry)
    {τ : X →ₗ[ℂ] ℂ} (hτ : Ctv 𝔑 𝒱 τ) (hne : ∃ v ∈ 𝒱, τ v ≠ 0) (hl : Law (R i) 𝒱 L τ) :
    ∃ φ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (mir L), (∃ C : ℝ, ∀ g, IsUnitaryGL g → ‖φ g‖ ≤ C) ∧ ∃ τ' : X →ₗ[ℂ] ℂ, Ctv 𝔑 𝒱 τ' ∧ (∃ v ∈ 𝒱, τ' v ≠ 0) ∧
      ∀ v ∈ 𝒱, τ' v = ∫ g, τ (R i g v) * conj (φ g) ∂ν := by
  obtain ⟨v0, hv0, hn0⟩ := hne
  have hp : IsProbabilityMeasure ν := hν.1
  have hsm : ∀ v ∈ 𝒱, Continuous fun g => τ (R i g v) := fun v hv => GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.continuous_of_smoothGL ((hR i).smoothAtAndDerivativeEq τ hτ v hv).1
  have hW : (fun g => τ (R i g v0)) ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L := by
    refine ⟨((hR i).smoothAtAndDerivativeEq τ hτ v0 hv0).1, fun y t g hy => ?_⟩
    show τ (R i (y * dg t * g) v0) = _
    rw [map_mul, mul_apply_eq_comp]
    exact hl _ ((hR i).tr v0 hv0 g) y t hy
  obtain ⟨φ, hφ, he⟩ := hres 𝕜 n L (mir L) (fun j => getD_fst_eq_mir_getD_fst L j) _ hW
  have hφc : Continuous φ := GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.continuous_of_smoothGL hφ.1
  obtain ⟨N, C, hC⟩ := hτ
  obtain ⟨K, hK⟩ := exists_bound_form_unitary_action hR hC i
  obtain ⟨B0, hB0⟩ := (hR i).nb v0 hv0 N
  have hφb : ∀ g, IsUnitaryGL g → ‖φ g‖ ≤ C * (K * B0) := fun g hg => by rw [he g hg]; exact hK v0 hv0 B0 hB0 g hg
  have hbd : ∀ v ∈ 𝒱, ∀ B, 𝔑 N v B → ∀ᵐ g ∂ν, ‖τ (R i g v) * conj (φ g)‖ ≤ C * (K * B) * (C * (K * B0)) := by
    intro v hv B hB
    filter_upwards [hν.2.1] with g hg
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hK v hv B hB g hg) (hφb g hg) (norm_nonneg _) ((norm_nonneg _).trans (hK v hv B hB g hg))
  have hI : ∀ v ∈ 𝒱, Integrable (fun g => τ (R i g v) * conj (φ g)) ν := by
    intro v hv
    obtain ⟨B, hB⟩ := (hR i).nb v hv N
    exact Integrable.of_bound ((hsm v hv).mul (continuous_conj.comp hφc)).aestronglyMeasurable _ (hbd v hv B hB)
  let f : 𝒱 →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∫ g, τ (R i g v.1) * conj (φ g) ∂ν
      map_add' := fun v w => by
        rw [← integral_add (hI v.1 v.2) (hI w.1 w.2)]
        congr 1; funext g
        simp [add_mul]
      map_smul' := fun c v => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        congr 1; funext g
        simp [mul_assoc] }
  obtain ⟨τ', hτ'⟩ := LinearMap.exists_extend f
  have hf : ∀ v ∈ 𝒱, τ' v = ∫ g, τ (R i g v) * conj (φ g) ∂ν := fun v hv => LinearMap.congr_fun hτ' ⟨v, hv⟩
  refine ⟨φ, hφ, ⟨_, hφb⟩, τ', ⟨N, C * K * (C * (K * B0)), fun v hv B hB => ?_⟩, ⟨v0, hv0, ?_⟩, hf⟩
  · rw [hf v hv]
    have := norm_integral_le_of_norm_le_const (hbd v hv B hB)
    rw [probReal_univ, mul_one] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  · rw [hf v0 hv0]
    intro h0
    have e1 : (fun g => τ (R i g v0) * conj (φ g)) =ᵐ[ν] fun g => ((‖τ (R i g v0)‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [hν.2.1] with g hg
      rw [he g hg, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [integral_congr_ae e1, integral_complex_ofReal, Complex.ofReal_eq_zero] at h0
    have hI2 : Integrable (fun g => ‖τ (R i g v0)‖ ^ 2) ν := by
      refine Integrable.of_bound ((hsm v0 hv0).norm.pow 2).aestronglyMeasurable ((C * (K * B0)) ^ 2) ?_
      filter_upwards [hν.2.1] with g hg
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hK v0 hv0 B0 hB0 g hg) 2
    have h2 := (integral_eq_zero_iff_of_nonneg (fun g => by positivity) hI2).1 h0
    refine pos ν hν _ (hsm v0 hv0) (by rw [map_one]; exact hn0) ?_
    filter_upwards [h2] with g hg
    have : ‖τ (R i g v0)‖ ^ 2 = 0 := hg
    exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 this)

end GeneralLinearForms.Proofs₂.CommutingActionsContinuousFunctional
