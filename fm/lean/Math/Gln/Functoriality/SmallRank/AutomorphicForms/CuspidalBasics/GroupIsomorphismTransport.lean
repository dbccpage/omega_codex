import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
open MeasureTheory Filter Topology SymplecticTransfer
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
variable {H H' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [MeasurableSpace H'] [BorelSpace H']
  {Γ : Subgroup H} {𝒩 : Set (Subgroup H)} {μ : Measure H} {D : Set H}
  {Γ' : Subgroup H'} {𝒩' : Set (Subgroup H')} {μ' : Measure H'} {D' : Set H'}
theorem closed_map (T : (H' → ℂ) ≃ₗ[ℂ] (H → ℂ)) (h1 : ∀ φ, φ ∈ C2 Γ' 𝒩' μ' D' ↔ T φ ∈ C2 Γ 𝒩 μ D)
    (h2 : ∀ h, ∃ h', ∃ a : ℂ, ∀ φ, rt h (T φ) = a • T (rt h' φ))
    (h3 : ∀ φ, eLpNorm (T φ) 2 (μ.restrict D) = eLpNorm φ 2 (μ'.restrict D'))
    {σ} (h : ClosedInv Γ' 𝒩' μ' D' σ) : ClosedInv Γ 𝒩 μ D (σ.map T.toLinearMap) := by
  refine ⟨?_, ?_, fun φ hφ ha => ?_⟩
  · rintro _ ⟨φ, hφ, rfl⟩; exact (h1 φ).1 (h.1 hφ)
  · rintro g _ ⟨φ, hφ, rfl⟩
    obtain ⟨g', a, e⟩ := h2 g
    exact ⟨a • rt g' φ, σ.smul_mem _ (h.2.1 _ _ hφ), by rw [map_smul]; exact (e φ).symm⟩
  obtain ⟨φ, rfl⟩ := T.surjective φ
  refine ⟨φ, h.2.2 φ ((h1 φ).2 hφ) fun ε hε => ?_, rfl⟩
  obtain ⟨_, ⟨φ', h', rfl⟩, e⟩ := ha ε hε
  exact ⟨φ', h', by rw [← h3, map_sub]; exact e⟩
theorem cusp_map (T : (H' → ℂ) ≃ₗ[ℂ] (H → ℂ)) (h1 : ∀ φ, φ ∈ C2 Γ' 𝒩' μ' D' ↔ T φ ∈ C2 Γ 𝒩 μ D)
    (h2 : ∀ h, ∃ h', ∃ a : ℂ, ∀ φ, rt h (T φ) = a • T (rt h' φ))
    (h2' : ∀ h', ∃ h, ∃ a : ℂ, ∀ φ, T (rt h' φ) = a • rt h (T φ))
    (h3 : ∀ φ, eLpNorm (T φ) 2 (μ.restrict D) = eLpNorm φ 2 (μ'.restrict D'))
    {σ} (h : CuspRep Γ' 𝒩' μ' D' σ) : CuspRep Γ 𝒩 μ D (σ.map T.toLinearMap) := by
  refine ⟨closed_map T h1 h2 h3 h.1, fun e => h.2.1 (by simpa using e), fun τ hle hτ => ?_⟩
  have e : (τ.map T.symm.toLinearMap).map T.toLinearMap = τ := by
    rw [← Submodule.map_comp]; simp
  have := closed_map T.symm (fun φ => by rw [h1, T.apply_symm_apply]) (fun g => by
    obtain ⟨g', a, e⟩ := h2' g
    refine ⟨g', a, fun φ => T.injective ?_⟩
    rw [e, map_smul, T.apply_symm_apply, T.apply_symm_apply]) (fun φ => by rw [← h3, T.apply_symm_apply]) hτ
  rcases h.2.2 _ (by
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨ψ, h', rfl⟩ := hle hφ
    simpa using h') this with a | a
  · left; rw [← e, a, Submodule.map_bot]
  · right; rw [← e, a]
def restrictContinuousMulEquiv (e : H ≃ₜ* H') {U : Subgroup H} {U' : Subgroup H'} (h : ∀ u, u ∈ U ↔ e u ∈ U') : U ≃ₜ* U' where
  toFun u := ⟨e u.1, (h _).1 u.2⟩
  invFun u := ⟨e.symm u.1, (h _).2 (by rw [e.apply_symm_apply]; exact u.2)⟩
  left_inv u := Subtype.ext (e.symm_apply_apply _)
  right_inv u := Subtype.ext (e.apply_symm_apply _)
  map_mul' a b := Subtype.ext (map_mul e a.1 b.1)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
theorem fd_iso (e : H ≃ₜ* H') (hΓ : ∀ x, x ∈ Γ ↔ e x ∈ Γ') (hD : IsFundamentalDomain Γ D μ) :
    IsFundamentalDomain Γ' (e '' D) (μ.map e) :=
  hD.image_of_equiv e.toEquiv (MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv
    ⟨e.continuous.measurable, rfl⟩).quasiMeasurePreserving (restrictContinuousMulEquiv e hΓ).symm.toEquiv fun γ u => by
      change e (e.symm γ.1 * u) = γ.1 * e u
      simp
theorem setInt_iso (e : H ≃ₜ* H') (f : H' → ℂ) : ∫ u in e '' D, f u ∂μ.map e = ∫ u in D, f (e u) ∂μ := by
  have := e.toHomeomorph.measurableEmbedding.setIntegral_map (μ := μ) f (e '' D)
  rwa [show e.toHomeomorph ⁻¹' (e '' D) = D from e.injective.preimage_image D] at this
theorem cuspidal_iso (e : H ≃ₜ* H') (hΓ : ∀ x, x ∈ Γ ↔ e x ∈ Γ')
    (hN : ∀ U ∈ 𝒩, ∃ U' ∈ 𝒩', ∀ u, u ∈ U ↔ e u ∈ U') {φ} (h : Cuspidal Γ' 𝒩' φ) :
    Cuspidal Γ 𝒩 (φ ∘ e) := fun U hU ν E q g => by
  obtain ⟨U', hU', a⟩ := hN U hU
  obtain ⟨C, hC, hE⟩ := q.2.2.2
  have := q.1
  have := h U' hU' (ν.map (restrictContinuousMulEquiv e a)) (restrictContinuousMulEquiv e a '' E) ⟨(restrictContinuousMulEquiv e a).isHaarMeasure_map ν,
    fd_iso (restrictContinuousMulEquiv e a) (fun x => hΓ x.1) q.2.1, by
      refine ((restrictContinuousMulEquiv e a).toHomeomorph.measurableEmbedding.map_apply _ _).trans ?_
      rw [show (restrictContinuousMulEquiv e a).toHomeomorph ⁻¹' (restrictContinuousMulEquiv e a '' E) = E from (restrictContinuousMulEquiv e a).injective.preimage_image E, q.2.2.1],
      _, hC.image (restrictContinuousMulEquiv e a).continuous, Set.image_mono hE⟩ (e g)
  rw [setInt_iso] at this
  simp only [Function.comp, map_mul]; exact this
theorem restr_iso (e : H ≃ₜ* H') (μ : Measure H) (D : Set H) :
    (μ.map e).restrict (e '' D) = (μ.restrict D).map e := by
  have := e.toHomeomorph.measurableEmbedding.restrict_map μ (e '' D)
  rwa [show e.toHomeomorph ⁻¹' (e '' D) = D from e.injective.preimage_image D] at this
theorem cusp_iso (e : H' ≃ₜ* H) (hΓ : ∀ x, x ∈ Γ' ↔ e x ∈ Γ)
    (hN : ∀ U ∈ 𝒩', ∃ U' ∈ 𝒩, ∀ u, u ∈ U ↔ e u ∈ U') (hN' : ∀ U' ∈ 𝒩, ∃ U ∈ 𝒩', ∀ u, u ∈ U ↔ e u ∈ U')
    {σ} (h : CuspRep Γ 𝒩 μ D σ) :
    CuspRep Γ' 𝒩' (μ.map e.symm) (e.symm '' D) (σ.map (LinearMap.funLeft ℂ ℂ e)) := by
  have hΓ' : ∀ x, x ∈ Γ ↔ e.symm x ∈ Γ' := fun x => by rw [hΓ, e.apply_symm_apply]
  have me := e.symm.toHomeomorph.measurableEmbedding
  have ee : ∀ φ : H → ℂ, (φ ∘ e) ∘ e.symm = φ := fun φ => funext fun x => by simp
  refine cusp_map (LinearEquiv.funCongrLeft ℂ ℂ e.toEquiv) (fun φ => ?_)
    (fun g => ⟨e g, 1, fun φ => funext fun x => by
      rw [one_smul]; exact congrArg φ (map_mul e x g)⟩)
    (fun g => ⟨e.symm g, 1, fun φ => funext fun x => by
      rw [one_smul]; change φ (e x * g) = φ (e (x * e.symm g)); simp⟩) (fun φ => ?_) h
  · change _ ↔ φ ∘ e ∈ _
    have m : MemLp (φ ∘ e) 2 ((μ.map e.symm).restrict (e.symm '' D)) ↔ MemLp φ 2 (μ.restrict D) := by
      rw [restr_iso]; exact me.memLp_map_measure_iff.trans (by rw [show (φ ∘ e) ∘ e.symm.toHomeomorph = φ from ee φ])
    refine ⟨fun a => ⟨a.1.comp e.continuous, fun γ hγ g => by simp [a.2.1 _ ((hΓ γ).1 hγ)], m.2 a.2.2.1,
      cuspidal_iso e hΓ hN a.2.2.2⟩, fun a => ⟨ee φ ▸ a.1.comp e.symm.continuous, fun γ hγ g => ?_,
      m.1 a.2.2.1, ee φ ▸ cuspidal_iso e.symm hΓ' (fun U' hU' => ?_) a.2.2.2⟩⟩
    · simpa using a.2.1 _ ((hΓ' γ).1 hγ) (e.symm g)
    · obtain ⟨U, hU, b⟩ := hN' U' hU'
      exact ⟨U, hU, fun u => by rw [b, e.apply_symm_apply]⟩
  · change eLpNorm (φ ∘ e) _ _ = _
    rw [restr_iso]
    exact me.eLpNorm_map_measure.trans (by rw [show (φ ∘ e) ∘ e.symm.toHomeomorph = φ from ee φ])
theorem C2_mul {c : H → ℂ} (hc : Continuous c) (hm : ∀ x y, c (x * y) = c x * c y) (hn : ∀ x, ‖c x‖ = 1)
    (hΓ : ∀ x ∈ Γ, c x = 1) (hN : ∀ U ∈ 𝒩, ∀ u ∈ U, c u = 1) {φ} (a : φ ∈ C2 Γ 𝒩 μ D) :
    (fun x => c x * φ x) ∈ C2 Γ 𝒩 μ D := by
  refine ⟨hc.mul a.1, fun γ hγ g => by simp only [hm, hΓ γ hγ, one_mul, a.2.1 γ hγ],
    a.2.2.1.of_le (hc.mul a.1).aestronglyMeasurable (ae_of_all _ fun x => by simp [hn]),
    fun U hU ν E q g => ?_⟩
  have : ∀ u : U, c (u.1 * g) = c g := fun u => by rw [hm, hN U hU u.1 u.2, one_mul]
  simp only [this]
  rw [integral_const_mul, a.2.2.2 U hU ν E q g, mul_zero]
theorem cusp_mul {c : H → ℂ} (hc : Continuous c) (hm : ∀ x y, c (x * y) = c x * c y) (hn : ∀ x, ‖c x‖ = 1)
    (hΓ : ∀ x ∈ Γ, c x = 1) (hN : ∀ U ∈ 𝒩, ∀ u ∈ U, c u = 1) (T : (H → ℂ) →ₗ[ℂ] (H → ℂ))
    (hT : ∀ φ x, T φ x = c x * φ x) {σ} (h : CuspRep Γ 𝒩 μ D σ) : CuspRep Γ 𝒩 μ D (σ.map T) := by
  have c0 : ∀ x, c x ≠ 0 := fun x e => by simpa [e] using hn x
  let T' : (H → ℂ) ≃ₗ[ℂ] (H → ℂ) := { T with
    invFun := fun φ x => (c x)⁻¹ * φ x
    left_inv := fun φ => funext fun x => by simp [hT, c0]
    right_inv := fun φ => funext fun x => by simp [hT, c0] }
  have hT' : ∀ φ, T' φ = fun x => c x * φ x := fun φ => funext (hT φ)
  refine cusp_map T' (fun φ => ⟨fun a => hT' φ ▸ C2_mul hc hm hn hΓ hN a, fun a => ?_⟩)
    (fun g => ⟨g, c g, fun φ => funext fun x => by simp [rt, hT', hm]; ring⟩)
    (fun g => ⟨g, (c g)⁻¹, fun φ => funext fun x => by simp [rt, hT', hm]; field_simp [c0]⟩)
    (fun φ => by
      by_cases hφ : AEStronglyMeasurable φ (μ.restrict D)
      · exact eLpNorm_congr_norm_ae (hT' φ ▸ hc.aestronglyMeasurable.mul hφ) hφ
          (ae_of_all _ fun x => by simp [hT', hn])
      · rw [eLpNorm_of_not_aestronglyMeasurable hφ, eLpNorm_of_not_aestronglyMeasurable]
        exact fun hh => hφ (((hc.inv₀ c0).aestronglyMeasurable.mul hh).congr
          (ae_of_all _ fun x => by simp [hT', c0]))) h
  have := C2_mul (c := fun x => (c x)⁻¹) (hc.inv₀ c0) (fun x y => by rw [hm, mul_inv]) (fun x => by simp [hn])
    (fun x hx => by simp [hΓ x hx]) (fun U hU u hu => by simp [hN U hU u hu]) a
  simpa [hT', c0] using this
theorem eq_of_ae [Countable Γ] [μ.IsHaarMeasure] (hD : IsFundamentalDomain Γ D μ) {φ ψ : H → ℂ}
    (h1 : Continuous φ) (h2 : Continuous ψ) (i1 : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g)
    (i2 : ∀ γ ∈ Γ, ∀ g, ψ (γ * g) = ψ g) (h : φ =ᵐ[μ.restrict D] ψ) : φ = ψ := by
  refine (Continuous.ae_eq_iff_eq μ h1 h2).1 ?_
  refine hD.measure_zero_of_invariant _ (fun γ => ?_) ?_
  · ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change ¬ φ (γ⁻¹.1 * x) = ψ (γ⁻¹.1 * x) ↔ ¬ φ x = ψ x
    rw [i1 _ γ⁻¹.2, i2 _ γ⁻¹.2]
  · have := (ae_restrict_iff'₀ hD.nullMeasurableSet).1 h
    refine measure_mono_null (fun x hx => ?_) this
    exact fun a => hx.1 (a hx.2)
end AutomorphicRepresentationsGL
