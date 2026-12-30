import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerModel.UnipotentEmbedding

open Complex Matrix MeasureTheory RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerNonvanishing₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SymmetricFunctions GeneralLinearForms.WhittakerRays GeneralLinearForms.Proofs₂.AdmissibilityTransfer

theorem main : AdelicAnalysis.St_cusp → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.CoefficientFourierRelation → BumpProductMapsToSmoothVectors → KernelUniformApproximation → St_l0 := by
  intro hcu h1 h2 h4 hS hA k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 hμ hCS hne hV
  obtain ⟨v0, hv0, hv0n⟩ := (Submodule.ne_bot_iff _).1 hne
  have cu : ∀ v ∈ 𝒰, IsInvariantRationalUnipotentFromRow f.n (v : G k f.n → ℂ) ∧ (v ≠ 0 → IsCuspidalFunction₂ (v : G k f.n → ℂ)) := by
    intro v hv
    rcases (hCS.2 v hv).1 with rfl | ⟨h, -⟩
    · exact ⟨fun _ _ _ => rfl, fun h => (h rfl).elim⟩
    · exact ⟨((hcu k f.n v).1 h).1, fun _ => (hcu k f.n v).1 h⟩
  have hc0 : co (1 : k) 0 v0 ≠ 0 := (h4 k f.n 1 v0 one_ne_zero ((cu v0 hv0).2 hv0n)).2 hv0n
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hc0
  obtain ⟨L, hL1, hL⟩ := (h1 k f.n 1).clm 0
  let y₀ : G k f.n := g * (jE (glInfiniteComponent g))⁻¹
  have hy₀ : glInfiniteComponent y₀ = 1 := by simp [y₀, ginf_jE_eq_self]
  let ℓ₀ : AdelicBoundedContinuous k f.n →ₗ[ℂ] ℂ :=
    { toFun := fun v => L v y₀
      map_add' := fun v w => by rw [map_add]; rfl
      map_smul' := fun c v => by rw [map_smul]; rfl }
  have hℓ : ∀ v, ℓ₀ v = co (1 : k) 0 v y₀ := fun v => congrFun (hL v) y₀
  have hb : ∀ v, ‖ℓ₀ v‖ ≤ ‖v‖ := fun v =>
    ((L v).norm_coe_le_norm y₀).trans ((L.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hL1))
  have hrt : ∀ (v : AdelicBoundedContinuous k f.n) y, ℓ₀ (RankinSelbergDefinitions.RightTranslationOperator₂ y v) = co (1 : k) 0 v (y₀ * y) := fun v y => by
    rw [hℓ]; exact (h1 k f.n 1).rt 0 v y y₀
  refine ⟨y₀, ℓ₀, hy₀, hℓ, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, 1, fun v _ B hB => ?_⟩
    rw [one_mul]
    have hB' : ∀ g, ‖v g‖ ≤ B := fun g => hB [] (by simp) g
    exact (hb v).trans ((BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (hB' 1))).2 hB')
  · let v1 := RankinSelbergDefinitions.RightTranslationOperator₂ (jE (glInfiniteComponent g)) v0
    have hv1 : v1 ∈ 𝒰 := (hCS.2 v0 hv0).2.2.2 _
    have hn : ℓ₀ v1 ≠ 0 := by
      rw [hrt]; simpa [y₀] using hg
    obtain ⟨β, hβ, hβ'⟩ := hA k 𝕜 μ ι A f M 𝒰 hμ hCS v1 hv1 (‖ℓ₀ v1‖ / 2) (by positivity)
    obtain ⟨v', hv', he, hsm, -⟩ := hS k 𝕜 μ ι A f M 𝒰 hμ hCS β hβ v1 hv1
    refine ⟨v', (hV v').2 ⟨hv', hsm⟩, fun h0 => ?_⟩
    have h3 : ‖v' - v1‖ ≤ ‖ℓ₀ v1‖ / 2 := (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => by
      have := hβ' x
      rw [← he] at this
      exact this
    have h5 := (hb (v' - v1)).trans h3
    rw [map_sub, h0, zero_sub, norm_neg] at h5
    have : 0 < ‖ℓ₀ v1‖ := norm_pos_iff.2 hn
    linarith
  · intro i hi; simp at hi
  · intro i _ v hv y hy
    have hvU := ((hV v).1 hv).1
    change ℓ₀ (RankinSelbergDefinitions.RightTranslationOperator₂ (jA A i y) v) = _
    rw [hrt, hℓ, show y₀ * jA A i y = jA A i y * y₀ from mul_infGroupEmbedding_comm hy₀ _,
      ((h2 k f.n 1 v (cu v hvU).1 0).2.1 _ y₀ (embedding_mem_subgroup_one_of_unipotent A i hy)), psi_superdiagonal_placeEmbedding]
  · intro v _ h
    have := h 1
    rwa [map_one, show RankinSelbergDefinitions.RightTranslationOperator₂ (1 : G k f.n) v = v from by ext x; simp [RankinSelbergDefinitions.RightTranslationOperator₂]] at this

end GeneralLinearForms.Proofs₂.WhittakerNonvanishing₂
