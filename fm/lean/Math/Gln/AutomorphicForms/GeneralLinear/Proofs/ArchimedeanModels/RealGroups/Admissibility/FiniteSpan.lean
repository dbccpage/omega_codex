import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.InvariantBumps
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.Measurability

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealGroupAdmissibility
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open Polynomial

theorem pick {X Y : Type} (P : X → Prop) (J : X → Y) (Gs : Set (X → ℂ)) (𝒯 : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ 𝒯]
    (h : ∀ w ∈ Gs, ∃ θ ∈ 𝒯, ∀ o, P o → w o = θ (J o)) :
    ∃ 𝒮 : Submodule ℂ (X → ℂ), 𝒮 ≤ Submodule.span ℂ Gs ∧ FiniteDimensional ℂ 𝒮 ∧ ∀ w ∈ Submodule.span ℂ Gs, ∃ θ ∈ 𝒮, ∀ o, P o → θ o = w o := by
  let ρ : (X → ℂ) →ₗ[ℂ] ({o // P o} → ℂ) := LinearMap.funLeft ℂ ℂ Subtype.val
  let ρ' : (Y → ℂ) →ₗ[ℂ] ({o // P o} → ℂ) := LinearMap.funLeft ℂ ℂ (fun o => J o.val)
  have hle : (Submodule.span ℂ Gs).map ρ ≤ 𝒯.map ρ' := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨θ, hθ, e⟩ := h w hw
    exact ⟨θ, hθ, funext fun o => (e o.val o.property).symm⟩
  have hfd : FiniteDimensional ℂ ((Submodule.span ℂ Gs).map ρ) := Submodule.finiteDimensional_of_le hle
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional _).2 hfd
  have hx : ∀ y : s, ∃ w ∈ Submodule.span ℂ Gs, ρ w = y.val := fun y => by
    have : y.val ∈ (Submodule.span ℂ Gs).map ρ := hs ▸ Submodule.subset_span y.property
    exact this
  choose c hc1 hc2 using hx
  refine ⟨Submodule.span ℂ (Set.range c), ?_, FiniteDimensional.span_of_finite ℂ (Set.finite_range c), ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨y, rfl⟩; exact hc1 y
  · intro w hw
    have h1 : (Submodule.span ℂ Gs).map ρ ≤ (Submodule.span ℂ (Set.range c)).map ρ := by
      rw [← hs, Submodule.span_le]
      intro y hy
      exact ⟨c ⟨y, hy⟩, Submodule.subset_span ⟨_, rfl⟩, hc2 _⟩
    obtain ⟨θ, hθ, e⟩ := h1 ⟨w, hw, rfl⟩
    exact ⟨θ, hθ, fun o ho => congrFun e ⟨o, ho⟩⟩

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H]

section
variable [MeasurableSpace 𝕜] (μ : Measure 𝕜) (j : GL (Fin n) 𝕜 →* H)

theorem Rb_mul_eq_Rb_id (F : GL (Fin n) 𝕜 → ℂ) (h : H → ℂ) (g : H) (y : GL (Fin n) 𝕜) :
    Rb μ j F h (g * j y) = Rb μ (MonoidHom.id _) F (fun x => h (g * j x)) y := by
  simp only [GeneralLinearForms.ArchimedeanModels.Rb, MonoidHom.id_apply, map_mul, mul_assoc]

theorem iterate_Rb_mul_eq_iterate_Rb_id (F : GL (Fin n) 𝕜 → ℂ) (h : H → ℂ) (g : H) (m : ℕ) : ∀ y : GL (Fin n) 𝕜,
    ((Rb μ j F)^[m] h) (g * j y) = ((Rb μ (MonoidHom.id _) F)^[m] (fun x => h (g * j x))) y := by
  induction m with
  | zero => intro y; rfl
  | succ m ih =>
    intro y
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Rb_mul_eq_Rb_id]
    congr 1
    funext x; exact ih x

theorem qR_tr (q : ℂ[X]) (F : GL (Fin n) 𝕜 → ℂ) (h : H → ℂ) (g : H) (y : GL (Fin n) 𝕜) :
    qR μ j q F h (g * j y) = qR μ (MonoidHom.id _) q F (fun x => h (g * j x)) y := by
  simp only [qR, iterate_Rb_mul_eq_iterate_Rb_id]

theorem rightConvolution_zero (F : GL (Fin n) 𝕜 → ℂ) (g : H) : Rb μ j F (fun _ => 0) g = 0 := by
  have : (fun x : GL (Fin n) 𝕜 => F x * (0 : ℂ)) = fun _ => 0 := by funext x; simp
  simp only [GeneralLinearForms.ArchimedeanModels.Rb, this, GeneralLinearIntegral]
  have e : ∀ x : Mx n 𝕜, ex0 (fun _ : GL (Fin n) 𝕜 => (0 : ℂ)) x = 0 := fun x => by unfold ex0; split_ifs <;> rfl
  simp [e]
end

theorem isUnitary_one_generalLinearGroup : IsUnitaryGL (1 : GL (Fin n) 𝕜) := by simp [IsUnitaryGL]

end GeneralLinearForms.Proofs₂.RealGroupAdmissibility
