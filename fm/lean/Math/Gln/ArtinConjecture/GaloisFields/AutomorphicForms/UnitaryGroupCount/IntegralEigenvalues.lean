import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.PadicForms
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Matrix Classical
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
noncomputable section
namespace ArtinGaloisProofs.UnitaryCountDimensionReduction

section pf
variable {p : ℕ} [Fact p.Prime] {G Γ₁ : Type} [Group G] [Group Γ₁] {κ : Type} [Fintype κ] [DecidableEq κ]
  (j : Γ₁ →* G) (Δ U' : Subgroup G) (τ : G →* Matrix κ κ (Ql p)) (V : Subgroup Γ₁) (χ : Γ₁ → Ql p)

def PFs : Submodule (Ql p) (G → κ → Ql p) where
  carrier := PadicFormsOfLevel j Δ U' τ V χ
  add_mem' {f g} hf hg := ⟨fun δ hδ x => by simp [hf.1 δ hδ x, hg.1 δ hδ x], fun u hu u' hu' x => by
    rw [Pi.add_apply, Pi.add_apply, Matrix.mulVec_add, hf.2 u hu u' hu' x, hg.2 u hu u' hu' x, smul_add]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩
  smul_mem' c f hf := ⟨fun δ hδ x => by simp [hf.1 δ hδ x], fun u hu u' hu' x => by
    rw [Pi.smul_apply, Pi.smul_apply, Matrix.mulVec_smul, hf.2 u hu u' hu' x, smul_comm]⟩

theorem mem_padicFormsSubmodule (f : G → κ → Ql p) : f ∈ PFs j Δ U' τ V χ ↔ f ∈ PadicFormsOfLevel j Δ U' τ V χ := Iff.rfl

def OgL (J : Finset G) (s : Ql p) : Module.End (Ql p) (G → κ → Ql p) where
  toFun := Og τ J s
  map_add' f g := by funext x; simp [Og, Matrix.mulVec_add, Finset.sum_add_distrib]
  map_smul' c f := by funext x; simp [Og, Matrix.mulVec_smul, Finset.smul_sum]

theorem OgL_apply (J : Finset G) (s : Ql p) (f : G → κ → Ql p) : OgL τ J s f = Og τ J s f := rfl

theorem finiteDimensional_padicFormsSubmodule (R : Finset G) (hR : ∀ x, ∃ δ ∈ Δ, ∃ r ∈ R, ∃ u ∈ V, ∃ u' ∈ U', x = δ * r * (j u * u')) :
    FiniteDimensional (Ql p) (PFs j Δ U' τ V χ) := by
  let ev : PFs j Δ U' τ V χ →ₗ[Ql p] (R → κ → Ql p) :=
    { toFun := fun f r => (f : G → κ → Ql p) r
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    have h0 : ∀ r ∈ R, (f : G → κ → Ql p) r = 0 := fun r hr => congrFun (LinearMap.mem_ker.1 hf) ⟨r, hr⟩
    ext x
    obtain ⟨δ, hδ, r, hr, u, hu, u', hu', rfl⟩ := hR x
    have e1 := f.2.2 u hu u' hu' r
    rw [h0 r hr, smul_zero] at e1
    have e2 : (f : G → κ → Ql p) (r * (j u * u')) = 0 := by
      have := congrArg (τ (j u * u')⁻¹ *ᵥ ·) e1
      simpa [Matrix.mulVec_mulVec, ← map_mul] using this
    rw [mul_assoc, f.2.1 δ hδ, e2]; rfl
  exact Module.Finite.of_injective ev hinj

theorem mulVec_norm_le {A : Matrix κ κ (Ql p)} (hA : ∀ r c, ‖A r c‖ ≤ 1) (v : κ → Ql p) : ‖A *ᵥ v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun r => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg v) fun c _ => ?_
  rw [norm_mul]
  calc ‖A r c‖ * ‖v c‖ ≤ 1 * ‖v‖ := mul_le_mul (hA r c) (norm_le_pi_norm v c) (norm_nonneg _) zero_le_one
    _ = ‖v‖ := one_mul _

theorem eig_int (R : Finset G) (hR : ∀ x, ∃ δ ∈ Δ, ∃ r ∈ R, ∃ u ∈ V, ∃ u' ∈ U', x = δ * r * (j u * u'))
    (hτ : ∀ u ∈ V, ∀ u' ∈ U', ∀ r c, ‖τ (j u * u')⁻¹ r c‖ ≤ 1) (J : Finset G) (s : Ql p)
    (hcf : ∀ g ∈ J, ∀ r c, ‖(s • τ g) r c‖ ≤ 1) (f₀ : G → κ → Ql p) (hf₀ : f₀ ∈ PadicFormsOfLevel j Δ U' τ V 1) (h0 : f₀ ≠ 0)
    (c₀ : Ql p) (hc : Og τ J s f₀ = c₀ • f₀) : ‖c₀‖ ≤ 1 := by
  have hb : ∀ x, ∃ r ∈ R, ‖f₀ x‖ ≤ ‖f₀ r‖ := by
    intro x
    obtain ⟨δ, hδ, r, hr, u, hu, u', hu', rfl⟩ := hR x
    refine ⟨r, hr, ?_⟩
    rw [mul_assoc, hf₀.1 δ hδ]
    have e := hf₀.2 u hu u' hu' r
    rw [Pi.one_apply, one_smul] at e
    have e2 : f₀ (r * (j u * u')) = τ (j u * u')⁻¹ *ᵥ f₀ r := by
      rw [← e, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    rw [e2]; exact mulVec_norm_le (hτ u hu u' hu') _
  obtain ⟨x₁, hx₁⟩ : ∃ x, f₀ x ≠ 0 := by
    by_contra hc'; push_neg at hc'; exact h0 (funext hc')
  have hRne : R.Nonempty := by obtain ⟨r, hr, -⟩ := hb x₁; exact ⟨r, hr⟩
  obtain ⟨r₀, hr₀, hmax⟩ := R.exists_max_image (fun r => ‖f₀ r‖) hRne
  have hall : ∀ x, ‖f₀ x‖ ≤ ‖f₀ r₀‖ := fun x => by
    obtain ⟨r, hr, h⟩ := hb x; exact h.trans (hmax r hr)
  have hpos : 0 < ‖f₀ r₀‖ := (norm_pos_iff.2 hx₁).trans_le (hall x₁)
  have h1 : ‖c₀ • f₀ r₀‖ ≤ ‖f₀ r₀‖ := by
    have := congrFun hc r₀
    rw [Pi.smul_apply] at this
    rw [← this]
    simp only [Og]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun g hg =>
      (mulVec_norm_le (hcf g hg) _).trans (hall _)
  rw [norm_smul] at h1
  exact le_of_mul_le_mul_right (by simpa using h1) hpos
end pf

end ArtinGaloisProofs.UnitaryCountDimensionReduction
