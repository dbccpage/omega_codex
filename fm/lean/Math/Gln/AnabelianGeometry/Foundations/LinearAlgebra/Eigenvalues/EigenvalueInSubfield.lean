import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.TranslationLinearMap

noncomputable section

namespace PadicSections.G.EigenvectorScalar

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.Lemmas₅ PadicSections.G.TranslationLinearMap

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
  (L : IntermediateField K Ω)

theorem lsmul_eq (c : L) (f : T.M → Ω) : c • f = (c : Ω) • f := by
  funext X
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Algebra.smul_def]
  rfl

theorem scal_of_rel [IsAlgClosed L] (V : Submodule L (T.M → Ω)) [FiniteDimensional L V] (hV : V ≠ ⊥)
    (Ψ₁ Ψ₂ : (T.M → Ω) →ₗ[L] (T.M → Ω)) (h₁ : ∀ v ∈ V, Ψ₁ v ∈ V) (h₂ : ∀ v ∈ V, Ψ₂ v ∈ V)
    (hinj : ∀ v, Ψ₂ v = 0 → v = 0) (c : Ω) (hc : ∀ v ∈ V, Ψ₁ v = c • Ψ₂ v) : c ∈ L := by
  have hinj' : Function.Injective (Ψ₂.restrict h₂) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply Subtype.ext
    exact hinj v (congrArg Subtype.val hv)
  have hsurj := LinearMap.injective_iff_surjective.1 hinj'
  refine scal_mem L V hV c fun w hw => ?_
  obtain ⟨v, hv⟩ := hsurj ⟨w, hw⟩
  have hv' : Ψ₂ v = w := congrArg Subtype.val hv
  rw [← hv', ← hc v v.2]
  exact h₁ v v.2

theorem eig_mem [IsAlgClosed L] (V : Submodule L (T.M → Ω)) [FiniteDimensional L V]
    (Ψ : (T.M → Ω) →ₗ[L] (T.M → Ω)) (hΨ : ∀ v ∈ V, Ψ v ∈ V)
    (hsm : ∀ (c : Ω) v, Ψ (c • v) = c • Ψ v) {g : T.M → Ω} (hg : g ∈ V) (hg0 : g ≠ 0) {μ : Ω}
    (hμ : Ψ g = μ • g) : μ ∈ L := by
  let U : Submodule L (T.M → Ω) :=
    { carrier := {v | v ∈ V ∧ Ψ v = μ • v}
      add_mem' := fun {a b} ha hb => ⟨V.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, smul_add]⟩
      zero_mem' := ⟨V.zero_mem, by rw [map_zero, smul_zero]⟩
      smul_mem' := fun c a ha => ⟨V.smul_mem c ha.1, by
        rw [map_smul, ha.2, lsmul_eq, lsmul_eq, smul_comm]⟩ }
  have hUV : U ≤ V := fun v hv => hv.1
  haveI : FiniteDimensional L U := Submodule.finiteDimensional_of_le hUV
  have hU : U ≠ ⊥ := by
    intro h0
    have : g ∈ U := ⟨hg, hμ⟩
    rw [h0, Submodule.mem_bot] at this
    exact hg0 this
  refine scal_mem L U hU μ fun v hv => ⟨?_, ?_⟩
  · rw [← hv.2]; exact hΨ v hv.1
  · rw [hsm, hv.2]

end PadicSections.G.EigenvectorScalar

end
