import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.IdeleClassTwists
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TestFunctionTransforms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaTwistedExponents
open GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.IwahoriForms GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays

theorem exUnif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  exact ⟨Units.mk0 _ h0, h1⟩

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → IwahoriForms.HeckeCharacterAlmostUnramified → LocalZetaFunction.SatakeParametersUnique → TwistedOrderUnderTwist := by
  intro _ _ _ _ hsatU k _ _ _ v ϖ t c c' θ η ξ o hθ hcu hT hO
  obtain ⟨θ₂, f₂, hθ₂, hcu₂, hT₂, hG⟩ := hO
  have n0 : ∀ z, θ z ≠ 0 := fun z h => by
    have := hθ.abs z; rw [h, norm_zero] at this; exact zero_ne_one this
  let θ' : (Ad k)ˣ →* ℂ :=
    { toFun := fun z => θ₂ z * (θ z)⁻¹
      map_one' := by simp
      map_mul' := fun x y => by rw [map_mul, map_mul, mul_inv]; ring }
  have hθ' : IsChar θ' := ⟨hθ₂.cont.mul (hθ.cont.inv₀ n0), fun z => by
    show ‖θ₂ z * (θ z)⁻¹‖ = 1
    rw [norm_mul, norm_inv, hθ₂.abs, hθ.abs]; simp, fun x => by
    show θ₂ _ * (θ _)⁻¹ = 1
    rw [hθ₂.triv, hθ.triv]; simp⟩
  refine ⟨θ', f₂, hθ', fun x => ?_, ?_, hG⟩
  · show cu θ₂ v x * (cu θ v x)⁻¹ = _
    rw [hcu₂, hcu]
    have e : (η * ξ).1 x = η.1 x * ξ.1 x := rfl
    rw [e]
    push_cast
    have h1 : ((η.1 x : ℂˣ) : ℂ) ≠ 0 := (η.1 x).ne_zero
    have h2 : ((ξ.1 x : ℂˣ) : ℂ) ≠ 0 := (ξ.1 x).ne_zero
    field_simp
  · filter_upwards [hT, hT₂] with u h1 h2
    obtain ⟨a, e, ha, he, hc'⟩ := h1
    obtain ⟨a₂, e₂, ha₂, he₂, hf₂⟩ := h2
    have ea : a₂ = a := hsatU k u c.n c.φ a₂ a c.cusp.ne ha₂ ha
    subst ea
    obtain ⟨ϖu, hϖu⟩ := exUnif u
    have he0 : e ≠ 0 := fun h => by
      have := he ϖu 1 hϖu
      rw [zpow_one, h] at this
      exact n0 _ this
    refine ⟨a₂.map (· * e), e₂ / e, hc', fun τ j hτ => ?_, ?_⟩
    · show θ₂ _ * (θ _)⁻¹ = _
      rw [he₂ τ j hτ, he τ j hτ, div_zpow, div_eq_mul_inv]
    · rw [Multiset.map_map]
      have : ((fun x : ℂ => x * (e₂ / e)) ∘ fun x : ℂ => x * e) = fun x => x * e₂ := funext fun x => by
        simp only [Function.comp]; field_simp
      rw [this]; exact hf₂

end GeneralLinearForms.Proofs₂.GammaTwistedExponents
