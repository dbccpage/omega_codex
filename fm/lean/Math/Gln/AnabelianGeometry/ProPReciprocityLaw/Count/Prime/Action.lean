import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.Products

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Prime
open Filter Matrix Forms.Siegel Forms.Siegel.Galois

open AbelianUniformBounds (ProfiniteIntegerRing)

theorem eventually_apply_eq {z : ℂ} (h : IsAlgebraic ℚ z) : ∀ᶠ σ : ℂ ≃+* ℂ in numberGalois, σ z = z :=
  mem_iInf_of_mem z (mem_iInf_of_mem h (mem_principal_self _))

theorem eventually_iff_numberField {P : (ℂ ≃+* ℂ) → Prop} : (∀ᶠ σ in numberGalois, P σ) ↔
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → P σ := by
  refine ⟨fun h => ?_, fun ⟨K, _, h⟩ => ?_⟩
  · obtain ⟨T, hT, alg, h⟩ := mem_biInf_principal.1 h
    have := hT.to_subtype
    exact ⟨.adjoin ℚ T, IntermediateField.finiteDimensional_adjoin fun z hz => IsAlgebraic.isIntegral (alg z hz),
      fun σ hσ => h (Set.mem_iInter₂.2 fun z hz => hσ z (IntermediateField.subset_adjoin _ _ hz))⟩
  · let b := Module.finBasis ℚ K
    refine (eventually_all.2 fun i => eventually_apply_eq ((IsAlgebraic.of_finite ℚ (b i)).algHom K.val)).mono
      fun σ hσ => h σ fun z hz => ?_
    exact LinearMap.congr_fun (b.ext (f₁ := (σ.toRingHom.toRatAlgHom.comp K.val).toLinearMap)
      (f₂ := K.val.toLinearMap) hσ) ⟨z, hz⟩

theorem apply_one_of_eventually {P : (ℂ ≃+* ℂ) → Prop} (h : ∀ᶠ σ in numberGalois, P σ) : P 1 :=
  (eventually_iff_numberField.1 h).elim fun _ h => h.2 1 fun _ _ => rfl

theorem tendsto_conj (τ : ℂ ≃+* ℂ) : Tendsto (τ⁻¹ * · * τ) numberGalois numberGalois :=
  tendsto_iInf.2 fun _ => tendsto_iInf.2 fun h => tendsto_principal.2 <|
    (eventually_apply_eq (IsAlgebraic.algHom τ.toRingHom.toRatAlgHom h)).mono fun _ => τ.symm_apply_eq.2

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

def IsAction (Ω : Matrix n n ℂ) (ρ : (ℂ ≃+* ℂ) → Matrix (n ⊕ n) (n ⊕ n) ProfiniteIntegerRing) : Prop :=
  ∀ᶠ σ in numberGalois, IsConjugate σ Ω Ω (ρ σ) ∧ Congr 32 (ρ σ) 1

variable {Ω : Matrix n n ℂ} {ρ : (ℂ ≃+* ℂ) → Matrix (n ⊕ n) (n ⊕ n) ProfiniteIntegerRing}

theorem exists_isAction_of_moduli (hΩ : Ω ∈ upperHalfSpace n) (h : ∀ t, IsModulus Ω t → IsAlgebraic ℚ t) :
    ∃ ρ, IsAction Ω ρ :=
  have : numberGalois.NeBot := neBot_of_le (f := pure 1) fun _ => apply_one_of_eventually
  let ⟨_, hT, hm, hu⟩ := exists_moduli hΩ (q := 32) (by simp)
  ((hT.eventually_all.2 fun t ht => eventually_apply_eq (h t (hm t ht))).mono hu).choice

namespace IsAction

theorem reindex (h : IsAction Ω ρ) (f : n ≃ n') :
    IsAction (reindex f f Ω) fun σ => reindex (f.sumCongr f) (f.sumCongr f) (ρ σ) :=
  h.mono fun _ h => ⟨h.1.reindex f, h.2.reindex _⟩

theorem sum (h : IsAction Ω ρ) {Ω' : Matrix n' n' ℂ} {ρ'} (h' : IsAction Ω' ρ') :
    IsAction (fromBlocks Ω 0 0 Ω') fun σ => sumMatrix (ρ σ) (ρ' σ) := by
  filter_upwards [h, h'] with σ h h'
  refine ⟨h.1.sum h'.1, .reindex _ ?_⟩
  rw [← fromBlocks_one]
  rintro (i | i) (j | j)
  exacts [h.2 i j, by simp, by simp, h'.2 i j]

theorem conj (h : IsAction Ω ρ) {τ Ω' v w} (hw : IsConjugate τ Ω Ω' w) (hv : IsConjugate τ⁻¹ Ω' Ω v)
    (inv : w * v = 1) : IsAction Ω' fun σ => w * ρ (τ⁻¹ * σ * τ) * v :=
  ((tendsto_conj τ).eventually h).mono fun σ h =>
    ⟨by simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using (hw.mul h.1).mul hv,
      by simpa only [mul_one, inv] using ((Congr.refl w).mul h.2).mul (.refl v)⟩

end IsAction

end MainClauses.AnabelianReciprocity.ProP.Count.Prime
