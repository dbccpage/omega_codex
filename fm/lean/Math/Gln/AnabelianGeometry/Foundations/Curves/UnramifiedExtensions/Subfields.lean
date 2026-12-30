import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.FiniteExtensionFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.TrivialInertiaCriterion
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.InertiaRestriction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

namespace PadicSections
namespace G

open PadicSections.H PadicSections.B

theorem valuation_comap_le_iff₅ {E M : Type} [Field E] [Field M] (f : E →+* M) (Q : ValuationSubring M)
    (x y : E) : (Q.comap f).valuation x ≤ (Q.comap f).valuation y ↔
      Q.valuation (f x) ≤ Q.valuation (f y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨f a, a.2⟩, by rw [← ha, map_mul]⟩
  · rintro ⟨b, hb⟩
    by_cases hy : y = 0
    · have hx : f x = 0 := by rw [← hb, hy, map_zero, mul_zero]
      have hx0 : x = 0 := (map_eq_zero_iff f f.injective).1 hx
      exact ⟨0, by rw [hx0, hy]; simp⟩
    · have hfy : f y ≠ 0 := (map_ne_zero_iff f f.injective).2 hy
      refine ⟨⟨x / y, ?_⟩, div_mul_cancel₀ x hy⟩
      change f (x / y) ∈ Q
      rw [map_div₀, ← hb, mul_div_cancel_right₀ _ hfy]
      exact b.2

theorem valuation_comap_lt_one_iff₁₇ {E M : Type} [Field E] [Field M] (f : E →+* M) (Q : ValuationSubring M)
    (x : E) : (Q.comap f).valuation x < 1 ↔ Q.valuation (f x) < 1 := by
  rw [← not_le, ← not_le, ← map_one (Q.comap f).valuation, ← map_one Q.valuation, ← map_one f,
    valuation_comap_le_iff₅]

section

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem unramifiedOff_and_parameterOff_of_le [IsAlgClosed k] (hF : IsFunField k L) (S : Set (HPlace k L))
    (E M : IntermediateField L A) (h : E ≤ M) [FiniteDimensional L M] [IsGalois L M]
    (hU : twUnramOff k L A S M) (hP : twParamOff k L A S M) :
    twUnramOff k L A S E ∧ twParamOff k L A S E := by
  letI : Algebra E M := (IntermediateField.inclusion h).toAlgebra
  haveI : IsScalarTower L E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra k E := ((algebraMap L E).comp (algebraMap k L)).toAlgebra
  letI : Algebra k M := ((algebraMap L M).comp (algebraMap k L)).toAlgebra
  haveI : IsScalarTower k L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower k L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower k E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional E M := FiniteDimensional.right L E M
  haveI : FiniteDimensional L E := FiniteDimensional.left L E M
  haveI : IsGalois E M := IsGalois.tower_top_of_isGalois L E M
  haveI : Algebra.IsIntegral E M := Algebra.IsIntegral.of_finite E M
  have above : ∀ (W : ValuationSubring E) (hW : W ≠ ⊤)
      (hk : ∀ c : k, algebraMap L E (algebraMap k L c) ∈ W), ¬ twOverSet k L S E W →
      ∃ Q : HPlace k M, Q.1.comap (algebraMap E M) = W ∧ ¬ twOverSet k L S M Q.1 ∧
        Q.1.comap (algebraMap L M) = W.comap (algebraMap L E) := by
    intro W hW hk hS
    obtain ⟨Q, hQ⟩ := LNormA_exists_above (K := k) (F' := E) (F := M) ⟨W, hk, hW⟩
    have hQW : Q.1.comap (algebraMap E M) = W := congrArg Subtype.val hQ
    have hc : Q.1.comap (algebraMap L M) = W.comap (algebraMap L E) := by
      rw [← hQW]; ext a; exact Iff.rfl
    refine ⟨Q, hQW, ?_, hc⟩
    rintro ⟨V, hV, hVe⟩
    exact hS ⟨V, hV, hc ▸ hVe⟩
  refine ⟨?_, ?_⟩
  · intro W hW hk hS
    obtain ⟨Q, hQW, hQS, hc⟩ := above W hW hk hS
    ext σ
    rw [Set.mem_singleton_iff]
    refine ⟨fun hσ => ?_, fun h1 => h1 ▸ ⟨fun _ => Iff.rfl, fun a _ => by simp⟩⟩
    set τ : M ≃ₐ[L] M := σ.liftNormal M with hτ_def
    have hτ : ∀ x : E, τ (algebraMap E M x) = algebraMap E M (σ x) := fun x =>
      AlgEquiv.liftNormal_commutes σ M x
    have hτs : ∀ x : E, τ.symm (algebraMap E M x) = algebraMap E M (σ.symm x) := fun x =>
      (AlgEquiv.symm_apply_eq τ).2 (by rw [hτ, AlgEquiv.apply_symm_apply])
    have hσs : ∀ a : E, σ.symm a ∈ W ↔ a ∈ W := fun a => by
      have := hσ.1 (σ.symm a)
      rwa [AlgEquiv.apply_symm_apply, Iff.comm] at this
    set Q₂ := placeTranslateByAlgEquiv Q τ with hQ₂
    have hres : LNormA_res (F' := E) Q = LNormA_res (F' := E) Q₂ := by
      apply Subtype.ext
      ext a
      change algebraMap E M a ∈ Q.1 ↔ algebraMap E M a ∈ Q₂.1
      rw [mem_placeMapAlgEquiv_iff, hτs]
      change a ∈ Q.1.comap (algebraMap E M) ↔ σ.symm a ∈ Q.1.comap (algebraMap E M)
      rw [hQW, hσs]
    obtain ⟨ρ, hρ⟩ := galois_transitive_on_places_of_isFunField (isFunField_of_finiteDimensional₃ hF) Q Q₂ hres
    set g : M ≃ₐ[L] M := τ.trans (ρ.symm.restrictScalars L) with hg_def
    have hgapp : ∀ b, g b = ρ.symm (τ b) := fun b => rfl
    have hgQ : ∀ b, g b ∈ Q.1 ↔ b ∈ Q.1 := by
      intro b
      rw [hgapp, ← hρ, mem_placeMapAlgEquiv_iff, AlgEquiv.symm_apply_apply]
    have hgI : g ∈ galoisInertiaSet L M Q.1 := mem_galoisInertiaSet_of_stabilizes₂ (trdeg_le_one_of_isAlgebraic hF) Q g hgQ
    rw [hU Q.1 Q.2.2 (fun c => Q.2.1 c) hQS, Set.mem_singleton_iff] at hgI
    ext a
    have e1 : g (algebraMap E M a) = algebraMap E M (σ a) := by
      rw [hgapp, hτ]; exact AlgEquiv.commutes ρ.symm (σ a)
    rw [hgI, AlgEquiv.one_apply] at e1
    rw [AlgEquiv.one_apply]
    exact congrArg Subtype.val ((algebraMap E M).injective e1.symm)
  · intro W hW hk hS V hV t ht
    obtain ⟨Q, hQW, hQS, hc⟩ := above W hW hk hS
    obtain ⟨h1, h2⟩ := hP Q.1 Q.2.2 (fun c => Q.2.1 c) hQS V (hc.trans hV) t ht
    have ea : algebraMap E M (algebraMap L E t) = algebraMap L M t :=
      (IsScalarTower.algebraMap_apply L E M t).symm
    subst hQW
    refine ⟨?_, fun a ha => ?_⟩
    · rw [valuation_comap_lt_one_iff₁₇, ea]; exact h1
    · rw [valuation_comap_le_iff₅, ea]
      exact h2 _ ((valuation_comap_lt_one_iff₁₇ _ _ a).1 ha)

end

end G
end PadicSections
