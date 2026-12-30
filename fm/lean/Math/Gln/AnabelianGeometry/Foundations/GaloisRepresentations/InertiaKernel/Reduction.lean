import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.InertiaKernel.Statement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G

open B CurveTraceFormula GeometricTowerFields FunctionFieldLFunctionRoots

theorem normalizedRepTrivialOverTower_of (hG : CongruenceSubgroupPowIndex) (hL : InertiaLiftsToClosure) (hI : NormalizedRepTrivialOnInertia) : NormalizedRepTrivialOverTower := by
  intro l p _ hp hlp ka K _ _ _ _ _ hfun E _ _ _ _ _ j W hW s hsc hs2 hs1 f L' _ hkL hFL hstab σ hσ
  have : ExpChar ka p := ExpChar.prime hp
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap ka K).injective p
  have : ExpChar L' p := expChar_of_injective_algebraMap (algebraMap K L').injective p
  have : ExpChar (HE.Cl K) p :=
    expChar_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have : Algebra.IsAlgebraic L' (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) L'
  have hσL : ∀ x : L', σ (algebraMap L' (HE.Cl K) x) = algebraMap L' (HE.Cl K) x := fun x => by
    have h := hσ (algebraMap L' (twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')) x)
    exact h
  let σL : HE.Cl K ≃ₐ[L'] HE.Cl K := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) hσL
  have hres : AlgEquiv.restrictScalars K σL = σ := by ext; rfl
  have key : ∀ c : ℕ, ∀ i k, ‖(normalizedRepMatrix j W s σ - 1) i k‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ (c + 2) := by
    intro c
    obtain ⟨N, hN, ⟨T, hTf, hT⟩, hfin, ⟨a, ha⟩, h1N, hNint⟩ := hG l K E j W hW s hsc hs2 hs1 L' c
    haveI := hN
    let F := FixedFieldOpenNormal.SeparableFixedField₃ N
    haveI : FiniteDimensional L' F := FixedFieldOpenNormal.finiteDimensional_EN_of_finite p N T hTf hT
    haveI : IsGalois L' F := FixedFieldOpenNormal.isGalois_EN_of_normal_subgroup N
    haveI : Normal L' F := FixedFieldOpenNormal.normal_EN_of_normal_subgroup N
    have hfix : ∀ g : HE.Cl K ≃ₐ[L'] HE.Cl K, (∀ x ∈ F, g x = x) → g ∈ N :=
      FixedFieldOpenNormal.mem_of_fixes_EN p N T hTf hT
    let φ : (HE.Cl K ≃ₐ[L'] HE.Cl K) →* (F ≃ₐ[L'] F) := AlgEquiv.restrictNormalHom F
    have hφs : Function.Surjective φ := AlgEquiv.restrictNormalHom_surjective (HE.Cl K)
    have hφ : ∀ (g : HE.Cl K ≃ₐ[L'] HE.Cl K) (y : F), ((φ g y : F) : HE.Cl K) = g y :=
      fun g y => AlgEquiv.restrictNormal_commutes g F y
    have hk : φ.ker = N := by
      ext g
      rw [MonoidHom.mem_ker]
      constructor
      · intro h
        apply hfix
        intro x hx
        have := hφ g ⟨x, hx⟩
        rw [h] at this
        exact this.symm
      · intro hg
        apply AlgEquiv.ext
        intro y
        apply Subtype.ext
        rw [hφ]
        exact (FixedFieldOpenNormal.mem_EN_iff_isSeparable_and_fixed.mp y.2).2 g hg
    have hdeg : ∃ a : ℕ, Module.finrank L' F = l ^ a := by
      refine ⟨a, ?_⟩
      rw [← IsGalois.card_aut_eq_finrank, ← ha,
        ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφs).toEquiv, hk]
    have hun : twUnramOff (kk p K) L' (HE.Cl K) (PlacesOverFinsetOfPlaces (p := p) f L') F := by
      intro Wv hWv _ _
      ext τ
      rw [Set.mem_singleton_iff]
      constructor
      · intro hτ
        obtain ⟨g, sv, hsW, hgs, hgτ⟩ := hL p hp ka K hfun L' hkL F inferInstance inferInstance
          Wv hWv τ hτ
        have hs : sv ≠ ⊤ := by
          rintro rfl
          apply hWv
          rw [← hsW]
          ext x
          simp
        have hR : normalizedRepMatrix j W s (AlgEquiv.restrictScalars K g) = 1 :=
          hI l K E j W hW s hsc hs2 hs1 sv hs _ hgs
        have hgN : g ∈ N := h1N g hR
        apply AlgEquiv.ext
        intro y
        apply Subtype.ext
        rw [← hgτ y]
        exact (FixedFieldOpenNormal.mem_EN_iff_isSeparable_and_fixed.mp y.2).2 g hgN
      · rintro rfl
        refine ⟨fun a => Iff.rfl, fun a _ => ?_⟩
        simp
    have hFT : F ≤ twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L') := by
      unfold twT
      exact le_iSup_of_le (⟨F, inferInstance, inferInstance, hdeg, hun⟩ :
        {E : IntermediateField L' (HE.Cl K) // FiniteDimensional L' E ∧
          IsGalois L' E ∧ (∃ a : ℕ, Module.finrank L' E = l ^ a) ∧
          twUnramOff (kk p K) L' (HE.Cl K) (PlacesOverFinsetOfPlaces (p := p) f L') E}) le_rfl
    have hσN : σL ∈ N := hfix σL (fun x hx => hσ ⟨x, hFT hx⟩)
    have := hNint σL hσN
    rw [hres] at this
    exact this
  ext i k
  have := eq_zero_of_forall_norm_le_norm_prime_pow _ (fun c => key c i k)
  rw [Matrix.sub_apply, sub_eq_zero] at this
  exact this

end G
end PadicSections
