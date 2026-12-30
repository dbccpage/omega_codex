import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.Statements.GenusZeroDecomposition

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

open B HR

section
variable {k' : Type} [Field k'] (l : ℕ) {n : ℕ} (a : Fin n → Option k')

theorem ratFunc_ringHom_ext₃ {R : Type} [CommRing R] (f₁ f₂ : RatFunc k' →+* R)
    (hX : f₁ RatFunc.X = f₂ RatFunc.X)
    (hC : ∀ c : k', f₁ (algebraMap k' (RatFunc k') c) = f₂ (algebraMap k' (RatFunc k') c)) :
    f₁ = f₂ := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k'))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [show algebraMap (Polynomial k') (RatFunc k') (Polynomial.C c) =
      algebraMap k' (RatFunc k') c from by rw [RatFunc.algebraMap_C]; rfl]
    exact hC c
  · simp only [RingHom.coe_comp, Function.comp_apply, RatFunc.algebraMap_X]
    exact hX

theorem map_algebraMap_ratFunc_of_fixes_constants (ψ : MarkedLineTower l a ≃+* MarkedLineTower l a) (ht : FixesLineCoordinate l a ψ)
    (hc : ∀ c : k', ψ (cM l a c) = cM l a c) :
    ∀ r : RatFunc k', ψ (algebraMap (RatFunc k') (MarkedLineTower l a) r) = algebraMap (RatFunc k') (MarkedLineTower l a) r := by
  intro r
  have := ratFunc_ringHom_ext₃ ((ψ : MarkedLineTower l a →+* MarkedLineTower l a).comp (algebraMap (RatFunc k') (MarkedLineTower l a)))
    (algebraMap (RatFunc k') (MarkedLineTower l a)) ht hc
  exact congrArg (fun f => f r) this

def TowerAutToDeckGroup (ψ : MarkedLineTower l a ≃+* MarkedLineTower l a) (ht : FixesLineCoordinate l a ψ)
    (hc : ∀ c : k', ψ (cM l a c) = cM l a c) : MarkedLineGaloisGroup l a :=
  AlgEquiv.ofRingEquiv (f := ψ) (map_algebraMap_ratFunc_of_fixes_constants l a ψ ht hc)

theorem towerAutToDeckGroup_apply (ψ : MarkedLineTower l a ≃+* MarkedLineTower l a) (ht : FixesLineCoordinate l a ψ)
    (hc : ∀ c : k', ψ (cM l a c) = cM l a c) (x : MarkedLineTower l a) :
    TowerAutToDeckGroup l a ψ ht hc x = ψ x := rfl

theorem geometricAut_fix_tM (τ : MarkedLineGaloisGroup l a) : τ (tM l a) = tM l a := τ.commutes _

theorem geometricAut_fix_cM (τ : MarkedLineGaloisGroup l a) (c : k') : τ (cM l a c) = cM l a c := τ.commutes _

def FixesCoordinateKeepsConstants (ψ : MarkedLineTower l a ≃+* MarkedLineTower l a) : Prop :=
  FixesLineCoordinate l a ψ ∧ (∀ c : k', ∃ c', ψ (cM l a c) = cM l a c') ∧
    (∀ c : k', ∃ c', ψ.symm (cM l a c) = cM l a c')

theorem symm_fixes_coordinate (ψ : MarkedLineTower l a ≃+* MarkedLineTower l a) (ht : FixesLineCoordinate l a ψ) :
    ψ.symm (tM l a) = tM l a := by
  conv_lhs => rw [← ht]
  exact ψ.symm_apply_apply _

def DeckGroupConjugate (ψ : MarkedLineTower l a ≃+* MarkedLineTower l a) (hψ : FixesCoordinateKeepsConstants l a ψ) (τ : MarkedLineGaloisGroup l a) : MarkedLineGaloisGroup l a :=
  TowerAutToDeckGroup l a (ψ.symm.trans ((τ : MarkedLineTower l a ≃+* MarkedLineTower l a).trans ψ))
    (by
      show ψ (τ (ψ.symm (tM l a))) = tM l a
      rw [symm_fixes_coordinate l a ψ hψ.1, geometricAut_fix_tM]; exact hψ.1)
    (by
      intro c
      show ψ (τ (ψ.symm (cM l a c))) = cM l a c
      obtain ⟨c', hc'⟩ := hψ.2.2 c
      rw [hc', geometricAut_fix_cM, ← hc']
      exact ψ.apply_symm_apply _)

theorem deckGroupConjugate_apply (ψ : MarkedLineTower l a ≃+* MarkedLineTower l a) (hψ : FixesCoordinateKeepsConstants l a ψ) (τ : MarkedLineGaloisGroup l a)
    (x : MarkedLineTower l a) : DeckGroupConjugate l a ψ hψ τ x = ψ (τ (ψ.symm x)) := rfl

theorem deckGroupConjugate_spec (ψ : MarkedLineTower l a ≃+* MarkedLineTower l a) (hψ : FixesCoordinateKeepsConstants l a ψ) (τ τ' : MarkedLineGaloisGroup l a) :
    (∀ x, τ' (ψ x) = ψ (τ x)) ↔ τ' = DeckGroupConjugate l a ψ hψ τ := by
  constructor
  · intro h; ext x
    rw [deckGroupConjugate_apply, ← h, ψ.apply_symm_apply]
  · rintro rfl x
    rw [deckGroupConjugate_apply, ψ.symm_apply_apply]

end

end FamCut
end G
end PadicSections
