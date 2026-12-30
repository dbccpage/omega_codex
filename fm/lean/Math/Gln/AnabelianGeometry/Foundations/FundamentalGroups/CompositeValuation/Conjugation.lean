import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

namespace PadicSections
namespace G
namespace HR

open Polynomial

variable {k' : Type} [Field k'] {l n : ℕ} {a : Fin n → Option k'}

theorem exists_aut_algebraMap_ratFunc_eq (gh : MarkedLineTower l a ≃+* MarkedLineTower l a) (gt : k' ≃+* k') (hT : FixesLineCoordinate l a gh)
    (hc : ∀ c, gh (cM l a c) = cM l a (gt c)) (h : RatFunc k') :
    ∃ h' : RatFunc k', gh (algebraMap _ (MarkedLineTower l a) h) = algebraMap _ (MarkedLineTower l a) h' := by
  have hpoly : ∀ P : k'[X], ∃ h' : RatFunc k',
      gh (algebraMap _ (MarkedLineTower l a) (algebraMap k'[X] (RatFunc k') P)) = algebraMap _ (MarkedLineTower l a) h' := by
    intro P
    induction P using Polynomial.induction_on with
    | C c =>
      refine ⟨algebraMap k' (RatFunc k') (gt c), ?_⟩
      rw [RatFunc.algebraMap_C]; exact hc c
    | add p q hp hq =>
      obtain ⟨p', hp'⟩ := hp; obtain ⟨q', hq'⟩ := hq
      exact ⟨p' + q', by rw [map_add, map_add, map_add, hp', hq', map_add]⟩
    | monomial m c ih =>
      obtain ⟨p', hp'⟩ := ih
      refine ⟨p' * RatFunc.X, ?_⟩
      rw [pow_succ, ← mul_assoc, map_mul, map_mul, map_mul, hp', map_mul, RatFunc.algebraMap_X]
      exact congrArg _ hT
  obtain ⟨n', hn⟩ := hpoly h.num
  obtain ⟨d', hd⟩ := hpoly h.denom
  refine ⟨n' / d', ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom h]
  rw [map_div₀, map_div₀, hn, hd, map_div₀]

theorem exists_markedLineGaloisGroup_eq_conj (gh : MarkedLineTower l a ≃+* MarkedLineTower l a) (gt : k' ≃+* k') (hT : FixesLineCoordinate l a gh)
    (hc : ∀ c, gh (cM l a c) = cM l a (gt c)) (σ : MarkedLineGaloisGroup l a) :
    ∃ τ : MarkedLineGaloisGroup l a, ∀ y, τ y = gh (σ (gh.symm y)) := by
  have hT' : FixesLineCoordinate l a gh.symm := by
    unfold FixesLineCoordinate at hT ⊢; conv_lhs => rw [← hT]
    simp
  have hc' : ∀ c, gh.symm (cM l a c) = cM l a (gt.symm c) := by
    intro c; apply gh.injective; rw [hc]; simp
  let f : MarkedLineTower l a ≃+* MarkedLineTower l a := (gh.symm.trans σ.toRingEquiv).trans gh
  refine ⟨AlgEquiv.ofRingEquiv (f := f) (fun h => ?_), fun y => rfl⟩
  obtain ⟨h', hh'⟩ := exists_aut_algebraMap_ratFunc_eq gh.symm gt.symm hT' hc' h
  show gh (σ (gh.symm (algebraMap _ _ h))) = _
  rw [hh', AlgEquiv.commutes, ← hh']
  simp

end HR
end G
end PadicSections
