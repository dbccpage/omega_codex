import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.NormalLevelRestriction

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace HyperellipticInvolutionPush

variable {k X : Type} [Field k] [Field X] [Algebra k X]

theorem pullback_inclusion_refl_self (Z : IntermediateField k X) (D : B.HDiv k Z) :
    ZarhinThetaJacobians.IsDivisorPullback₂ (IntermediateField.inclusion (le_refl Z)) D D := by
  intro W V t u hWV ht hu
  have hWV' : W = V := by
    apply Subtype.ext
    rw [← hWV]
    ext a
    rw [ValuationSubring.mem_comap]
    rfl
  subst hWV'
  have e : W.1.valuation t = W.1.valuation u := le_antisymm (hu.2 t ht.1) (ht.2 u hu.1)
  change W.1.valuation t ^ D W = W.1.valuation u ^ D W
  rw [e]

theorem picMap_inclusion_refl (hP : PuP) (Z : IntermediateField k X) (hk : IsAlgClosed k)
    (hZ : B.IsFunField k Z) (x : B.Pic k Z) :
    pu (IntermediateField.inclusion (le_refl Z)) x = x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    exact (hP k Z Z Z hk hZ hZ hZ (IntermediateField.inclusion (le_refl Z))
      (IntermediateField.inclusion (le_refl Z))).1 D D (pullback_inclusion_refl_self Z D)

def HyperellipticInvolutionExistsPrime : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k →
    B.IsFunField k F →
  ∀ g : ℤ, B.IsGenus k F g → 2 ≤ g → ∀ D : B.HDiv k F, B.HDiv.deg D = 2 →
    2 ≤ Module.finrank k (B.LSp D) →
  ∃ ω : F ≃ₐ[k] F, (∀ σ : F ≃ₐ[k] F, σ.trans ω = ω.trans σ) ∧
    ∀ x ∈ AddCommGroup.primaryComponent (B.Pic k F) l, B.Pic.push (kaA ω) x = -x

theorem involutionExistsPrime_of_involutionExists (h : NonHyperellipticDiagonalPair.HyperellipticInvolutionExists) : HyperellipticInvolutionExistsPrime := fun l _ k F _ _ _ hk hF g hg h2 D hD hL =>
  h l k F hk hF g hg h2 D hD hL

end HyperellipticInvolutionPush

end PadicSections.G.Mv
