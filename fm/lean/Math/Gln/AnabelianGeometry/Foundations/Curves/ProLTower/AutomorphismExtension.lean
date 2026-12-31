import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.FixingFunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.TowerTransport.SemilinearEndomorphism

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace TowerAutomorphismExtension₂

variable {k F A : Type} [Field k] [Field F] [Algebra k F] [Field A] [Algebra F A]

theorem ext_T {l : ℕ} (hl : l.Prime) [IsAlgClosed A] [Algebra.IsAlgebraic F A] (s : ConstantPreservingAut₃ k F) :
    ∃ g : RingAut (TT k A F l), ∀ x : F, g (aT k A l x) = aT k A l (s.σ x) := by
  have : IsAlgClosure F A := ⟨inferInstance, inferInstance⟩
  let e : A ≃+* A := IsAlgClosure.equivOfEquiv A A s.σ
  have he : ∀ y : F, e (algebraMap F A y) = algebraMap F A (s.σ y) :=
    IsAlgClosure.equivOfEquiv_algebraMap A A s.σ
  have he' : ∀ y : F, e.symm (algebraMap F A y) = algebraMap F A (s.σ.symm y) :=
    IsAlgClosure.equivOfEquiv_symm_algebraMap A A s.σ
  have h1 := PadicSections.G.SemilinearEndPreservesTower.apply_mem_twT_of_semilinear (k := k) (A := A) hl (∅ : Set (HPlace k F)) s.σ e.toRingHom he
    s.keep (by intro V hV; exact absurd hV (by simp))
  have h2 := PadicSections.G.SemilinearEndPreservesTower.apply_mem_twT_of_semilinear (k := k) (A := A) hl (∅ : Set (HPlace k F)) s.σ.symm
    e.symm.toRingHom he' s.keep_symm (by intro V hV; exact absurd hV (by simp))
  let g : TT k A F l ≃+* TT k A F l :=
    { toFun := fun x => ⟨e (x : A), h1 (x : A) x.2⟩
      invFun := fun x => ⟨e.symm (x : A), h2 (x : A) x.2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply (x : A))
      right_inv := fun x => Subtype.ext (e.apply_symm_apply (x : A))
      map_mul' := fun x y => Subtype.ext (map_mul e (x : A) (y : A))
      map_add' := fun x y => Subtype.ext (map_add e (x : A) (y : A)) }
  exact ⟨g, fun x => Subtype.ext (he x)⟩

end TowerAutomorphismExtension₂

end PadicSections.G.Mv
