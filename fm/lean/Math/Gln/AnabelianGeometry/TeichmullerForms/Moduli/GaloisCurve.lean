import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Chart
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.RiemannRoch

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Rigidity
open scoped Pointwise

structure GaloisCurve (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (g : ℕ) (G : Type) [Group G] where
  F : Type
  [field : Field F]
  [algebra : Algebra k F]
  [isFunctionField : IsFunctionField k F]
  [action : MulSemiringAction G F]
  [commutes : SMulCommClass G k F]
  free : ∀ (v : Place k F) (γ : G), γ • v.ring = v.ring → γ = 1
  genus_eq : (genus k F : ℤ) - 1 = Nat.card G * (g - 1)

attribute [instance] GaloisCurve.field GaloisCurve.algebra GaloisCurve.isFunctionField
  GaloisCurve.action GaloisCurve.commutes

namespace GaloisCurve
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {g : ℕ} {G : Type} [Group G] {n : ℕ}

structure Presentation (C : GaloisCurve k g G) (W : Cover G n k) where
  expand : C.F →ₐ[k] Series G n k
  expand_smul : ∀ (γ : G) f, expand (γ • f) = γ • expand f
  range_eq : expand.range = W.fractions

structure Reduction (T : Trait k) (C : GaloisCurve T.K g G) (C₀ : GaloisCurve k g G) where
  ring : ValuationSubring C.F
  reduce : ring →+* C₀.F
  surjective : Function.Surjective reduce
  reduce_const : ∀ a : T.O, ∃ h : algebraMap T.K C.F (algebraMap T.O T.K a) ∈ ring,
    reduce ⟨_, h⟩ = algebraMap k C₀.F (T.special a)
  reduce_smul : ∀ (γ : G) (f : ring), ∃ h : γ • f.1 ∈ ring, reduce ⟨_, h⟩ = γ • reduce f

def Reduction.Compatible {T : Trait k} {C : GaloisCurve T.K g G} {C₀ : GaloisCurve k g G}
    (r : Reduction T C C₀) [Fintype G] (W : Cover G n T.O) (j : C.Presentation (W.map (algebraMap T.O T.K)))
    (j₀ : C₀.F →ₐ[k] Series G n k) : Prop :=
  ∀ w ∈ W.fractions, ∃ f : r.ring, j.expand f = Series.map (algebraMap T.O T.K) w ∧
    j₀ (r.reduce f) = Series.map (T.special : T.O →+* k) w

end GaloisCurve
end MainClauses.AnabelianReciprocity.Forms.Moduli
