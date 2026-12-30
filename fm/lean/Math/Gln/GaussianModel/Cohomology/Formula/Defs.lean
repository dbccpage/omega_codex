import Gln.GaussianModel.Cohomology.Rank.Defs
import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings

noncomputable section
namespace GaussianCohomology.Formula
open Matrix

structure System (B : Type) where
  {ι κ : Type}
  [unknowns : Fintype ι]
  [equations : Fintype κ]
  out : ι → B
  eqs : Matrix ι κ B
attribute [instance] System.unknowns System.equations

variable {B N J : Type} [Ring B] [Ring N]

def System.space (t : System B) (φ : B →+* N) : Submodule N N :=
  (t.eqs.map φ).vecMulLinear.ker.map (Fintype.linearCombination N fun i => φ (t.out i))

def Definable (B : Subring N) (U : Submodule N N) : Prop := ∃ t : System B, t.space B.subtype = U

def words (z : J → N) (Λ : Set N) : Subring N := .closure (.range z ∪ Λ)

structure IsFormula (B : Subring N) (U V : Submodule N N) : Prop where
  top : Definable B U
  bot : Definable B V
  le : V ≤ U

def img (U : Submodule N N) (f : N) : Submodule N N := U.map (LinearMap.toSpanSingleton N N f)

structure Presents (U V : Submodule N N) (p q : N) : Prop where
  sup : V ⊔ N ∙ p = U
  kills : img V q = ⊥
  regular : p * q * p = p

variable [Norm N] [Neumann N]

def exc (A C : Submodule N N) : ℝ := rdim N ↥(A ⊔ C) - rdim N C

def Moderate (B : Subring N) (x y : N) (L ε : ℝ) (U V : Submodule N N) : Prop := ∀ W, Definable B W → V ≤ W → W ≤ U →
  exc (img U x) W ≤ L * exc (img U y) W + ε ∧ exc (img W y) V ≤ L * exc (img W x) V + ε

open GaussianFoundations GaussianFoundations.Laurent in
structure IsRep {R : Type} [OpField R] (S : Set Site) (z : J → R) (x y : R) : Prop where
  countable : S.Countable
  lies : Lies S (z, x, y)
  idem_x : x * x = x
  idem_y : y * y = y
  commute_x (j) : Commute (z j) x
  commute_y (j) : Commute (z j) y

end GaussianCohomology.Formula
