import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.FreeModuleValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.NullPartSurjection

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations.Laurent QuaternionForms Grand.Variety Grand.Limit Submodule Topology Words
open Tiles (Space)
open Filter (Tendsto atTop)
open scoped ENNReal

variable {G Arr B N : Type} {V : Bound.Flat.Values} {L : Layout G Arr B} {r : ℝ}

abbrev rescale (X : Ops G V) (r : ℝ) : Ops G (scaled V r) := 
  ⟨{ M := X.M, module := X.space.module, finite := ENNReal.mul_ne_top ENNReal.ofReal_ne_top X.space.finite, act := X.space.act }, X.op⟩

theorem type_rescale (X : Ops G V) (p : 0 ≤ r) : (rescale X r).type = r • X.type := funext fun _ => ENNReal.toReal_ofReal_mul _ _ p

theorem valid_rescale {X : Ops G V} (v : L.Valid X) : L.Valid (rescale X r) := v

section
variable [AddCommGroup N] [Module V.R N] {P Q : Pair N V} {ω : G → Module.End V.R N} (a : ∀ g, ω g ∈ P.ring) (b : ∀ g, ω g ∈ Q.ring)
include a b

theorem isHom_incl (h : P ≤ Q) : (P.ops ω).IsHom (Q.ops ω) .univ (Pair.incl h) := fun g _ => Pair.incl_act h (a g) (b g)

theorem onto_incl (h : P ≤ Q) (z : length V Q.hi (P.hi ⊔ Q.lo) = 0) : Onto .univ 0 (P.ops ω).type (Q.ops ω).type :=
  (isHom_incl a b h).onto.weaken ((Pair.codim_incl h).trans (congrArg ENNReal.toReal z)).le

theorem type_closure (hi : Q.hi = (length V).closure P.hi) (lo : Q.lo = (length V).closure P.lo) : (P.ops ω).type = (Q.ops ω).type :=
  have h : P ≤ Q := ⟨(Gauge.le_closure ..).trans hi.ge, (Gauge.le_closure ..).trans lo.ge⟩
  (isHom_incl a b h).type_eq ⟨((Pair.codim_incl h).trans (congrArg ENNReal.toReal (bot_unique ((Gauge.anti_right _ le_sup_left).trans (by simp [hi]))))).le,
    by simp [Pair.len_eq, Gauge.real, hi, lo]⟩

end

end FormsAsCovers.Summit.Far.Wild.Base
