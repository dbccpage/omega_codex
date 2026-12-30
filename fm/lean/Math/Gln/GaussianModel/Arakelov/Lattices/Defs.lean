import Gln.GaussianModel.Arakelov.Lattices.SubmodularHeight
import Gln.GaussianModel.Varieties.Pascal.Basic
import Gln.GaussianModel.Foundations.Slopes.Morphism

noncomputable section
namespace Arakelov
open GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Laurent GaussianCohomology Function
open scoped ENNReal
variable [Ground]

namespace Lattice
def app (x : Ops) : L.M →+ L.M := (Mirror.of.symm x : Op L)

variable {x y : Ops} {w : L.M}
theorem toMap_apply (x : Ops) (u) : toMap x u = fun _ => app x (u ()) := rfl
@[simp] theorem app_zero : app 0 w = 0 := rfl
@[simp] theorem app_one : app 1 w = w := rfl
@[simp] theorem app_add : app (x + y) w = app x w + app y w := rfl
@[simp] theorem app_neg : app (-x) w = -app x w := rfl
@[simp] theorem app_sub : app (x - y) w = app x w - app y w := by simp [sub_eq_add_neg]
@[simp] theorem app_mul : app (x * y) w = app y (app x w) := rfl
@[simp] theorem app_sum {α : Type} (s : Finset α) (x : α → Ops) : app (∑ i ∈ s, x i) w = ∑ i ∈ s, app (x i) w :=
  map_sum (AddMonoidHom.mk' (app · w) fun _ _ => app_add) ..
theorem app_ext (h : ∀ w, app x w = app y w) : x = y := Mirror.of.symm.injective (Op.ext h)

theorem neutral_const (c : R) : Neutral.HasMap (toMap (toOps (const c))) := by
  change Neutral (toMap _).graph
  rw [graph_toOps, graphIn_const]; exact graphIn_mem (N := Integers.constants L) _

def tame : Subalgebra Qbar Ops where
  carrier := {x | Bdl.HasMap (toMap x)}
  mul_mem' h k := k.comp h
  add_mem' h k := h.add k
  algebraMap_mem' c := Neutral.bdl (neutral_const (algebraMap _ _ c))
end Lattice

def Tame : Type := Lattice.tame

namespace Tame
instance instRing : Ring Tame := inferInstanceAs (Ring Lattice.tame)
instance instAlgebraQbar : Algebra Qbar Tame := inferInstanceAs (Algebra Qbar Lattice.tame)

def val : Tame →ₐ[Qbar] Ops := Lattice.tame.val
def mk (x : Ops) (h : Bdl (toMap x).graph) : Tame := ⟨x, h⟩

variable {x y : Tame}
theorem bundle_hasMap_toMap (x : Tame) : Bdl.HasMap (toMap (val x)) := x.2
@[simp] theorem val_mk (x h) : val (mk x h) = x := rfl
theorem val_injective : Injective val := Subtype.val_injective
@[ext] theorem ext (h : val x = val y) : x = y := val_injective h
instance instNontrivial : Nontrivial Tame := val.toRingHom.domain_nontrivial

def ofConst : R →ₐ[Qbar] Tame :=
  { toFun c := mk (toOps (const c)) (Neutral.bdl (Lattice.neutral_const c))
    map_one' := ext (by simp), map_mul' _ _ := ext (by simp), map_zero' := ext (by simp), map_add' _ _ := ext (by simp), commutes' _ := rfl }

@[simp] theorem val_ofConst (c : R) : val (ofConst c) = toOps (const c) := rfl

instance : SMul (Equiv.Perm Site) Tame := ⟨fun g x => mk (g • val x) (by rw [graph_smul, subbundle_perm_iff]; exact x.bundle_hasMap_toMap)⟩
@[simp] theorem val_smul (g : Equiv.Perm Site) : val (g • x) = g • val x := rfl

instance : MulSemiringAction (Equiv.Perm Site) Tame where
  one_smul _ := ext (by simp)
  mul_smul _ _ _ := ext (by simp [mul_smul])
  smul_zero _ := ext (by simp)
  smul_add _ _ _ := ext (by simp)
  smul_one _ := ext (by simp)
  smul_mul _ _ _ := ext (by simp)

@[simp] theorem lies_val {S} : Lies S (val x) ↔ Lies S x :=
  ⟨fun h => h.of fun g e => ext ((val_smul g).trans e), fun h => h.of fun g e => (val_smul g).symm.trans (congrArg val e)⟩

instance : Nominal Tame := ⟨fun _ => lies_val.1 (Nominal.lies _)⟩

def Within (V : L.Div) (x : Tame) : Prop := (toMap (val x)).Mor 0 fun _ => V
end Tame

namespace Lattice
variable {ι J : Type}

open Classical in
@[irreducible] def rank : QuaternionForms.Gauge Tame :=
  if g : QuaternionForms.Gauge.Build.Good fun a : Tame => .ofReal (1 - ‖Tame.val a‖) then g.gauge else ⟨fun _ _ => 0, by simp, by simp, by simp, by simp⟩

def vectors (X : L.Sub ι) : Submodule Tame (ι → Tame) where
  carrier := {u | ∀ w, (fun i => app (Tame.val (u i)) w) ∈ X}
  zero_mem' _ := zero_mem X
  add_mem' h k w := add_mem (h w) (k w)
  smul_mem' _ _ h _ := h _

open Classical in
def space [Finite ι] (U : Submodule Tame (ι → Tame)) : L.Sub ι := if h : ∃ X, Bdl X ∧ vectors X = U then h.choose else ⊥

def coords (e : ι → J) : (J →₀ Tame) →ₗ[Tame] ι → Tame := .pi fun i => Finsupp.lapply (e i)

def hgt (X : Submodule Tame (J →₀ Tame)) : ℝ := ⨆ s : Finset J, ht (space (X.map (coords ((↑) : s → J))))

end Lattice
end Arakelov
