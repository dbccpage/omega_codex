import Gln.GaussianModel.Foundations.Ultralimits.Sites
import Gln.GaussianModel.Foundations.Motives.Reductions.Reductions
import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.EmbeddingsProducts

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Host
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Places Equiv Set
open GaussianFoundations.TestsBoundedBy (move move_eq even odd)
variable {W : Lin} [World W] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site}

variable (W) in
structure Reduced where
  lin : Lin
  [sited : Sited lin]
  [complete : Complete lin]
  spec : Spec W lin
  spec_perm {ι : Type} [Finite ι] (g) (X : W.Sub ι) : spec (perm g X) = perm g (spec X)
  rk_inf {S : Set Site} {Z : lin.Sub Unit} {X : W.Sub Unit} : On S Z → On Sᶜ X → rk (Z ⊓ spec X) = rk Z * rk X
  spec_inf {ι : Type} [Finite ι] {X Y : W.Sub ι} : Neutral X → Neutral Y → spec (X ⊓ Y) = spec X ⊓ spec Y
  spec_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : W.Sub ι} : Neutral X → spec (X.map f) = (spec X).map f
  spec_comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : W.Sub κ} : Neutral X → spec (X.comap f) = (spec X).comap f

attribute [instance] Reduced.sited Reduced.complete

namespace Reduced
variable (R : Reduced W)

abbrev L := R.lin.Sub Unit

def red : GaussianFoundations.Flag.Map (W.Sub Unit) R.L := .ofSpec R.spec

theorem red_apply (X : W.Sub Unit) : R.red X = R.spec X := rfl

def const : PHom (Neutral : Class W) R.lin := ⟨fun X => R.spec X, R.spec_inf, fun f _ => R.spec_map f, fun f _ => R.spec_comap f⟩

theorem on_spec {X : W.Sub ι} (h : On S X) : On S (R.spec X) :=
  let ⟨T, l, c, e⟩ := h
  ⟨T, l, c, fun g k => by rw [← spec_perm, e g k]⟩

theorem spec_move (u) (X : W.Sub ι) : R.spec (move u X) = move u (R.spec X) := by
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨g, a⟩ := Site.exists_extend c u.injective.injOn
  rw [move_eq o a, move_eq (R.on_spec o) a, spec_perm]

theorem red_left (X) : R.red (left X) = left (R.red X) := R.spec_move ..

theorem red_right (X) : R.red (right X) = right (R.red X) := R.spec_move ..

theorem rk_left_inf_right (X) (Z : R.L) : rk (R.red (left X) ⊓ right Z) = rk X * rk Z := by
  rw [inf_comm, red_apply, R.rk_inf (on_right Z) (by simpa using on_left X)]; simp [left, right, mul_comm]

end Reduced

variable [Sheaves W] [Places W] (v : W.Place)

def deepAt (a : ℝ) : Reduced W :=
  ⟨Loc v a, redAt v a, by simp, rk_inf_redAt, redAt_inf, fun f _ => redAt_map f, fun f _ => redAt_comap f⟩

theorem exists_completion : ∃ (K : Lin) (_ : Tensor K) (e : Emb (Fib v) K), Complete K ∧
    ∀ {ι : Type} [Finite ι] (g) (X : (Fib v).Sub ι), e (perm g X) = perm g (e X) :=
  let ⟨K, _, Λ, _⟩ := Ultra.exists_tensor (Filter.hyperfilter ℕ) fun _ => Fib v
  ⟨K, _, Λ.diag, Λ.complete, Λ.diag_perm⟩

def Full : Lin := (exists_completion v).choose

instance : Tensor (Full v) := (exists_completion v).choose_spec.choose

def toFull : Emb (Fib v) (Full v) := (exists_completion v).choose_spec.choose_spec.choose

instance : Complete (Full v) := (exists_completion v).choose_spec.choose_spec.choose_spec.1

theorem toFull_perm (g) (X : (Fib v).Sub ι) : toFull v (perm g X) = perm g (toFull v X) :=
  (exists_completion v).choose_spec.choose_spec.choose_spec.2 g X

def fibreAt : Reduced W where
  lin := Full v
  spec := ⟨(toFull v).toLax.comp (val v).toLax, by simp⟩
  spec_perm g X := by simp [val_perm, toFull_perm]
  rk_inf {S Z X} z x := by
    have : On Sᶜ (toFull v (val v X)) := let ⟨T, l, c, e⟩ := x; ⟨T, l, c, fun g k => by rw [← toFull_perm, ← val_perm, e g k]⟩
    simpa using (On.indep z this disjoint_compl_right).rk_inf
  spec_inf a b := by simp [val_inf v a b]
  spec_map f _ a := by simp [val_map v f a]
  spec_comap f _ a := by simp [val_comap v f a]

instance : Tensor (fibreAt v).lin := { (fibreAt v).sited with rk_tens := Tensor.rk_tens (L := Full v) }

theorem fibreAt_spec (X : W.Sub ι) : (fibreAt v).spec X = toFull v (val v X) := rfl

theorem fibreAt_le {X Y : W.Sub Unit} : (fibreAt v).red X ≤ (fibreAt v).red Y ↔ val v X ≤ val v Y := (toFull v).le_iff

end FiniteCoverTheory.DivisibilityMarkings.Host
