import Gln.GaussianModel.Cohomology.Complexes.Support.Annihilator
import Gln.GaussianModel.Cohomology.Complexes.Basic
import Gln.GaussianModel.Cohomology.Complexes.DerivedTensor

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Function RamanujanBound RamanujanBound.Variety

variable {k : Type} [Field k] {X Y : Variety k} (f : Map Y X)

class Immersion : Prop extends f.Affine where
  deg : Surjective f.deg
  null : X.Null (f.push Y.O ⧸ (structureSheafUnit f).hom.range)
  polarises {h : X.G} : X.Polarises h → Y.Polarises (f.deg h)

def idealOf : Ideal X.A := (structureSheafUnit f).hom.ker

instance : X.Homog (idealOf f) := .of_mod (inferInstanceAs (X.O.Homog (structureSheafUnit f).hom.ker))

theorem fromPush_structureSheafUnit (a : X.A) : f.fromPush Y.O (structureSheafUnit f a) = f.ring a := f.fromPush_pushLift ..

theorem mem_idealOf (s : X.Form) : s.val ∈ idealOf f ↔ f.ring s.val = 0 :=
  ⟨fun (h : structureSheafUnit f s.val = 0) => by rw [← fromPush_structureSheafUnit, h, map_zero],
    fun h => f.push_eq ((structureSheafUnit f).map_mem s.mem) (zero_mem _) (by rw [fromPush_structureSheafUnit, h, map_zero])⟩

theorem range_subset_zeros : Set.range f.pt ⊆ X.zeros (idealOf f) := Set.range_subset_iff.2 fun _ =>
  le_of_forms fun s h => (f.mem_pt s.mem).2 ((mem_idealOf f s).1 h ▸ zero_mem _)

theorem Immersion.of_surjective [f.Affine] (h : Surjective f.ring) (b : Bijective f.deg) : Immersion f where
  deg := b.2
  null := (Submodule.mkQ_surjective _).forall.2 fun y _ _ => ⟨0, by
    obtain ⟨a, e⟩ := h (f.fromPush Y.O y)
    simpa using ⟨a, f.fromPush_injective Y.O b.1 ((fromPush_structureSheafUnit f a).trans e)⟩⟩
  polarises {g} p := by
    refine ⟨fun y => b.2.forall.2 fun a => (p.ample (f.pt y) a).mono fun n ⟨s, m, z⟩ => ⟨f.ring s, by simpa using f.map_mem m, mt (f.mem_pt m).2 z⟩, fun {n a} l m => ?_⟩
    obtain ⟨a, rfl⟩ := h a
    rw [← Y.O.proj_of_mem m, ← map_nsmul, X.O.proj_comm Y.O f.ring b.1 fun _ _ => f.map_mem]
    exact Map.Affine.mem_radical f (p.irrelevant l (X.O.proj_mem ..))

instance (I : Ideal X.A) [X.Homog I] : Immersion (X.cutMap I) :=
  have : (X.cutMap I).Affine := ⟨Ideal.le_radical⟩
  .of_surjective _ Ideal.Quotient.mk_surjective bijective_id

@[simp] theorem idealOf_cutMap (I : Ideal X.A) [X.Homog I] : idealOf (X.cutMap I) = I :=
  have e (s : X.Form) : s.val ∈ idealOf (X.cutMap I) ↔ s.val ∈ I := (mem_idealOf _ s).trans Ideal.Quotient.eq_zero_iff_mem
  le_antisymm (le_of_forms fun s => (e s).1) (le_of_forms fun s => (e s).2)

variable [X.Projective] {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R]

def annAt (E : Cx X R) (j : ℤ) : Ideal X.A := ann (𝟙 ((Cx.of X R).obj ((Cx.H X R j).obj E)))

instance (E : Cx X R) (j : ℤ) : X.Homog (annAt E j) := inferInstanceAs (X.Homog (ann _))

end GaussianCohomology.Cut
