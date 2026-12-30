import Mathlib
import Gln.AlgebraicGeometry.Resolution.Resolution.LocalData
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace LocalData

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : BlowupSeq X}

def baseChangeTopIso (d : LocalData k f s) (i : d.cover.I₀) :
    ((pullback s.topMap (d.cover.f i) : Scheme.{u}) ≅ (d.seq i).top) :=
  (pullbackSymmetry s.topMap (d.cover.f i)).trans (d.topIso i).symm

theorem baseChangeTopIso_hom_topMap (d : LocalData k f s) (i : d.cover.I₀) :
    (d.baseChangeTopIso i).hom ≫ (d.seq i).topMap = pullback.snd s.topMap (d.cover.f i) := by
  rw [baseChangeTopIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← d.topIso_hom_fst i, Iso.inv_hom_id_assoc]
  exact pullbackSymmetry_hom_comp_fst _ _

theorem isProper_topMap (d : LocalData k f s) : IsProper s.topMap := by
  have key : ∀ i : d.cover.I₀, IsProper (d.seq i).topMap := by
    intro i
    obtain ⟨-, h, -⟩ := d.isResolution i
    exact h
  obtain ⟨-, h2⟩ := (inferInstance :
    MorphismProperty.IsLocalAtTarget (@IsProper) Scheme.zariskiPrecoverage)
  refine h2 (R := d.cover.presieve₀) d.cover.mem₀ ?_
  intro U g _inst hg
  obtain ⟨i⟩ := hg
  rw [← d.baseChangeTopIso_hom_topMap i]
  have := key i
  infer_instance

end LocalData

end Hironaka

end
