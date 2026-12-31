import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def stabilizerUnionOver (S' R : Set (HPlace k L)) : Set (towerGaloisGroup₂ k L A l S') :=
  ⋃ W : towerPlace k L A l S', ⋃ (_ : ∃ V ∈ R, W.1.comap (algebraMap L _) = V.1),
    (twStab W : Set (towerGaloisGroup₂ k L A l S'))

def conjTowerPlace {S' : Set (HPlace k L)} (g : towerGaloisGroup₂ k L A l S') (W : towerPlace k L A l S') :
    towerPlace k L A l S' :=
  ⟨W.1.comap (g.symm : twT k L A l S' →+* twT k L A l S'), by
    intro ht
    apply W.2.1
    ext a
    refine iff_of_true ?_ (ValuationSubring.mem_top _)
    have : g a ∈ W.1.comap (g.symm : twT k L A l S' →+* twT k L A l S') := by
      rw [ht]; exact ValuationSubring.mem_top _
    change g.symm (g a) ∈ W.1 at this
    rwa [AlgEquiv.symm_apply_apply] at this, by
    intro c
    change g.symm _ ∈ W.1
    rw [AlgEquiv.commutes]
    exact W.2.2 c⟩

theorem conjTowerPlace_mem {S' : Set (HPlace k L)} (g : towerGaloisGroup₂ k L A l S') (W : towerPlace k L A l S')
    (b : twT k L A l S') : b ∈ (conjTowerPlace g W).1 ↔ g.symm b ∈ W.1 := Iff.rfl

theorem conjTowerPlace_L {S' : Set (HPlace k L)} (g : towerGaloisGroup₂ k L A l S') (W : towerPlace k L A l S') :
    (conjTowerPlace g W).1.comap (algebraMap L _) = W.1.comap (algebraMap L _) := by
  ext x
  change g.symm _ ∈ W.1 ↔ _
  rw [AlgEquiv.commutes]
  rfl

theorem conjTowerPlace_stab {S' : Set (HPlace k L)} (g : towerGaloisGroup₂ k L A l S') (W : towerPlace k L A l S')
    (u : towerGaloisGroup₂ k L A l S') (hu : u ∈ twStab W) : g * u * g⁻¹ ∈ twStab (conjTowerPlace g W) := by
  intro b
  rw [conjTowerPlace_mem, conjTowerPlace_mem]
  change g.symm (g (u (g⁻¹ b))) ∈ W.1 ↔ _
  rw [AlgEquiv.symm_apply_apply, hu]
  rfl

theorem closure_stabilizerUnionOver_normal (S' R : Set (HPlace k L)) :
    (Subgroup.closure (stabilizerUnionOver (A := A) (l := l) S' R)).Normal := by
  have hconj : ∀ g : towerGaloisGroup₂ k L A l S',
      (MulAut.conj g).toMonoidHom '' stabilizerUnionOver (A := A) (l := l) S' R ⊆ stabilizerUnionOver S' R := by
    rintro g _ ⟨u, hu, rfl⟩
    simp only [stabilizerUnionOver, Set.mem_iUnion] at hu ⊢
    obtain ⟨W, ⟨V, hV, hWV⟩, hu⟩ := hu
    refine ⟨conjTowerPlace g W, ⟨V, hV, by rw [conjTowerPlace_L]; exact hWV⟩, ?_⟩
    exact conjTowerPlace_stab g W u hu
  refine ⟨fun n hn g => ?_⟩
  have : (MulAut.conj g).toMonoidHom n ∈
      (Subgroup.closure (stabilizerUnionOver (A := A) (l := l) S' R)).map (MulAut.conj g).toMonoidHom :=
    ⟨n, hn, rfl⟩
  rw [MonoidHom.map_closure] at this
  exact Subgroup.closure_mono (hconj g) this

end G
end PadicSections

end
