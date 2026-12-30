import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionPlaces.Defs

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

def TowerPlaceSmul {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) : towerPlace k L A l S :=
  ⟨W.1.comap g.symm.toRingEquiv.toRingHom, by
    intro h
    apply W.2.1
    ext a
    simp only [ValuationSubring.mem_top, iff_true]
    have : g a ∈ W.1.comap g.symm.toRingEquiv.toRingHom := by rw [h]; trivial
    simpa using this, fun c => by
    change g.symm (algebraMap L _ (algebraMap k L c)) ∈ W.1
    rw [AlgEquiv.commutes]
    exact W.2.2 c⟩

theorem mem_towerPlaceSmul_iff {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) (a : twT k L A l S) :
    a ∈ (TowerPlaceSmul g W).1 ↔ g.symm a ∈ W.1 := Iff.rfl

theorem mem_twStab_iff_towerPlaceSmul_eq {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    g ∈ twStab W ↔ TowerPlaceSmul g W = W := by
  constructor
  · intro h
    apply Subtype.ext
    show (TowerPlaceSmul g W).1 = W.1
    ext a
    rw [mem_towerPlaceSmul_iff]
    have := h (g.symm a)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  · intro h a
    have h2 : g a ∈ (TowerPlaceSmul g W).1 ↔ g a ∈ W.1 := by rw [h]
    rw [mem_towerPlaceSmul_iff, AlgEquiv.symm_apply_apply] at h2
    exact h2.symm

theorem comap_towerPlaceSmul {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    (TowerPlaceSmul g W).1.comap (algebraMap L _) = W.1.comap (algebraMap L _) := by
  ext x
  change g.symm (algebraMap L _ x) ∈ W.1 ↔ _
  rw [AlgEquiv.commutes]
  rfl

theorem twOverSet_towerPlaceSmul_iff {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] {l : ℕ} {S : Set (HPlace k L)} (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    twOverSet k L S _ (TowerPlaceSmul g W).1 ↔ twOverSet k L S _ W.1 := by
  unfold twOverSet
  rw [comap_towerPlaceSmul]

theorem towerPlaceSmul_mul {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} (g h : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    TowerPlaceSmul (g * h) W = TowerPlaceSmul g (TowerPlaceSmul h W) := by
  apply Subtype.ext
  show (TowerPlaceSmul (g * h) W).1 = (TowerPlaceSmul g (TowerPlaceSmul h W)).1
  ext a
  rw [mem_towerPlaceSmul_iff, mem_towerPlaceSmul_iff, mem_towerPlaceSmul_iff]
  rfl

end G
end PadicSections
