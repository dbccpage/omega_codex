import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.CriterionStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace TowerGroupFixesBase

variable {K k F A : Type} [Field K] [Field k] [Algebra K k] [Field F] [Algebra k F] [Field A]
  [Algebra F A]

theorem cT_injective (l : ℕ) : Function.Injective (cT (k := k) (F := F) A l) := by
  intro a b h
  exact (algebraMap k F).injective ((algebraMap F (TT k A F l)).injective h)

theorem mem_fixingGroup_iff {l : ℕ} {F₀ : Subfield F} (σ : RingAut (TT k A F l)) :
    σ ∈ PiG k A l F₀ ↔ ∀ x ∈ F₀, σ (aT k A l x) = aT k A l x := by
  simp only [PiG, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff, RingAut.smul_def]

theorem fix_F {l : ℕ} {F₀ : Subfield F} (hKf : ZarhinThetaJacobians.Kf (k := k) K F₀) (σ : RingAut (TT k A F l))
    (hc : ∀ c : k, σ (cT A l c) = cT A l c) (h0 : ∀ x ∈ F₀, σ (aT k A l x) = aT k A l x) :
    ∀ x : F, σ (aT k A l x) = aT k A l x := by
  intro x
  have hle : Subfield.closure (Set.range (algebraMap k F) ∪ (F₀ : Set F)) ≤
      RingHom.eqLocusField ((σ : TT k A F l →+* TT k A F l).comp (algebraMap F (TT k A F l)))
        (algebraMap F (TT k A F l)) := by
    rw [Subfield.closure_le]
    rintro y (⟨c, rfl⟩ | hy)
    · exact hc c
    · exact h0 y hy
  rw [hKf.2.1] at hle
  exact hle (Subfield.mem_top x)

end TowerGroupFixesBase

end PadicSections.G.Mv
