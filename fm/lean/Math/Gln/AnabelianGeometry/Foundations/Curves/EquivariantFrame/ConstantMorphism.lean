import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.IdempotentSquare

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem mor_const₂ {p h : ℕ} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h) (hk : IsAlgClosedFiniteTrdeg (k0 k k Ω)) (C : Cv k Ω) (y₀ : T.M)
    (hfx : T.IsFixedOverSubfield (k0 k k Ω) y₀) (hfl : T.fl y₀ ≤ k0 k k Ω) : Mor k C T (fun _ => ZarhinThetaJacobians.cl T y₀) := by
  intro V y hy
  have hl : -y₀ + y ∈ T.Λ := QuotientAddGroup.eq.1 hy
  have hl' : y - y₀ ∈ T.Λ := by rw [sub_eq_neg_add, add_comm]; simpa [add_comm] using hl
  refine ⟨?_, fun σ hσ => ?_, fun s u rd rp hs _ => ?_⟩
  · exact (fl_le_of_sub_mem_lattice hT y y₀ hl').trans (hfl.trans
      (fun a ha => IntermediateField.subset_adjoin _ _ (Or.inl ha)))
  · show ZarhinThetaJacobians.cl T y₀ = ZarhinThetaJacobians.cl T (σ • y)
    apply QuotientAddGroup.eq.2
    have h1 := (hT.o4 σ).1 _ hl'
    have h2 : σ • y₀ = y₀ := hfx σ hσ
    have : -y₀ + σ • y = σ • (y - y₀) := by rw [smul_sub, h2]; abel
    rw [this]; exact h1
  · show ZarhinThetaJacobians.cl T y₀ = ZarhinThetaJacobians.cl T (T.red s y)
    apply QuotientAddGroup.eq.2
    have h1 := (hT.o8 s hs).1 _ hl'
    have h2 : T.red s y₀ = y₀ := ((hT.o6a _ hk y₀ hfx).2 s hs)
    have : -y₀ + T.red s y = T.red s (y - y₀) := by rw [map_sub, h2]; abel
    rw [this]; exact h1

end A

end PadicSections.G.Mv
