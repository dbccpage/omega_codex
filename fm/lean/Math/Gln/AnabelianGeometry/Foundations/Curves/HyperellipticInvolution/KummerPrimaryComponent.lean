import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.DiagonalPair

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace PrimaryKummerClasses

variable {K k X G : Type} [Field K] [Field k] [Algebra K k] [Field X] [Algebra k X] [Group G]

omit [Algebra k X] in
theorem stabilizer_empty_eq_ker (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X) : Sab d ρ (∅ : Set X) = d.ker := by
  simp [Sab]

theorem prim_of_nsmul {A : Type} [AddCommGroup A] (l : ℕ) [hl : Fact l.Prime] (x : A) (n : ℕ)
    (h : l ^ n • x = 0) : x ∈ AddCommGroup.primaryComponent A l := by
  exact ⟨n, h⟩

theorem prim_map {A B : Type} [AddCommGroup A] [AddCommGroup B] (l : ℕ) [hl : Fact l.Prime]
    (φ : A →+ B) (x : A) (hx : x ∈ AddCommGroup.primaryComponent A l) :
    φ x ∈ AddCommGroup.primaryComponent B l := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by rw [← map_nsmul, hn, map_zero]⟩

theorem kummerClass_mem_primaryComponent₂ (l : ℕ) [Fact l.Prime] (ρ : G →* RingAut X) (N : Subgroup G) (χ : N →* kˣ)
    (x : B.Pic k (fx k ρ N)) (h : IsKummerClass₂ l ρ N χ x) :
    x ∈ AddCommGroup.primaryComponent (B.Pic k (fx k ρ N)) l := by
  obtain ⟨n, y, f, D, -, hf, hD, rfl, -⟩ := h
  refine prim_of_nsmul l _ n ?_
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  exact ⟨f, hf, hD⟩

end PrimaryKummerClasses

end PadicSections.G.Mv
