import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.LevelReduction

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open TruncatedWittModel

variable {W : Type} [CommRing W] {p : W} {Sg : Type} (Md : Model W p Sg) (hA : Md.IsNonemptyWordModel)
  (u : List Sg) (hu : u ≠ [])
include hA hu

theorem iteratePsiToLevelOne_mem_stabOn : ∀ j, ∀ x ∈ StabOn (Md.ModelWordOperator (j + 1) u) (Md.L (j + 1)),
    IteratePsiToLevelOne Md j x ∈ StabOn (Md.ModelWordOperator 1 u) (Md.L 1)
  | 0, x, hx => hx
  | j + 1, x, hx => iteratePsiToLevelOne_mem_stabOn j _ ((hA.2.2.2.2.2 (j + 1) u hu).1 hx)

theorem iteratePsiToLevelOne_surjOn_stabOn : ∀ j, ∀ y ∈ StabOn (Md.ModelWordOperator 1 u) (Md.L 1),
    ∃ x ∈ StabOn (Md.ModelWordOperator (j + 1) u) (Md.L (j + 1)), IteratePsiToLevelOne Md j x = y
  | 0, y, hy => ⟨y, hy, rfl⟩
  | j + 1, y, hy => by
    obtain ⟨x, hx, rfl⟩ := iteratePsiToLevelOne_surjOn_stabOn j y hy
    obtain ⟨x', hx', rfl⟩ := (hA.2.2.2.2.2 (j + 1) u hu).2.1 hx
    exact ⟨x', hx', rfl⟩

theorem iteratePsiToLevelOne_ker_prime_smul : ∀ j, ∀ x ∈ StabOn (Md.ModelWordOperator (j + 1) u) (Md.L (j + 1)),
    (IteratePsiToLevelOne Md j x = 0 ↔ ∃ y ∈ StabOn (Md.ModelWordOperator (j + 1) u) (Md.L (j + 1)),
      x = (Ideal.Quotient.mk (Ideal.span {p ^ (j + 1)}) p : PowerQuotientRing W p (j + 1)) • y)
  | 0, x, hx => by
    have hp0 : (Ideal.Quotient.mk (Ideal.span {p ^ (0 + 1)}) p : PowerQuotientRing W p (0 + 1)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, zero_add, pow_one]; exact Ideal.mem_span_singleton_self p
    constructor
    · intro h; exact ⟨0, Submodule.zero_mem _, by rw [smul_zero]; exact h⟩
    · rintro ⟨y, _, rfl⟩; rw [hp0, zero_smul]; rfl
  | j + 1, x, hx => by
    have hps := hA.2.2.2.2.2 (j + 1) u hu
    have hsm := hA.2.2.2.1 (j + 1)
    have hx1 := hps.1 hx
    constructor
    · intro h
      obtain ⟨y, hy, hy'⟩ := (iteratePsiToLevelOne_ker_prime_smul j _ hx1).1 h
      obtain ⟨y', hy'1, rfl⟩ := hps.2.1 hy
      have h0 : Md.ps (j + 1) (x - (Ideal.Quotient.mk (Ideal.span {p ^ (j + 1 + 1)}) p : PowerQuotientRing W p (j + 1 + 1)) • y') = 0 := by
        rw [map_sub, hsm, hy']
        simp [red]
      have hmem : x - (Ideal.Quotient.mk (Ideal.span {p ^ (j + 1 + 1)}) p : PowerQuotientRing W p (j + 1 + 1)) • y' ∈
          StabOn (Md.ModelWordOperator (j + 1 + 1) u) (Md.L (j + 1 + 1)) :=
        Submodule.sub_mem _ hx (Submodule.smul_mem _ _ hy'1)
      obtain ⟨z, hz, hz'⟩ := (hps.2.2 _ hmem).1 h0
      refine ⟨y' + (Ideal.Quotient.mk (Ideal.span {p ^ (j + 1 + 1)}) (p ^ j) : PowerQuotientRing W p (j + 1 + 1)) • z,
        Submodule.add_mem _ hy'1 (Submodule.smul_mem _ _ hz), ?_⟩
      rw [smul_add, smul_smul, ← map_mul, ← pow_succ', ← hz']
      abel
    · rintro ⟨y, hy, rfl⟩
      show IteratePsiToLevelOne Md j (Md.ps (j + 1) _) = 0
      exact (iteratePsiToLevelOne_ker_prime_smul j _ hx1).2 ⟨_, hps.1 hy, by rw [hsm]; rfl⟩

end Hzk
end G
end PadicSections
