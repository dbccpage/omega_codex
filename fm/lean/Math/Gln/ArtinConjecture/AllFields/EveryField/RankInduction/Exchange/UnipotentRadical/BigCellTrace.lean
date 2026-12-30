import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.BigCell.Main
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
open CategoryTheory Sh _root_.ArtinAllFields.Cx
variable {p N M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] (X : Side p K) {B B' : Blk N M K} [CommRing R] [Algebra ℤ_[p] R]
  [IsLocalRing R] [IsArtinianRing R] {δ δ' : Fin N → (Af K)ˣ →* Rˣ}

theorem radDim_pos (h : Halves p B B') : radDim p B ≠ 0 := by
  obtain ⟨v, m⟩ := h.ne
  have n : N / 2 ≠ 0 := by have := h.fst v; have := h.pos; omega
  rw [radDim, finsum_mem_eq_finite_toFinset_sum _ ((Cx.Lc.finite_wild p K).subset h.le)]
  exact mul_ne_zero (mul_ne_zero n n) fun z => BigCellCochains.locDeg_ne (h.le m) (Finset.sum_eq_zero_iff.1 z v (by simpa))

theorem exists_trace (h : Halves p B B') (ch : IsChar p (wild p K) δ) (ch' : IsChar p (wild p K) δ') (sw : IsSwap p B B' δ δ') {c} (hc : radDim p B = c) :
    ∃ t : ∀ π, (Sh.par X (wild p K) δ B).obj π ⟶ (std (c + 1)).obj ((Sh.par X (wild p K) δ' B').obj π),
      (∀ π π' (f : π ⟶ π'), IsSmoothRep π → IsSmoothRep π' → (Sh.par X _ δ B).map f ≫ t π' = t π ≫ (std _).map ((Sh.par X _ δ' B').map f)) ∧
      (∀ π, IsSmoothRep π → SupportedOffBigCell (t π ≫ (dS _).app _)) ∧
      ∀ δ₀ : Fin M → (Af K)ˣ →* Rˣ, (∀ i, IsLocallyConstant (δ₀ i ∘ part B.V)) → ∀ γ, γ ≫ (dS _).app _ = 0 →
        ∃ (r : R) (β : _), SupportedOffBigCell (r • t (Sh.ps X B.V δ₀) - γ - β ≫ (dS c).app _) := by
  obtain ⟨n, rfl⟩ : ∃ n, n + n = N := ⟨_, h.even⟩
  exact BigCellCochains.main X h ch ch' sw hc

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
