import Mathlib

noncomputable section

namespace PadicSections
namespace G

section UnionVal

variable {L M : Type} [Field L] [Field M] [Algebra L M]

def directedUnionValuationCarrier (P : IntermediateField L M → Prop) (w : ∀ N : IntermediateField L M, ValuationSubring N) :
    Set M :=
  {x | ∃ N : IntermediateField L M, ∃ _ : P N, ∃ hx : x ∈ N, (⟨x, hx⟩ : N) ∈ w N}

theorem grdOne2UnionVal_mem (P : IntermediateField L M → Prop) (w : ∀ N : IntermediateField L M, ValuationSubring N)
    (hdir : ∀ N₁ N₂, P N₁ → P N₂ → ∃ N₃, P N₃ ∧ N₁ ≤ N₃ ∧ N₂ ≤ N₃)
    (hcomp : ∀ N N' (h : N ≤ N'), P N → P N' →
      (w N').comap (IntermediateField.inclusion h).toRingHom = w N)
    {N : IntermediateField L M} (hN : P N) {x : M} (hx : x ∈ N) :
    x ∈ directedUnionValuationCarrier P w ↔ (⟨x, hx⟩ : N) ∈ w N := by
  constructor
  · rintro ⟨N₁, hN₁, hx₁, hm⟩
    obtain ⟨N₃, hN₃, h1, h3⟩ := hdir N N₁ hN hN₁
    have e1 := hcomp N₁ N₃ h3 hN₁ hN₃
    have e2 := hcomp N N₃ h1 hN hN₃
    rw [← e1, ValuationSubring.mem_comap] at hm
    rw [← e2, ValuationSubring.mem_comap]
    exact hm
  · intro hm
    exact ⟨N, hN, hx, hm⟩

theorem grdOne2UnionVal_exists (P : IntermediateField L M → Prop) (w : ∀ N : IntermediateField L M, ValuationSubring N)
    (hcov : ∀ x : M, ∃ N, P N ∧ x ∈ N)
    (hdir : ∀ N₁ N₂, P N₁ → P N₂ → ∃ N₃, P N₃ ∧ N₁ ≤ N₃ ∧ N₂ ≤ N₃)
    (hcomp : ∀ N N' (h : N ≤ N'), P N → P N' →
      (w N').comap (IntermediateField.inclusion h).toRingHom = w N) :
    ∃ W : ValuationSubring M, ∀ N, P N → W.comap N.val.toRingHom = w N := by
  have key : ∀ {N : IntermediateField L M} (hN : P N) {x : M} (hx : x ∈ N),
      x ∈ directedUnionValuationCarrier P w ↔ (⟨x, hx⟩ : N) ∈ w N :=
    fun {_} hN {_} hx => grdOne2UnionVal_mem P w hdir hcomp hN hx
  have two : ∀ x y : M, ∃ N, P N ∧ x ∈ N ∧ y ∈ N := by
    intro x y
    obtain ⟨N₁, h₁, hx⟩ := hcov x
    obtain ⟨N₂, h₂, hy⟩ := hcov y
    obtain ⟨N₃, h₃, a, b⟩ := hdir N₁ N₂ h₁ h₂
    exact ⟨N₃, h₃, a hx, b hy⟩
  let W : ValuationSubring M :=
    { carrier := directedUnionValuationCarrier P w
      zero_mem' := by
        obtain ⟨N, hN, _⟩ := hcov 0
        exact (key hN N.zero_mem).2 (w N).zero_mem
      one_mem' := by
        obtain ⟨N, hN, _⟩ := hcov 0
        exact (key hN N.one_mem).2 (w N).one_mem
      add_mem' := by
        intro x y hx hy
        obtain ⟨N, hN, ax, ay⟩ := two x y
        have hx' := (key hN ax).1 hx
        have hy' := (key hN ay).1 hy
        exact (key hN (N.add_mem ax ay)).2 ((w N).add_mem _ _ hx' hy')
      mul_mem' := by
        intro x y hx hy
        obtain ⟨N, hN, ax, ay⟩ := two x y
        have hx' := (key hN ax).1 hx
        have hy' := (key hN ay).1 hy
        exact (key hN (N.mul_mem ax ay)).2 ((w N).mul_mem _ _ hx' hy')
      neg_mem' := by
        intro x hx
        obtain ⟨N, hN, ax⟩ := hcov x
        have hx' := (key hN ax).1 hx
        exact (key hN (N.neg_mem ax)).2 ((w N).neg_mem _ hx')
      mem_or_inv_mem' := by
        intro x
        obtain ⟨N, hN, ax⟩ := hcov x
        rcases (w N).mem_or_inv_mem ⟨x, ax⟩ with h | h
        · exact Or.inl ((key hN ax).2 h)
        · exact Or.inr ((key hN (N.inv_mem ax)).2 h) }
  refine ⟨W, fun N hN => ?_⟩
  ext ⟨x, hx⟩
  rw [ValuationSubring.mem_comap]
  exact key hN hx

end UnionVal

end G
end PadicSections
