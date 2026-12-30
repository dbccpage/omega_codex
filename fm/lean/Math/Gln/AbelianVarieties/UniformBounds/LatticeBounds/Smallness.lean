import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.BlockSmallness
open Matrix
open Fintype (card)
open SiegelZilberPink (ComparableToWeights)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem wt_sum {c : ℝ} {Q : Matrix ι ι ℝ} {Q' : Matrix κ κ ℝ} {w : ι → ℝ} {w' : κ → ℝ}
    (h : ComparableToWeights c Q w) (h' : ComparableToWeights c Q' w') : ComparableToWeights c (fromBlocks Q 0 0 Q') (Sum.elim w w') := by
  obtain ⟨s, p, e, q⟩ := h
  obtain ⟨s', p', e', q'⟩ := h'
  refine ⟨s.fromBlocks (by simp) s', ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact p i
    · exact p' i
  · rintro (i | i) (j | j)
    · simpa using e i j
    · simpa using (p i).le
    · simpa using (p' i).le
    · simpa using e' i j
  · intro m
    have hm := q (m ∘ Sum.inl)
    have hm' := q' (m ∘ Sum.inr)
    have key : m ⬝ᵥ fromBlocks Q 0 0 Q' *ᵥ m =
        (m ∘ Sum.inl) ⬝ᵥ Q *ᵥ (m ∘ Sum.inl) + (m ∘ Sum.inr) ⬝ᵥ Q' *ᵥ (m ∘ Sum.inr) := by
      simp only [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mulVec,
        add_zero, zero_add, Function.comp_apply]
    rw [key, Fintype.sum_sum_type, mul_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact add_le_add hm hm'

theorem blk_out {R : Type} [Ring R] {A A' : Matrix ι ι R} {D D' : Matrix κ κ R}
    (M : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (h : M * fromBlocks A 0 0 D = fromBlocks A' 0 0 D' * M) :
    M.toBlocks₂₁ * A = D' * M.toBlocks₂₁ := by
  have := congrArg toBlocks₂₁ h
  rw [← fromBlocks_toBlocks M] at this
  simpa [fromBlocks_multiply] using this

theorem blk_in {R : Type} [Ring R] {A A' : Matrix ι ι R} {D D' : Matrix κ κ R}
    (C : Matrix κ ι R) (h : C * A = D' * C) :
    fromBlocks 0 0 C 0 * fromBlocks A 0 0 D = fromBlocks A' 0 0 D' * fromBlocks 0 0 C 0 := by
  simp [fromBlocks_multiply, h]

variable {Γ : Type} [Group Γ] {L : Sys Γ ι} {L' : Sys Γ κ} {Δ : Subgroup Γ}

theorem intCastMatrix_toBlocks21 {R : Type} [Ring R] (b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) : zc R b.toBlocks₂₁ = (zc R b).toBlocks₂₁ := by
  ext; rfl

theorem intCastMatrix_fromBlocks_lowerLeft {R : Type} [Ring R] (a : Matrix κ ι ℤ) :
    zc R (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) = fromBlocks 0 0 (zc R a) 0 := by
  simp [zc, fromBlocks_map]

theorem mem_out {b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ} (hb : b ∈ Hom (L.sum L') (L.sum L') Δ) :
    b.toBlocks₂₁ ∈ Hom L L' Δ := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [intCastMatrix_toBlocks21]; exact blk_out (zc ℝ b) hb.1
  · rw [intCastMatrix_toBlocks21]; exact blk_out (zc ProfiniteIntegerRing b) (hb.2 s hs)

theorem mem_in {a : Matrix κ ι ℤ} (ha : a ∈ Hom L L' Δ) :
    (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) ∈ Hom (L.sum L') (L.sum L') Δ := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [intCastMatrix_fromBlocks_lowerLeft]; exact blk_in (zc ℝ a) ha.1
  · rw [intCastMatrix_fromBlocks_lowerLeft]; exact blk_in (zc ProfiniteIntegerRing a) (ha.2 s hs)

def low : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ →+ Matrix κ ι ℤ where
  toFun M := M.toBlocks₂₁
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

theorem form_sum (E : Matrix ι ι ℤ) (E' : Matrix κ κ ℤ) :
    (L.sum L').jᵀ * zc ℝ (fromBlocks E 0 0 E') = fromBlocks (L.jᵀ * zc ℝ E) 0 0 (L'.jᵀ * zc ℝ E') := by
  simp [Sys.sum, zc, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_map]

end AbelianUniformBounds.P.BlockSmallness

open AbelianUniformBounds Matrix in
theorem AbelianUniformBounds.P.sml (hIS1 : AbelianUniformBounds.IS1) (hADJ : AbelianUniformBounds.AdjointClosureOfEndomorphisms) (hSmallIntegralGenerators : AbelianUniformBounds.SmallIntegralGenerators) : AbelianUniformBounds.SmallHomomorphismSpan := by
  unfold SmallHomomorphismSpan Two
  intro Γ ι κ _ _ _ _ _ L L' R N c χ E E' w w' Δ hR hcard hc hc' hE hE' hw hw' hP
  have hEs := (hIS1 Γ ι κ L L').2.2.2.2 χ E E' hE hE'
  have hA := (hADJ Γ (ι ⊕ κ) (L.sum L') χ _ Δ hEs).1
  have hS := hSmallIntegralGenerators (ι ⊕ κ) R N c ((L.sum L').jᵀ * zc ℝ (fromBlocks E 0 0 E')) (Sum.elim w w')
    (Hom (L.sum L') (L.sum L') Δ) hR (by rw [Fintype.card_sum]; exact hcard) hc hc'
    (by rw [AbelianUniformBounds.P.BlockSmallness.form_sum]; exact AbelianUniformBounds.P.BlockSmallness.wt_sum hw hw') hA hP
  intro a ha
  have h2 := AddSubgroup.mem_map_of_mem AbelianUniformBounds.P.BlockSmallness.low (hS (AbelianUniformBounds.P.BlockSmallness.mem_in ha))
  rw [AddMonoidHom.map_closure] at h2
  have h3 : AbelianUniformBounds.P.BlockSmallness.low (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) = a := toBlocks_fromBlocks₂₁ _ _ _ _
  rw [h3] at h2
  refine AddSubgroup.closure_mono ?_ h2
  rintro _ ⟨b, ⟨hb, hb'⟩, rfl⟩
  exact ⟨AbelianUniformBounds.P.BlockSmallness.mem_out hb, fun i j => hb' (Sum.inr i) (Sum.inl j)⟩
