import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.GaussInversion
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.Defs

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem residue_mem_adjoin_of_mem_adjoinSubring {k₁ L F : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) [Field F] [Algebra (IsLocalRing.ResidueField O) F]
    (W : ValuationSubring L) (res : W →+* F)
    (hc : ∀ (c : k₁) (hc : c ∈ O) (h : algebraMap k₁ L c ∈ W),
      res ⟨_, h⟩ = algebraMap _ F (IsLocalRing.residue O ⟨c, hc⟩))
    (hO : ∀ c ∈ O, algebraMap k₁ L c ∈ W) (t : L) (ht : t ∈ W) (x : L)
    (hx : x ∈ valuationRingAdjoinSubring O t) :
    ∃ h : x ∈ W, res ⟨x, h⟩ ∈ Algebra.adjoin (IsLocalRing.ResidueField O) {res ⟨t, ht⟩} := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | rfl
    · refine ⟨hO _ c.2, ?_⟩
      rw [hc _ c.2]
      exact Subalgebra.algebraMap_mem _ _
    · exact ⟨ht, Algebra.subset_adjoin rfl⟩
  | zero => exact ⟨W.zero_mem, by rw [show (⟨0, W.zero_mem⟩ : W) = 0 from rfl, map_zero]; exact Subalgebra.zero_mem _⟩
  | one => exact ⟨W.one_mem, by rw [show (⟨1, W.one_mem⟩ : W) = 1 from rfl, map_one]; exact Subalgebra.one_mem _⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨hx, h1⟩ := h1
    obtain ⟨hy, h2⟩ := h2
    refine ⟨W.add_mem _ _ hx hy, ?_⟩
    rw [show (⟨x + y, W.add_mem _ _ hx hy⟩ : W) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]
    exact Subalgebra.add_mem _ h1 h2
  | neg x _ h1 =>
    obtain ⟨hx, h1⟩ := h1
    refine ⟨W.neg_mem _ hx, ?_⟩
    rw [show (⟨-x, W.neg_mem _ hx⟩ : W) = -⟨x, hx⟩ from rfl, map_neg]
    exact Subalgebra.neg_mem _ h1
  | mul x y _ _ h1 h2 =>
    obtain ⟨hx, h1⟩ := h1
    obtain ⟨hy, h2⟩ := h2
    refine ⟨W.mul_mem _ _ hx hy, ?_⟩
    rw [show (⟨x * y, W.mul_mem _ _ hx hy⟩ : W) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul]
    exact Subalgebra.mul_mem _ h1 h2

theorem GrdNineBIntE_red {k₁ L F : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) [Field F] [Algebra (IsLocalRing.ResidueField O) F]
    (W : ValuationSubring L) (res : W →+* F)
    (hc : ∀ (c : k₁) (hc : c ∈ O) (h : algebraMap k₁ L c ∈ W),
      res ⟨_, h⟩ = algebraMap _ F (IsLocalRing.residue O ⟨c, hc⟩))
    (hO : ∀ c ∈ O, algebraMap k₁ L c ∈ W) (t : L) (ht : t ∈ W) (b : L) (hb : b ∈ W) (m : ℕ)
    (s : Fin m → L) (hs : ∀ j, s j ∈ valuationRingAdjoinSubring O t) (heq : b ^ m + ∑ j, s j * b ^ (j : ℕ) = 0) :
    IsIntegral (Algebra.adjoin (IsLocalRing.ResidueField O) {res ⟨t, ht⟩}) (res ⟨b, hb⟩) := by
  choose hsW hsS using fun j => residue_mem_adjoin_of_mem_adjoinSubring O W res hc hO t ht (s j) (hs j)
  let a : Fin m → Algebra.adjoin (IsLocalRing.ResidueField O) {res ⟨t, ht⟩} := fun j =>
    ⟨res ⟨s j, hsW j⟩, hsS j⟩
  refine ⟨X ^ m + ∑ j, C (a j) * X ^ (j : ℕ),
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt a), ?_⟩
  have hmem : b ^ m + ∑ j : Fin m, s j * b ^ (j : ℕ) ∈ W := by rw [heq]; exact W.zero_mem
  have e : (⟨_, hmem⟩ : W) = ⟨b, hb⟩ ^ m + ∑ j : Fin m, ⟨s j, hsW j⟩ * ⟨b, hb⟩ ^ (j : ℕ) := by
    apply Subtype.ext
    show _ = W.subtype (⟨b, hb⟩ ^ m + ∑ j : Fin m, ⟨s j, hsW j⟩ * ⟨b, hb⟩ ^ (j : ℕ))
    rw [map_add, map_sum, map_pow]; simp only [map_mul, map_pow]; rfl
  have h0 := congrArg res e
  rw [show (⟨_, hmem⟩ : W) = 0 from Subtype.ext heq, map_zero, map_add, map_sum, map_pow] at h0
  simp only [map_mul, map_pow] at h0
  rw [eval₂_add, eval₂_X_pow, eval₂_finset_sum]
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
  exact h0.symm

theorem GrdNineBRedInt_holds : ReductionsIntegral := by
  intro k₁ L _ _ _ p O z hS ι _ Wv Fb _ _ res hD i hz
  have hT := hS.2.2.2.2.2.1
  have hz0 : z ≠ 0 := fun h => hT (h ▸ isAlgebraic_zero)
  have hT' : Transcendental k₁ z⁻¹ := fun h => hT (IsAlgebraic.inv_iff.1 h)
  have hG := hD.2.1 i
  have hO : ∀ c ∈ O, algebraMap k₁ L c ∈ Wv i := fun c hc => by
    have h : c ∈ (Wv i).comap (algebraMap k₁ L) := by rw [hG.1]; exact hc
    exact h
  have hcc := (hD.2.2.2 i).2.2.1
  have hG' := GrdNineBIntD_sym O z hz0 (Wv i) hG
  have hz1 : (Wv i).valuation z = 1 := by
    have h := hG.2 Polynomial.X (fun j => by
      rw [Polynomial.coeff_X]; split_ifs
      · exact O.one_mem
      · exact O.zero_mem) ⟨1, by simp⟩
    simpa using h
  have hzi : z⁻¹ ∈ Wv i :=
    ((Wv i).valuation_le_one_iff _).1 (by rw [map_inv₀, hz1, inv_one])
  constructor
  · intro b hb hbW
    obtain ⟨m, s, hs, heq⟩ := GrdNineBIntC_main O z hT (Wv i) hG b hb.1 hb.2
    exact GrdNineBIntE_red O (Wv i) (res i) hcc hO z hz b hbW m s hs heq
  · intro b hb hbW
    have hla : b ∈ gaussIntegralFunctions O z⁻¹ := fun V hV => hb.2 V (by
      have h := GrdNineBIntD_sym O z⁻¹ (inv_ne_zero hz0) V hV
      rwa [inv_inv] at h)
    obtain ⟨m, s, hs, heq⟩ := GrdNineBIntC_main O z⁻¹ hT' (Wv i) hG' b hb.1 hla
    have h := GrdNineBIntE_red O (Wv i) (res i) hcc hO z⁻¹ hzi b hbW m s hs heq
    have e2 : res i ⟨z⁻¹, hzi⟩ = (res i ⟨z, hz⟩)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul]
      have e3 : (⟨z⁻¹, hzi⟩ : Wv i) * ⟨z, hz⟩ = 1 := Subtype.ext (by simp [hz0])
      rw [e3, map_one]
    rwa [e2] at h
