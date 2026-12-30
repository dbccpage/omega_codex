import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SeriesSplitting.Density
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels

section R
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)

theorem LtL_L3R_code (y : K) (j : Fin (r + 1)) (n : ℤ) :
    L.co (L.de y) j n = ((n + 1 : ℤ) : S) * L.co y j (n + 1) := by
  have := L.ul.1
  unfold Lr.de
  rw [co_of_eq_of_bounded_of_tendsto L ⟨‖y‖, fun j n => (norm_mul_le _ _).trans ((mul_le_mul (ultrametric_norm_intCast_le_one L.ul _) (norm_co_le_norm L y j (n + 1))
    (norm_nonneg _) zero_le_one).trans (one_mul _).le)⟩ ?_]
  intro j
  have ht := (((L.rg (L.co y)).1 ⟨y, rfl⟩).2 j).comp (tendsto_atBot_add_const_right atBot (1 : ℤ) tendsto_id)
  refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 ht)
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (ultrametric_norm_intCast_le_one L.ul _) (norm_nonneg _)).trans (one_mul _).le)

theorem series_derivative_const (t : S) : L.de (L.c t) = 0 := by
  refine laurent_ext_coeff L fun j n => ?_
  rw [LtL_L3R_code, L.cs, map_zero]
  split_ifs with h
  · rw [h, Int.cast_zero, zero_mul]; rfl
  · rw [mul_zero]; rfl

theorem series_residue_add (x y : K) : L.re (x + y) = L.re x + L.re y := by
  simp only [Lr.re, map_add, Pi.add_apply, Finset.sum_add_distrib]

theorem series_residue_const_mul (s : S) (x : K) : L.re (L.c s * x) = s * L.re x := by
  simp only [Lr.re, coeff_const_mul_splitting, Finset.mul_sum]

theorem norm_series_residue_le (x : K) : ‖L.re x‖ ≤ ‖x‖ := by
  have := L.ul.1
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x) fun j _ => norm_co_le_norm L x j (-1)

def ResidueAddHom : K →+ S := AddMonoidHom.mk' L.re (series_residue_add L)

theorem series_residue_sum {ι' : Type} (F : Finset ι') (f : ι' → K) : L.re (∑ i ∈ F, f i) = ∑ i ∈ F, L.re (f i) :=
  map_sum (ResidueAddHom L) f F
end R

section R2
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] (D : PolarGapData r O) (L : Lr r S K)
  (ι : O →+* S) (hι : ∀ c, ‖ι c‖ ≤ ‖c‖)
include hι

theorem coeff_pairing_polarBasisSeries (p q : PolarIndex r) (j : Fin (r + 1)) :
    L.co (PolarBasisSeries D L ι p * L.de (PolarBasisSeries D L ι q)) j (-1) = ι (∑ᶠ i : ℤ, (i : O) * (D.a p j (-i) * D.a q j i)) := by
  obtain ⟨Np, hNp⟩ := exists_polarBasis_coeff_eq_zero_of_le D p
  obtain ⟨Nq, hNq⟩ := exists_polarBasis_coeff_eq_zero_of_le D q
  set g : ℤ → O := fun i => (i : O) * (D.a p j (-i) * D.a q j i) with hg
  have hs : Function.support g ⊆ Set.Icc (Nq + 1) (-Np - 1) := by
    intro i hi
    rw [Function.mem_support] at hi
    simp only [Set.mem_Icc]
    constructor
    · by_contra h; apply hi; simp only [hg]; rw [hNq j i (by omega), mul_zero, mul_zero]
    · by_contra h; apply hi; simp only [hg]; rw [hNp j (-i) (by omega), zero_mul, mul_zero]
  have hfin : (Function.support g).Finite := (Set.finite_Icc _ _).subset hs
  have h1 : HasSum (fun i => ι (g i)) (ι (∑ᶠ i, g i)) := by
    rw [finsum_eq_sum_of_support_subset g (s := hfin.toFinset) (by simp), map_sum]
    exact hasSum_sum_of_ne_finset_zero fun b hb => by
      rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hb
      rw [hb, map_zero]
  have h2 := L.mu (PolarBasisSeries D L ι p) (L.de (PolarBasisSeries D L ι q)) j (-1)
  rw [← (Equiv.neg ℤ).hasSum_iff] at h2
  refine h2.unique ?_
  convert h1 using 1
  funext i
  have e : -1 - -i + 1 = i := by ring
  simp only [Function.comp, Equiv.neg_apply, LtL_L3R_code, e, coeff_polarBasisSeries D L ι hι, hg, map_mul, map_intCast]
  ring

theorem residue_pairing_polarBasisSeries_eq_zero (p q : PolarIndex r) : L.re (PolarBasisSeries D L ι p * L.de (PolarBasisSeries D L ι q)) = 0 := by
  unfold Lr.re
  simp only [coeff_pairing_polarBasisSeries D L ι hι]
  rw [← map_sum, D.rs p q, map_zero]
end R2

section R3
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] (D : PolarGapData r O) (L : Lr r S K)
  (ι : O →+* S) (hL1 : L1)
include hL1

def LaurentDerivAddHom : K →+ K := AddMonoidHom.mk' L.de fun x y => ((hL1 r S K L).2.1 x y).2.1

theorem series_derivative_sum {ι' : Type} (F : Finset ι') (f : ι' → K) : L.de (∑ i ∈ F, f i) = ∑ i ∈ F, L.de (f i) :=
  map_sum (LaurentDerivAddHom L hL1) f F

theorem series_derivative_const_mul (t : S) (w : K) : L.de (L.c t * w) = L.c t * L.de w := by
  rw [((hL1 r S K L).2.1 _ _).1, series_derivative_const, mul_zero, add_zero]

omit hL1 in
theorem residue_add_mul_derivative (x x' y : K) : L.re ((x + x') * L.de y) = L.re (x * L.de y) + L.re (x' * L.de y) := by
  rw [add_mul, series_residue_add]

omit hL1 in
theorem series_residue_zero : L.re 0 = 0 := by simp [Lr.re]

theorem residue_mul_derivative_add (x y y' : K) : L.re (x * L.de (y + y')) = L.re (x * L.de y) + L.re (x * L.de y') := by
  rw [((hL1 r S K L).2.1 y y').2.1, mul_add, series_residue_add]

theorem norm_residue_mul_derivative_le (x y : K) : ‖L.re (x * L.de y)‖ ≤ ‖x‖ * ‖y‖ :=
  (norm_series_residue_le L _).trans ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left ((hL1 r S K L).2.1 y y).2.2.1 (norm_nonneg x)))

variable (hι : ∀ c, ‖ι c‖ ≤ ‖c‖)
include hι

theorem residue_truncation_mul_derivative_eq_zero (x y : K) (F G : Finset (PolarIndex r)) :
    L.re (PolarBasisTruncation D L ι x F * L.de (PolarBasisTruncation D L ι y G)) = 0 := by
  have hE : ∀ p, L.re (PolarBasisSeries D L ι p * L.de (PolarBasisTruncation D L ι y G)) = 0 := by
    intro p
    unfold PolarBasisTruncation
    rw [residue_mul_derivative_add L hL1, series_derivative_const, mul_zero, series_residue_zero, zero_add, series_derivative_sum L hL1, Finset.mul_sum, series_residue_sum]
    simp only [series_derivative_const_mul L hL1, mul_left_comm (PolarBasisSeries D L ι p), series_residue_const_mul, residue_pairing_polarBasisSeries_eq_zero D L ι hι, mul_zero,
      Finset.sum_const_zero]
  have h0 : ∀ s, L.re (L.c s * L.de (PolarBasisTruncation D L ι y G)) = 0 := fun s => by
    rw [series_residue_const_mul, ((hL1 r S K L).2.1 (PolarBasisTruncation D L ι y G) 0).2.2.2, mul_zero]
  rw [show PolarBasisTruncation D L ι x F = L.c (L.co x 0 0) + ∑ p ∈ F, L.c (po (L.co x) p) * PolarBasisSeries D L ι p from rfl]
  rw [residue_add_mul_derivative, h0, zero_add, Finset.sum_mul, series_residue_sum]
  simp only [mul_assoc, series_residue_const_mul, hE, mul_zero, Finset.sum_const_zero]
end R3
end PadicSections.G.LocalCurveModels
