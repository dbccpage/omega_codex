import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SeriesSplitting.Projection
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels

section B
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] (D : PolarGapData r O) (L : Lr r S K)
  (ι : O →+* S) (hι : ∀ c, ‖ι c‖ ≤ ‖c‖)

omit [NormedCommRing K] in
theorem hasSum_map_finsum_of_finite_support {α : Type} (g : α → O) (hfin : (Function.support g).Finite) :
    HasSum (fun i => ι (g i)) (ι (∑ᶠ i, g i)) := by
  rw [finsum_eq_sum_of_support_subset g (s := hfin.toFinset) (by simp), map_sum]
  exact hasSum_sum_of_ne_finset_zero fun b hb => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hb
    rw [hb, map_zero]

def BasisProductCoeff (p q : PolarIndex r) : LaurentCoefficientFamily r O := fun j n => ∑ᶠ i : ℤ, D.a p j i * D.a q j (n - i)

omit [NormedCommRing S] [NormedCommRing K] in
theorem support_basis_mul_subset_Icc (p q : PolarIndex r) (j : Fin (r + 1)) (n : ℤ) :
    ∃ N M : ℤ, Function.support (fun i : ℤ => D.a p j i * D.a q j (n - i)) ⊆ Set.Icc N M := by
  obtain ⟨Np, hNp⟩ := exists_polarBasis_coeff_eq_zero_of_le D p
  obtain ⟨Nq, hNq⟩ := exists_polarBasis_coeff_eq_zero_of_le D q
  refine ⟨Np + 1, n - Nq - 1, fun i hi => ?_⟩
  rw [Function.mem_support] at hi
  simp only [Set.mem_Icc]
  constructor
  · by_contra h; apply hi; rw [hNp j i (by omega), zero_mul]
  · by_contra h; apply hi; rw [hNq j (n - i) (by omega), mul_zero]

omit [NormedCommRing S] [NormedCommRing K] in
theorem LtL_L2B_toSchemeWithComplexHom (p q : PolarIndex r) : ∃ N : ℤ, ∀ j, ∀ m ≤ N, BasisProductCoeff D p q j m = 0 := by
  obtain ⟨Np, hNp⟩ := exists_polarBasis_coeff_eq_zero_of_le D p
  obtain ⟨Nq, hNq⟩ := exists_polarBasis_coeff_eq_zero_of_le D q
  refine ⟨Np + Nq, fun j m hm => ?_⟩
  unfold BasisProductCoeff
  rw [finsum_eq_zero_of_forall_eq_zero]
  intro i
  by_cases hi : i ≤ Np
  · rw [hNp j i hi, zero_mul]
  · rw [hNq j (m - i) (by omega), mul_zero]

include hι

theorem co_basis_mul_basis (p q : PolarIndex r) (j : Fin (r + 1)) (n : ℤ) :
    L.co (PolarBasisSeries D L ι p * PolarBasisSeries D L ι q) j n = ι (BasisProductCoeff D p q j n) := by
  obtain ⟨N, M, hs⟩ := support_basis_mul_subset_Icc D p q j n
  have h1 := hasSum_map_finsum_of_finite_support ι _ ((Set.finite_Icc N M).subset hs)
  refine (L.mu _ _ j n).unique ?_
  simp only [coeff_polarBasisSeries D L ι hι, ← map_mul]
  exact h1

theorem polarExpansion_basis (p : PolarIndex r) : HasPolarBasisExpansion D L ι (PolarBasisSeries D L ι p) := by
  intro j n
  by_cases hp : p ∈ D.Γ
  · have h0 : ∀ j n, L.co (PolarBasisSeries D L ι p) j n = 0 := fun j n => by
      rw [coeff_polarBasisSeries D L ι hι, (D.ec p).1 hp]; exact map_zero ι
    simp only [po, h0, zero_mul, sub_zero, ite_self]
    exact hasSum_zero
  · have e : ∀ q, po (L.co (PolarBasisSeries D L ι p)) q * ι (D.a q j n) = if q = p then ι (D.a p j n) else 0 := by
      intro q
      by_cases hq : q ∈ D.Γ
      · rw [(D.ec q).1 hq, if_neg (fun h : q = p => hp (h ▸ hq))]; simp
      · unfold po
        rw [coeff_polarBasisSeries D L ι hι]
        have := (D.ec p).2.2.1 q hq hp
        unfold po at this
        rw [this]
        split_ifs with h1 <;> simp [h1]
    simp only [e]
    rw [coeff_polarBasisSeries D L ι hι, coeff_polarBasisSeries D L ι hι, (D.ec p).2.1, map_zero, ite_self, sub_zero]
    exact hasSum_ite_eq p _

theorem polarExpansion_basis_mul_basis (p q : PolarIndex r) : HasPolarBasisExpansion D L ι (PolarBasisSeries D L ι p * PolarBasisSeries D L ι q) := by
  intro j n
  obtain ⟨N, hN⟩ := LtL_L2B_toSchemeWithComplexHom D p q
  set f := BasisProductCoeff D p q
  have hml := D.ml p q f (fun j n => rfl) j n
  have hs : Function.support (fun s : PolarIndex r => po f s * D.a s j n) ⊆
      ↑(Finset.univ ×ˢ Finset.range (-N).toNat : Finset (PolarIndex r)) := by
    intro s hs
    rw [Function.mem_support] at hs
    simp only [Finset.coe_product, Finset.coe_univ, Set.univ_prod, Set.mem_preimage, Finset.coe_range, Set.mem_Iio]
    by_contra h
    apply hs
    unfold po
    rw [hN s.1 _ (by omega), zero_mul]
  have h1 := hasSum_map_finsum_of_finite_support ι _ ((Finset.finite_toSet _).subset hs)
  rw [hml] at h1
  simp only [po, co_basis_mul_basis D L ι hι, ← map_mul]
  convert h1 using 1
  · rfl
  · rw [map_sub]
    split_ifs <;> (try simp) <;> rfl
end B

section B2
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] (D : PolarGapData r O) (L : Lr r S K)
  (ι : O →+* S) (hι : ∀ c, ‖ι c‖ ≤ ‖c‖)
include hι

theorem s_const_mul (s : S) (z : K) (j : Fin (r + 1)) (n : ℤ) :
    PolarProjectionCoeff D L ι (L.c s * z) j n = s * PolarProjectionCoeff D L ι z j n := by
  unfold PolarProjectionCoeff
  have e : ∀ p, po (L.co (L.c s * z)) p * ι (D.a p j n) = s * (po (L.co z) p * ι (D.a p j n)) :=
    fun p => by unfold po; rw [coeff_const_mul_splitting, mul_assoc]
  simp only [e, coeff_const_mul_splitting]
  rw [(summable_po_mul_a D L ι hι z j n).tsum_mul_left s]
  split_ifs <;> ring

theorem polarProjection_const_mul (s : S) (z : K) : PolarProjection D L ι hι (L.c s * z) = L.c s * PolarProjection D L ι hι z :=
  laurent_ext_coeff L fun j n => by rw [co_polarProjection, coeff_const_mul_splitting, co_polarProjection, s_const_mul D L ι hι]

omit hι in
theorem polarExpansion_const (s : S) : HasPolarBasisExpansion D L ι (L.c s) := by
  intro j n
  have h0 : ∀ p : PolarIndex r, po (L.co (L.c s)) p = 0 := fun p => by unfold po; rw [L.cs]; exact if_neg (by omega)
  simp only [h0, zero_mul, L.cs]
  split_ifs <;> simp

theorem polarProjection_const (s : S) : PolarProjection D L ι hι (L.c s) = L.c s := (polarExpansion_iff_polarProjection_eq D L ι hι _).1 (polarExpansion_const D L ι s)

theorem projection_sum_eq_of_fixed {ι' : Type} (F : Finset ι') (f : ι' → K) (h : ∀ i ∈ F, PolarProjection D L ι hι (f i) = f i) :
    PolarProjection D L ι hι (∑ i ∈ F, f i) = ∑ i ∈ F, f i := by
  rw [map_sum]; exact Finset.sum_congr rfl h

theorem polarProjection_partialSum (y : K) (G : Finset (PolarIndex r)) : PolarProjection D L ι hι (PolarBasisTruncation D L ι y G) = PolarBasisTruncation D L ι y G := by
  unfold PolarBasisTruncation
  rw [map_add, polarProjection_const D L ι hι, projection_sum_eq_of_fixed D L ι hι _ _ (fun q _ => by
    rw [polarProjection_const_mul D L ι hι, (polarExpansion_iff_polarProjection_eq D L ι hι _).1 (polarExpansion_basis D L ι hι q)])]

theorem polarProjection_basis_mul_partialSum (p : PolarIndex r) (y : K) (G : Finset (PolarIndex r)) :
    PolarProjection D L ι hι (PolarBasisSeries D L ι p * PolarBasisTruncation D L ι y G) = PolarBasisSeries D L ι p * PolarBasisTruncation D L ι y G := by
  unfold PolarBasisTruncation
  rw [mul_add, Finset.mul_sum, mul_comm (PolarBasisSeries D L ι p) (L.c _), map_add, polarProjection_const_mul D L ι hι,
    (polarExpansion_iff_polarProjection_eq D L ι hι _).1 (polarExpansion_basis D L ι hι p), projection_sum_eq_of_fixed D L ι hι _ _ (fun q _ => by
      rw [mul_left_comm, polarProjection_const_mul D L ι hι, (polarExpansion_iff_polarProjection_eq D L ι hι _).1 (polarExpansion_basis_mul_basis D L ι hι p q)])]

theorem polarProjection_partialSum_mul_partialSum (x y : K) (F G : Finset (PolarIndex r)) :
    PolarProjection D L ι hι (PolarBasisTruncation D L ι x F * PolarBasisTruncation D L ι y G) = PolarBasisTruncation D L ι x F * PolarBasisTruncation D L ι y G := by
  rw [show PolarBasisTruncation D L ι x F = L.c (L.co x 0 0) + ∑ p ∈ F, L.c (po (L.co x) p) * PolarBasisSeries D L ι p from rfl,
    add_mul, Finset.sum_mul, map_add, polarProjection_const_mul D L ι hι, polarProjection_partialSum D L ι hι,
    projection_sum_eq_of_fixed D L ι hι _ _ (fun p _ => by rw [mul_assoc, polarProjection_const_mul D L ι hι, polarProjection_basis_mul_partialSum D L ι hι])]

theorem polarExpansion_mul (x y : K) (hx : HasPolarBasisExpansion D L ι x) (hy : HasPolarBasisExpansion D L ι y) : HasPolarBasisExpansion D L ι (x * y) := by
  rw [polarExpansion_iff_polarProjection_eq D L ι hι]
  set M := ‖x‖ + ‖y‖ + 1 with hMd
  have hM : 0 < M := by positivity
  have key : ∀ ε, 0 < ε → ε ≤ 1 → ‖PolarProjection D L ι hι (x * y) - x * y‖ ≤ 2 * (ε * M) := by
    intro ε hε hε1
    obtain ⟨F, hF⟩ := exists_norm_sub_polarBasisTruncation_le D L ι hι x hx ε hε
    obtain ⟨G, hG⟩ := exists_norm_sub_polarBasisTruncation_le D L ι hι y hy ε hε
    set T := PolarBasisTruncation D L ι x F
    set T' := PolarBasisTruncation D L ι y G
    have e : PolarProjection D L ι hι (x * y) - x * y = PolarProjection D L ι hι (x * y - T * T') - (x * y - T * T') := by
      rw [map_sub, polarProjection_partialSum_mul_partialSum D L ι hι]; abel
    have hT : ‖T‖ ≤ ‖x‖ + ε := by
      calc ‖T‖ = ‖x - (x - T)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - T‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + ε := by linarith
    have hw : ‖x * y - T * T'‖ ≤ ε * M := by
      have e2 : x * y - T * T' = (x - T) * y + T * (y - T') := by ring
      rw [e2]
      calc _ ≤ ‖(x - T) * y‖ + ‖T * (y - T')‖ := norm_add_le _ _
        _ ≤ ‖x - T‖ * ‖y‖ + ‖T‖ * ‖y - T'‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ε * ‖y‖ + (‖x‖ + ε) * ε :=
          add_le_add (mul_le_mul_of_nonneg_right hF (norm_nonneg _)) (mul_le_mul hT hG (norm_nonneg _) (by positivity))
        _ ≤ ε * M := by rw [hMd]; nlinarith [norm_nonneg x, norm_nonneg y]
    rw [e]
    calc _ ≤ ‖PolarProjection D L ι hι (x * y - T * T')‖ + ‖x * y - T * T'‖ := norm_sub_le _ _
      _ ≤ ε * M + ε * M := add_le_add ((norm_polarProjection_le D L ι hι _).trans hw) hw
      _ = 2 * (ε * M) := by ring
  have h0 : ‖PolarProjection D L ι hι (x * y) - x * y‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h1 := key (min 1 (δ / (2 * M))) (lt_min one_pos (by positivity)) (min_le_left _ _)
    have h2 : 2 * (min 1 (δ / (2 * M)) * M) ≤ 2 * (δ / (2 * M) * M) := by
      have := min_le_right 1 (δ / (2 * M))
      nlinarith
    have h3 : 2 * (δ / (2 * M) * M) = δ := by field_simp
    linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

def PolarProjectionFixedSubring : Subring K where
  carrier := {z | HasPolarBasisExpansion D L ι z}
  mul_mem' {x y} hx hy := polarExpansion_mul D L ι hι x y hx hy
  one_mem' := by have := polarExpansion_const D L ι 1; rwa [map_one] at this
  add_mem' {x y} hx hy := (polarExpansion_iff_polarProjection_eq D L ι hι _).2 (by
    rw [map_add, (polarExpansion_iff_polarProjection_eq D L ι hι _).1 hx, (polarExpansion_iff_polarProjection_eq D L ι hι _).1 hy])
  zero_mem' := (polarExpansion_iff_polarProjection_eq D L ι hι _).2 (map_zero _)
  neg_mem' {x} hx := (polarExpansion_iff_polarProjection_eq D L ι hι _).2 (by rw [map_neg, (polarExpansion_iff_polarProjection_eq D L ι hι _).1 hx])
end B2
end PadicSections.G.LocalCurveModels
