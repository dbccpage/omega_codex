import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.BoundedCoordinates.LaurentIndependence
import Gln.AnabelianGeometry.Foundations.Curves.BoundedCoordinates.Statements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

theorem GrdNineCCutB_pow {L : Type} [Field L] {z : L} (hz : z ≠ 0) (n k : ℕ) :
    (n ≤ k → z ^ n * z⁻¹ ^ k = z⁻¹ ^ (k - n)) ∧ (k ≤ n → z ^ n * z⁻¹ ^ k = z ^ (n - k)) := by
  constructor
  · intro h
    rw [show k = n + (k - n) by omega, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow,
      one_mul, Nat.add_sub_cancel_left]
  · intro h
    rw [show n = k + (n - k) by omega, pow_add, mul_comm (z ^ k), mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hz, one_pow, mul_one, Nat.add_sub_cancel_left]

theorem GrdNineCLatCut_of (hB : IntegralClosurePolynomialBasis) (hC : IntegralBasisBoundedCoordinates)
    (hSh : IntegralMulInvPowIntegral) : GaussLatticeDecomposition := by
  intro k₁ L _ _ _ p O z hS
  have hz0 : z ≠ 0 := fun h => hS.2.2.2.2.2.1 (h ▸ isAlgebraic_zero)
  obtain ⟨d, e, he, hspan, hind⟩ := hB k₁ L p O z hS
  obtain ⟨a₀, ha₀, hcoef⟩ := hC k₁ L p O z hS d e he hspan hind
  choose N hN using fun j => hSh k₁ L z hz0 (e j) (he j).1
  set M := Finset.univ.sup N with hMdef
  have hzinvS : z⁻¹ ∈ integralGaussSubring O z z⁻¹ :=
    ⟨self_mem_adjoinIntegralClosure z⁻¹, fun W hW => gauss_parameter_inv_mem hW⟩
  have hzS : z ∈ integralGaussSubring O z z := ⟨self_mem_adjoinIntegralClosure z, fun W hW => gauss_parameter_mem hW⟩
  have heB' : ∀ j k, M ≤ k → e j * z⁻¹ ^ k ∈ integralGaussSubring O z z⁻¹ := by
    intro j k hk
    have hNj : N j ≤ k := (Finset.le_sup (f := N) (Finset.mem_univ j)).trans hk
    refine ⟨?_, fun W hW => W.mul_mem _ _ ((he j).2 W hW) (W.pow_mem (gauss_parameter_inv_mem hW) _)⟩
    have e1 : e j * z⁻¹ ^ k = (e j * z⁻¹ ^ N j) * z⁻¹ ^ (k - N j) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hNj]
    rw [e1]
    exact GrdNineCGlue_A_mul _ (hN j) (GrdNineCGlue_A_pow _ (self_mem_adjoinIntegralClosure z⁻¹) _)
  let v : Fin d × Fin M → L := fun jm => e jm.1 * z⁻¹ ^ ((jm.2 : ℕ) + 1)
  have hv : LinearIndependent k₁ v := GrdNineCCutA_indep z hz0 e hind
  refine ⟨a₀, ha₀, d * M, v ∘ finProdFinEquiv.symm, hv.comp _ finProdFinEquiv.symm.injective, ?_⟩
  rintro y hy ⟨u, hu, u', hu', hyu⟩
  obtain ⟨K, hK⟩ := hSh k₁ L z⁻¹ (inv_ne_zero hz0) u' hu'
  rw [inv_inv] at hK
  set x := z ^ K * y with hx
  have hxA : x ∈ adjoinIntegralClosure (k₁ := k₁) z := by
    have e1 : x = z ^ K * u + u' * z ^ K := by rw [hx, hyu]; ring
    rw [e1]
    exact GrdNineCGlue_A_add _ (GrdNineCGlue_A_mul _ (GrdNineCGlue_A_pow _ (self_mem_adjoinIntegralClosure z) _) hu) hK
  have hxB : x ∈ gaussIntegralClosure O z :=
    ⟨hxA, fun W hW => W.mul_mem _ _ (W.pow_mem (gauss_parameter_mem hW) _) (hy W hW)⟩
  obtain ⟨P, hP⟩ := hspan x hxA
  have hPc := hcoef P (hP ▸ hxB)
  set Nn := K + ∑ j, (P j).natDegree + 1 with hNn
  have hdeg : ∀ j, (P j).natDegree < Nn := by
    intro j
    have := Finset.single_le_sum (f := fun j => (P j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    omega
  let tm : Fin d → ℕ → L := fun j n =>
    algebraMap k₁ L ((a₀ : k₁) * (P j).coeff n) * (z ^ n * z⁻¹ ^ K) * e j
  have hay : algebraMap k₁ L (a₀ : k₁) * y = ∑ j, ∑ n ∈ Finset.range Nn, tm j n := by
    have e1 : y = z⁻¹ ^ K * x := by
      rw [hx, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hz0, one_pow, one_mul]
    rw [e1, hP, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.aeval_eq_sum_range' (hdeg j), Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [tm, Algebra.smul_def, map_mul]
    ring
  have hsplit : ∀ j n, tm j n = (if K ≤ n then tm j n else 0) +
      (if n < K ∧ M < K - n then tm j n else 0) + (if n < K ∧ K - n ≤ M then tm j n else 0) := by
    intro j n
    by_cases h1 : K ≤ n
    · rw [if_pos h1, if_neg (by omega), if_neg (by omega)]; ring
    · by_cases h2 : M < K - n
      · rw [if_neg h1, if_pos ⟨by omega, h2⟩, if_neg (by omega)]; ring
      · rw [if_neg h1, if_neg (by omega), if_pos ⟨by omega, by omega⟩]; ring
  let cO : Fin d → Fin M → O := fun j m =>
    if h : (m : ℕ) + 1 ≤ K then ⟨(a₀ : k₁) * (P j).coeff (K - ((m : ℕ) + 1)), hPc j _⟩ else 0
  have hmid : ∀ j, ∑ n ∈ Finset.range Nn, (if n < K ∧ K - n ≤ M then tm j n else 0) =
      ∑ m : Fin M, algebraMap k₁ L (cO j m : k₁) * v (j, m) := by
    intro j
    have hR : ∑ m : Fin M, algebraMap k₁ L (cO j m : k₁) * v (j, m) =
        ∑ m ∈ Finset.range M, (if m + 1 ≤ K then
          algebraMap k₁ L ((a₀ : k₁) * (P j).coeff (K - (m + 1))) * (e j * z⁻¹ ^ (m + 1)) else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [cO, v]
      split_ifs with h
      · rfl
      · simp
    rw [hR, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun n => K - 1 - n) (fun m => K - 1 - m) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      have e1 : K - (K - 1 - n + 1) = n := by omega
      have e2 : K - 1 - n + 1 = K - n := by omega
      have e3 : K - (K - n) = n := by omega
      simp only [tm, e2, e3, (GrdNineCCutB_pow hz0 n K).1 hn.2.1.le]
      ring
  refine ⟨∑ j, ∑ n ∈ Finset.range Nn, (if K ≤ n then tm j n else 0), ?_,
    ∑ j, ∑ n ∈ Finset.range Nn, (if n < K ∧ M < K - n then tm j n else 0), ?_,
    fun l => cO (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2, ?_⟩
  · refine (integralGaussSubring O z z).sum_mem fun j _ => (integralGaussSubring O z z).sum_mem fun n _ => ?_
    split_ifs with h
    · show algebraMap k₁ L ((a₀ : k₁) * (P j).coeff n) * (z ^ n * z⁻¹ ^ K) * e j ∈ integralGaussSubring O z z
      rw [(GrdNineCCutB_pow hz0 n K).2 h]
      exact (integralGaussSubring O z z).mul_mem ((integralGaussSubring O z z).mul_mem
        (GrdNineCIdD_cS O z z ⟨_, hPc j n⟩) ((integralGaussSubring O z z).pow_mem hzS _)) (he j)
    · exact (integralGaussSubring O z z).zero_mem
  · refine (integralGaussSubring O z z⁻¹).sum_mem fun j _ => (integralGaussSubring O z z⁻¹).sum_mem fun n _ => ?_
    split_ifs with h
    · show algebraMap k₁ L ((a₀ : k₁) * (P j).coeff n) * (z ^ n * z⁻¹ ^ K) * e j ∈ integralGaussSubring O z z⁻¹
      rw [(GrdNineCCutB_pow hz0 n K).1 h.1.le, mul_assoc, mul_comm (z⁻¹ ^ (K - n))]
      exact (integralGaussSubring O z z⁻¹).mul_mem (GrdNineCIdD_cS O z z⁻¹ ⟨_, hPc j n⟩) (heB' j _ h.2.le)
    · exact (integralGaussSubring O z z⁻¹).zero_mem
  · rw [hay]
    have e3 : ∑ j, ∑ n ∈ Finset.range Nn, tm j n =
        ∑ j, ∑ n ∈ Finset.range Nn, (if K ≤ n then tm j n else 0) +
        ∑ j, ∑ n ∈ Finset.range Nn, (if n < K ∧ M < K - n then tm j n else 0) +
        ∑ j, ∑ n ∈ Finset.range Nn, (if n < K ∧ K - n ≤ M then tm j n else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => hsplit j n
    rw [e3]
    congr 1
    rw [Finset.sum_congr rfl fun j _ => hmid j]
    rw [← Fintype.sum_prod_type' (fun j m => algebraMap k₁ L (cO j m : k₁) * v (j, m))]
    exact (Equiv.sum_comp finProdFinEquiv.symm
      (fun jm : Fin d × Fin M => algebraMap k₁ L (cO jm.1 jm.2 : k₁) * v jm)).symm

end G
end PadicSections
