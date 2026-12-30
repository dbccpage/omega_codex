import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TruncatedDeterminant.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial

theorem X_pow_dvd_sub_trunc {k : Type} [Field k] (M : ℕ) (f : k[X]) :
    (X : k[X]) ^ (M + 1) ∣ f - PowerSeries.trunc (M + 1) (f : PowerSeries k) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]

theorem trunc_eq_of_X_pow_dvd_sub {k : Type} [Field k] (M : ℕ) (f g : k[X])
    (h : (X : k[X]) ^ (M + 1) ∣ f - g) :
    PowerSeries.trunc (M + 1) (f : PowerSeries k) = PowerSeries.trunc (M + 1) (g : PowerSeries k) := by
  rw [Polynomial.X_pow_dvd_iff] at h
  ext d
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  split_ifs with hd
  · have := h d hd
    rw [Polynomial.coeff_sub, sub_eq_zero] at this
    rw [Polynomial.coeff_coe, Polynomial.coeff_coe, this]
  · rfl

theorem sum_Icc_sum_Ioo_eq_sum_ite_add_le {A : Type} [AddCommMonoid A] (M : ℕ) (f : ℕ → ℕ → A) :
    ∑ i ∈ Finset.Icc 1 M, ∑ a ∈ Finset.Ioo 0 i, f a (i - a) =
      ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M, if a + b ≤ M then f a b else 0 := by
  rw [Finset.sum_sigma', ← Finset.sum_product']
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun q => (q.2, q.1 - q.2)) (fun p => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioo] at hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioo]
    omega
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioo] at hq
    ext <;> simp <;> omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    ext <;> simp
  · intro q hq
    rfl

theorem truncated_det_mapMatrix_sum_mul_key {k : Type} [Field k] {n : ℕ} (M : ℕ) (π : k[X] →+* k[X] ⧸ Ideal.span {(X : k[X]) ^ (M + 1)})
    (hπ : π = Ideal.Quotient.mk _) (N N' : ℕ → Matrix (Fin n) (Fin n) k[X]) :
    π.mapMatrix (∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 M, ((X : k[X]) ^ (i + j)) • (N i * N' j)) =
      π.mapMatrix (∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) • ∑ a ∈ Finset.Ioo 0 i, N a * N' (i - a)) := by
  have hx : ∀ e, M + 1 ≤ e → π ((X : k[X]) ^ e) = 0 := by
    intro e he
    rw [hπ, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact pow_dvd_pow _ he
  have hsm : ∀ (e : ℕ) (Z : Matrix (Fin n) (Fin n) k[X]),
      π.mapMatrix ((X : k[X]) ^ e • Z) = π ((X : k[X]) ^ e) • π.mapMatrix Z := by
    intro e Z; ext u v; simp [RingHom.mapMatrix_apply, Matrix.map_apply]
  simp only [map_sum, Finset.smul_sum, hsm]
  have h1 : (∑ i ∈ Finset.Icc 1 M, ∑ a ∈ Finset.Ioo 0 i,
      π ((X : k[X]) ^ i) • π.mapMatrix (N a * N' (i - a))) =
      ∑ i ∈ Finset.Icc 1 M, ∑ a ∈ Finset.Ioo 0 i,
      (fun a c => π ((X : k[X]) ^ (a + c)) • π.mapMatrix (N a * N' c)) a (i - a) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_Ioo] at ha
    show _ = π ((X : k[X]) ^ (a + (i - a))) • _
    rw [Nat.add_sub_cancel' ha.2.le]
  rw [h1, sum_Icc_sum_Ioo_eq_sum_ite_add_le M (fun a c => π ((X : k[X]) ^ (a + c)) • π.mapMatrix (N a * N' c))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rfl
  · rw [hx _ (by omega), zero_smul]

theorem X_pow_dvd_det_sub_det_mul_det {k : Type} [Field k] {n : ℕ} (M : ℕ) (N N' : ℕ → Matrix (Fin n) (Fin n) k[X]) :
    (X : k[X]) ^ (M + 1) ∣
      (1 + ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) • (N i + N' i + ∑ a ∈ Finset.Ioo 0 i, N a * N' (i - a))).det -
      (1 + ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) • N i).det *
        (1 + ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) • N' i).det := by
  set π : k[X] →+* k[X] ⧸ Ideal.span {(X : k[X]) ^ (M + 1)} := Ideal.Quotient.mk _ with hπ
  rw [← Matrix.det_mul, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  change π _ = π _
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  have e1 : (1 + ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) • N i) *
      (1 + ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) • N' i) =
      1 + ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) • N i + ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) • N' i +
        ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 M, ((X : k[X]) ^ (i + j)) • (N i * N' j) := by
    rw [add_mul, one_mul, mul_add, mul_one, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm, ← pow_add]
    abel
  have e2 : (1 + ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) • (N i + N' i + ∑ a ∈ Finset.Ioo 0 i, N a * N' (i - a))) =
      1 + ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) • N i + ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) • N' i +
        ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) • ∑ a ∈ Finset.Ioo 0 i, N a * N' (i - a) := by
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  rw [e1, e2]
  simp only [map_add]
  rw [truncated_det_mapMatrix_sum_mul_key M π hπ N N']

theorem X_pow_dvd_sub_trunc_mul_trunc {k : Type} [Field k] (M : ℕ) (c a b : k[X])
    (h : (X : k[X]) ^ (M + 1) ∣ c - a * b) :
    (X : k[X]) ^ (M + 1) ∣ c - PowerSeries.trunc (M + 1) (a : PowerSeries k) *
      PowerSeries.trunc (M + 1) (b : PowerSeries k) := by
  have h2 := X_pow_dvd_sub_trunc M a
  have h3 := X_pow_dvd_sub_trunc M b
  have e : c - PowerSeries.trunc (M + 1) (a : PowerSeries k) * PowerSeries.trunc (M + 1) (b : PowerSeries k) =
      (c - a * b) + (a * (b - PowerSeries.trunc (M + 1) (b : PowerSeries k)) +
        (a - PowerSeries.trunc (M + 1) (a : PowerSeries k)) * PowerSeries.trunc (M + 1) (b : PowerSeries k)) := by
    ring
  rw [e]
  exact dvd_add h (dvd_add (dvd_mul_of_dvd_right h3 _) (dvd_mul_of_dvd_left h2 _))

theorem truncDet_mul_holds : TruncatedDetMul := by
  intro k E _ _ _ _ M B B'
  unfold truncatedDeterminant
  have hN : ∀ i, (LinearMap.toMatrix (Module.finBasis k E) (Module.finBasis k E) (operatorSeriesConvolution B B' i)).map C =
      (LinearMap.toMatrix (Module.finBasis k E) (Module.finBasis k E) (B i)).map C +
      (LinearMap.toMatrix (Module.finBasis k E) (Module.finBasis k E) (B' i)).map C +
      ∑ a ∈ Finset.Ioo 0 i, (LinearMap.toMatrix (Module.finBasis k E) (Module.finBasis k E) (B a)).map C *
        (LinearMap.toMatrix (Module.finBasis k E) (Module.finBasis k E) (B' (i - a))).map C := by
    intro i
    simp only [operatorSeriesConvolution, ← RingHom.mapMatrix_apply, map_add, map_sum, LinearMap.toMatrix_mul, map_mul]
  simp only [hN]
  apply trunc_eq_of_X_pow_dvd_sub
  apply X_pow_dvd_sub_trunc_mul_trunc
  exact X_pow_dvd_det_sub_det_mul_det M (fun i => (LinearMap.toMatrix (Module.finBasis k E) (Module.finBasis k E) (B i)).map C)
    (fun i => (LinearMap.toMatrix (Module.finBasis k E) (Module.finBasis k E) (B' i)).map C)

end G
end PadicSections
