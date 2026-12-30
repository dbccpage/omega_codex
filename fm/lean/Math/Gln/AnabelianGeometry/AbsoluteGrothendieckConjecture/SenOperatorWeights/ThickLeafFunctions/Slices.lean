import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.PartialDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.ExponentialIndependence

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
open AbsoluteGrothendieck.L0 (es Conv)

def coordinateSlice (i : Fin (m + 1)) (J : Fin (m + 1) →₀ ℕ) (f : PS m CC) : PowerSeries CC :=
  PowerSeries.mk fun n => MvPowerSeries.coeff (J + Finsupp.single i n) f

theorem sl_coeff (i : Fin (m + 1)) (J : Fin (m + 1) →₀ ℕ) (f : PS m CC) (n : ℕ) :
    PowerSeries.coeff n (coordinateSlice i J f) = MvPowerSeries.coeff (J + Finsupp.single i n) f :=
  PowerSeries.coeff_mk _ _

theorem coordinateSlice_sum {ι : Type} (i : Fin (m + 1)) (J : Fin (m + 1) →₀ ℕ) (s : Finset ι) (f : ι → PS m CC) :
    coordinateSlice i J (∑ a ∈ s, f a) = ∑ a ∈ s, coordinateSlice i J (f a) := by
  ext n; simp only [sl_coeff, map_sum]

theorem eq_zero_of_coordinateSlice_eq_zero (i : Fin (m + 1)) {f : PS m CC} (hf : ∀ J : Fin (m + 1) →₀ ℕ, J i = 0 → coordinateSlice i J f = 0) :
    f = 0 := by
  ext I
  have := congrArg (PowerSeries.coeff (I i)) (hf (I.erase i) (Finsupp.erase_same))
  rwa [sl_coeff, Finsupp.erase_add_single] at this

theorem coordinateSlice_converges (hr : ∀ i, 0 < r i) (i : Fin (m + 1)) (J : Fin (m + 1) →₀ ℕ) {g : PS m CC}
    (hg : MvPowerSeries.IsRestricted r g) : Conv (r i) (coordinateSlice i J g) := by
  classical
  unfold MvPowerSeries.IsRestricted at hg
  simp only [finsupp_prod_pow_eq_prod] at hg
  have hinj : Function.Injective fun n : ℕ => J + Finsupp.single i n :=
    fun a b hab => Finsupp.single_injective i (add_left_cancel hab)
  have h2 := (hg.comp hinj.tendsto_cofinite).div_const (∏ k, r k ^ J k)
  rw [zero_div, Nat.cofinite_eq_atTop] at h2
  have hP : (∏ k, r k ^ J k) ≠ 0 := (Finset.prod_pos fun k _ => pow_pos (hr k) _).ne'
  refine h2.congr fun n => ?_
  have e : ∏ k, r k ^ (Finsupp.single i n : Fin (m + 1) →₀ ℕ) k = r i ^ n := by
    rw [Finset.prod_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ i) h)]
    simp
  simp only [Function.comp_apply, sl_coeff]
  rw [prod_pow_multiIndex_add, e]
  field_simp

theorem sl_mul_free (i : Fin (m + 1)) (J : Fin (m + 1) →₀ ℕ) (hJ : J i = 0) {A : PS m CC}
    (hA : ∀ I : Fin (m + 1) →₀ ℕ, I i ≠ 0 → MvPowerSeries.coeff I A = 0) (g : PS m CC) :
    coordinateSlice i J (A * g) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal J,
      PowerSeries.C (MvPowerSeries.coeff q.1 A) * coordinateSlice i q.2 g := by
  classical
  ext n
  simp only [sl_coeff, map_sum, PowerSeries.coeff_C_mul, MvPowerSeries.coeff_mul]
  symm
  refine Finset.sum_of_injOn (fun q => (q.1, q.2 + Finsupp.single i n)) ?_ ?_ ?_ fun q _ => rfl
  · intro a _ b _ hab
    simp only [Prod.mk.injEq, add_left_inj] at hab
    exact Prod.ext hab.1 hab.2
  · intro q hq
    simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
    rw [← hq, add_assoc]
  · intro q hq hn
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    by_cases h1 : q.1 i = 0
    · exfalso
      apply hn
      have h2 : q.2 i = n := by
        have := congrArg (fun I => I i) hq
        simpa [h1, hJ] using this
      have h3 : q.2.erase i + Finsupp.single i n = q.2 := by rw [← h2, Finsupp.erase_add_single]
      refine ⟨(q.1, q.2.erase i), ?_, by simp [h3]⟩
      simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]
      exact add_right_cancel (b := Finsupp.single i n) (by rw [add_assoc, h3, hq])
    · rw [hA _ h1, zero_mul]

theorem sl_mul_ex [CharZero CC] (i : Fin (m + 1)) (J : Fin (m + 1) →₀ ℕ) (hJ : J i = 0) (c : CC)
    (g : PS m CC) : coordinateSlice i J (ex (Pi.single i c) * g) = es c * coordinateSlice i J g := by
  classical
  ext n
  simp only [sl_coeff, PowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  symm
  refine Finset.sum_of_injOn (fun q => (Finsupp.single i q.1, J + Finsupp.single i q.2)) ?_ ?_ ?_ fun q _ => ?_
  · intro a _ b _ hab
    simp only [Prod.mk.injEq, add_right_inj] at hab
    exact Prod.ext (Finsupp.single_injective i hab.1) (Finsupp.single_injective i hab.2)
  · intro q hq
    simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
    rw [← hq, Finsupp.single_add]; abel
  · intro q hq hn
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    by_cases h1 : ∀ k, k ≠ i → q.1 k = 0
    · exfalso
      apply hn
      have h2 : Finsupp.single i (q.1 i) = q.1 := by
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [h1 k hk, Ne.symm hk]
      have h3 : q.1 i + q.2 i = n := by
        have := congrArg (fun I => I i) hq
        simpa [hJ] using this
      refine ⟨(q.1 i, q.2 i), by simpa using h3, Prod.ext h2 ?_⟩
      refine add_left_cancel (a := q.1) ?_
      rw [hq, ← h3, Finsupp.single_add, h2]
      show q.1 + (J + Finsupp.single i (q.2 i)) = _
      abel
    · simp only [not_forall] at h1
      obtain ⟨k, hk, h1⟩ := h1
      rw [GaussPointLeaf.coeff_expSeries, Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, h1]), zero_mul]
  · congr 1
    rw [GaussPointLeaf.coeff_expSeries, Finset.prod_eq_single i (fun k _ hk => by simp [Ne.symm hk])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp [es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
