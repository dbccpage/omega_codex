import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.ExponentialRadius

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]

local notation "D" => PowerSeries.derivative (R := CC)

theorem derivative_es_mul (y : CC) (g : PowerSeries CC) :
    D (es y * g) = es y * (D g + PowerSeries.C y * g) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, AbsoluteGrothendieck.W71.Ch.eigensection_derivative_es]; ring

theorem fn_indep (hL : extendsPadicNorm CC p) {r : ℝ} (hr : 0 < r) (n : ℕ) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : s.card ≤ n) (y : ι → CC) (g : ι → PowerSeries CC) (hg : ∀ i ∈ s, Conv r (g i))
    (hy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → expConvergenceRadius p < r * ‖y i - y j‖)
    (h0 : ∑ i ∈ s, es (y i) * g i = 0) : ∀ i ∈ s, g i = 0 := by
  induction n generalizing s y g with
  | zero =>
    intro i hi
    have := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
    simp [this] at hi
  | succ n ih =>
    classical
    by_contra hc
    push_neg at hc
    obtain ⟨i0, hi0, hg0⟩ := hc
    set s' := s.filter (fun i => g i ≠ 0) with hs'
    have hi0' : i0 ∈ s' := Finset.mem_filter.mpr ⟨hi0, hg0⟩
    have hsub : s' ⊆ s := Finset.filter_subset _ _
    have hS : ∑ i ∈ s', es (y i) * g i = 0 := by
      rw [hs', Finset.sum_filter_of_ne]; · exact h0
      intro x _ hx hgx; exact hx (by rw [hgx, mul_zero])
    set t := s'.erase i0 with ht
    set hh : ι → PowerSeries CC := fun i =>
      g i0 * (D (g i) + PowerSeries.C (y i) * g i) - (D (g i0) + PowerSeries.C (y i0) * g i0) * g i with hhdef
    have hDS : ∑ i ∈ s', es (y i) * (D (g i) + PowerSeries.C (y i) * g i) = 0 := by
      have := congrArg D hS
      rw [map_sum, map_zero] at this
      simpa only [derivative_es_mul] using this
    have hT' : ∑ i ∈ s', es (y i) * hh i = 0 := by
      have e : ∑ i ∈ s', es (y i) * hh i = g i0 * ∑ i ∈ s', es (y i) * (D (g i) + PowerSeries.C (y i) * g i) -
          (D (g i0) + PowerSeries.C (y i0) * g i0) * ∑ i ∈ s', es (y i) * g i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [hhdef]; ring
      rw [e, hDS, hS]; ring
    have hT : ∑ i ∈ t, es (y i) * hh i = 0 := by
      rw [← Finset.add_sum_erase s' _ hi0', show hh i0 = 0 by simp only [hhdef]; ring, mul_zero, zero_add] at hT'
      exact hT'
    have htsub : t ⊆ s := (Finset.erase_subset _ _).trans hsub
    have htc : t.card ≤ n := by
      have h1 : t.card = s'.card - 1 := Finset.card_erase_of_mem hi0'
      have h2 := Finset.card_le_card hsub
      have h3 := Finset.card_pos.mpr ⟨i0, hi0'⟩
      omega
    have hconv : ∀ i ∈ t, Conv r (hh i) := by
      intro i hi
      have hgi := hg i (htsub hi)
      have hg0c := hg i0 hi0
      exact fn_conv_sub hr.le (fn_conv_mul hr.le hg0c (fn_conv_add hr.le (fn_conv_deriv hr hgi)
        (fn_conv_mul hr.le (fn_conv_C _) hgi))) (fn_conv_mul hr.le (fn_conv_add hr.le (fn_conv_deriv hr hg0c)
        (fn_conv_mul hr.le (fn_conv_C _) hg0c)) hgi)
    have hz := ih t htc y hh hconv (fun i hi j hj hij => hy i (htsub hi) j (htsub hj) hij) hT
    rcases t.eq_empty_or_nonempty with he | ⟨i1, hi1⟩
    · have hs1 : s' = {i0} := by
        rw [← Finset.insert_erase hi0', ← ht, he]; rfl
      rw [hs1, Finset.sum_singleton] at hS
      exact hg0 ((mul_eq_zero.mp hS).resolve_left (AbsoluteGrothendieck.W71.Ch.eigensection_es_ne_zero _))
    · have hi1s' : i1 ∈ s' := Finset.mem_of_mem_erase hi1
      have hne : i1 ≠ i0 := Finset.ne_of_mem_erase hi1
      have hg1 : g i1 ≠ 0 := (Finset.mem_filter.mp hi1s').2
      have hW : g i0 * D (g i1) - g i1 * D (g i0) = PowerSeries.C (y i0 - y i1) * (g i1 * g i0) := by
        have := hz i1 hi1
        simp only [hhdef] at this
        rw [map_sub]
        linear_combination this
      have hk := fn_key hr (hg i1 (hsub hi1s')) (hg i0 hi0) hg1 hg0 hW
      have hle := mul_norm_le_expConvergenceRadius hL hr hk
      have hfar := hy i0 hi0 i1 (hsub hi1s') hne.symm
      linarith
end
end AbsoluteGrothendieck.W71.Fn
