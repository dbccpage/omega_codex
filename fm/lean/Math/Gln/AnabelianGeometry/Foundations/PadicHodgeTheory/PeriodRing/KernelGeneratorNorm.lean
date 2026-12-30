import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.UniformizerSeparated
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

section S
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R)

theorem exists_norm_eq_norm_uniformizer_pow (a : D.A) (h0 : (a : R) ≠ 0) : ∃ n : ℕ, ‖(a : R)‖ = ‖(ϖ : ℂ_[l])‖ ^ n := by
  have hv := norm_uniformizer_pos_and_lt_one D
  obtain ⟨i, hi⟩ := (D.nr a).2.1 h0
  have ha1 := periodRing_norm_coe_le_one D a
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · exact ⟨n, by simpa using hi⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, by simpa using hi⟩
    · exfalso
      have : 1 < ‖(ϖ : ℂ_[l])‖ ^ (-(n : ℤ)) := one_lt_zpow_of_neg₀ hv.1 hv.2 (by omega)
      linarith

theorem pr_periodRingUniformizer : D.pr (PeriodRingUniformizer D) = 0 :=
  (D.str.2.1 _).2 ⟨1, D.A.one_mem, by simp [PeriodRingUniformizer]⟩

theorem norm_sharp_neg₂ (x : B) : ‖sh (-x)‖ = ‖sh x‖ := by
  have h1 : sh (-1) * sh (-1) = 1 := by rw [← map_mul]; simp
  have h2 : ‖sh (-1)‖ = 1 := by
    have := congrArg norm h1
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (sh (-1))]
  rw [show -x = -1 * x by ring, map_mul, norm_mul, h2, one_mul]

theorem span_eq_span_pair_uniformizer_sub_teichmuller (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (t : O) (ht : sh t = ϖ) :
    Ideal.span {b : D.A | ‖sh (D.pr b)‖ ≤ ‖(ϖ : ℂ_[l])‖} = Ideal.span {PeriodRingUniformizer D, PeriodRingUniformizer D - te t} := by
  have hv := norm_uniformizer_pos_and_lt_one D
  have hteP : ∀ b, D.pr (te b) = b := fun b => (hB.1 b).1
  obtain ⟨θ₀, T⟩ := D.uf.2.1
  have hsht : ‖sh (t : B)‖ = ‖(ϖ : ℂ_[l])‖ := by rw [ht]
  have ht0 : (t : B) ≠ 0 := by
    intro h; rw [h, map_zero, norm_zero] at hsht; linarith [hv.1]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro b hb
    have hb' : ‖sh (D.pr b)‖ ≤ ‖(ϖ : ℂ_[l])‖ := hb
    have hc : (D.pr b : B) / t ∈ O := by
      rw [T.mem, map_div₀, norm_div, hsht, div_le_one hv.1]; exact hb'
    have hpr : D.pr (b - te t * te ⟨_, hc⟩) = 0 := by
      rw [map_sub, map_mul, hteP, hteP]
      apply Subtype.ext
      simp [mul_div_cancel₀ _ ht0]
    obtain ⟨d, hd⟩ := periodRingUniformizer_dvd_of_pr_eq_zero D _ hpr
    rw [SetLike.mem_coe, Ideal.mem_span_pair]
    refine ⟨te ⟨_, hc⟩ + d, -te ⟨_, hc⟩, ?_⟩
    have : b = te t * te ⟨_, hc⟩ + PeriodRingUniformizer D * d := by rw [← hd]; ring
    linear_combination (-1 : D.A) * this
  · rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | hx
    · apply Ideal.subset_span
      show ‖sh (D.pr (PeriodRingUniformizer D))‖ ≤ _
      rw [pr_periodRingUniformizer]; simp [hv.1.le]
    · rw [Set.mem_singleton_iff] at hx; subst hx
      apply Ideal.subset_span
      show ‖sh (D.pr (PeriodRingUniformizer D - te t))‖ ≤ _
      rw [map_sub, pr_periodRingUniformizer, hteP, zero_sub]
      have : ((-t : O) : B) = -(t : B) := by simp
      rw [this, norm_sharp_neg₂, hsht]

end S

section S4
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R)

theorem norm_uniformizer_sub_teichmuller_mul (hMi : RegularSequenceIdealPowers) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (t : O) (ht : sh t = ϖ) :
    ∀ a : D.A, ‖(((PeriodRingUniformizer D - te t) * a : D.A) : R)‖ = ‖(ϖ : ℂ_[l])‖ * ‖(a : R)‖ := by
  have hv := norm_uniformizer_pos_and_lt_one D
  have hteP : ∀ b, D.pr (te b) = b := fun b => (hB.1 b).1
  set π := PeriodRingUniformizer D with hπ
  set ξ := π - te t with hξ
  have hJ := span_eq_span_pair_uniformizer_sub_teichmuller D te θ hB t ht
  have hid : ∀ (a : D.A) n, ‖(a : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ n ↔ a ∈ (Ideal.span {π, ξ}) ^ n := by
    intro a n; rw [← hJ]; exact D.idl a n
  have hker : ∀ a : D.A, D.pr a = 0 ↔ π ∣ a := by
    intro a; constructor
    · exact periodRingUniformizer_dvd_of_pr_eq_zero D a
    · rintro ⟨d, rfl⟩; rw [map_mul, pr_periodRingUniformizer, zero_mul]
  have hnz : ∀ a : D.A, π * a = 0 → a = 0 := by
    intro a h
    have h1 : ‖((π * a : D.A) : R)‖ = ‖(ϖ : ℂ_[l])‖ * ‖(a : R)‖ := norm_scalar_mul_periodRing D ϖ a
    rw [h] at h1
    have : ‖(a : R)‖ = 0 := by
      have h2 : ‖(ϖ : ℂ_[l])‖ * ‖(a : R)‖ = 0 := by rw [← h1]; simp
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith [hv.1]
      · exact h3
    exact Subtype.ext (by simpa using this)
  have hprT : D.pr ξ ≠ 0 := by
    rw [hξ, map_sub, pr_periodRingUniformizer, hteP, zero_sub, neg_ne_zero]
    intro h0
    have : sh (t : B) = 0 := by rw [h0]; simp
    rw [ht] at this
    have h3 := hv.1; rw [this, norm_zero] at h3; exact lt_irrefl _ h3
  have hM := (hMi D.A O D.pr π ξ hker hnz hprT).1
  have up : ∀ (a : D.A) n, ‖(a : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ n → ‖((ξ * a : D.A) : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (n + 1) := by
    intro a n h
    apply (hid _ (n + 1)).2
    rw [pow_succ']
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) ((hid a n).1 h)
  have down : ∀ (a : D.A) n, ‖((ξ * a : D.A) : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (n + 1) → ‖(a : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ n := by
    intro a n h
    exact (hid a n).2 (hM n a (Or.inr ((hid _ _).1 h)))
  have hpw : ∀ m n : ℕ, ‖(ϖ : ℂ_[l])‖ ^ m ≤ ‖(ϖ : ℂ_[l])‖ ^ n ↔ n ≤ m :=
    fun m n => pow_le_pow_iff_right_of_lt_one₀ hv.1 hv.2
  intro a
  by_cases ha0 : (a : R) = 0
  · have : ((ξ * a : D.A) : R) = 0 := by simp [ha0]
    rw [this, ha0]; simp
  obtain ⟨n, hn⟩ := exists_norm_eq_norm_uniformizer_pow D a ha0
  by_cases hx0 : ((ξ * a : D.A) : R) = 0
  · exfalso
    have := down a (n + 1) (by rw [hx0, norm_zero]; positivity)
    rw [hn, hpw] at this; omega
  obtain ⟨m, hm⟩ := exists_norm_eq_norm_uniformizer_pow D _ hx0
  have h1 := up a n hn.le
  rw [hm, hpw] at h1
  cases m with
  | zero => omega
  | succ j =>
    have h2 := down a j hm.le
    rw [hn, hpw] at h2
    have : j = n := by omega
    subst this
    rw [hm, hn, pow_succ']

end S4
end PadicSections.G.HilbertFormsHodgeTate
