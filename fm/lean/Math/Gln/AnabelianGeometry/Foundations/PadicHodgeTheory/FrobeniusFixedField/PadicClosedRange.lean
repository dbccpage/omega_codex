import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusFixedField.FrobeniusOnSeries
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.CyclotomicAction
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
namespace PadicTeichmullerRoots
open PadicSections.G.SectionDatumSenTheory LtL_P2_A LtL_P4_T TeichmullerExpansionApprox

theorem teichmuller_expansion_unique {l : ℕ} [Fact l.Prime] (g : ℕ) (hg : 0 < g) (d d' : ℕ → ℂ_[l]) (hd : ∀ n, d n ^ (l ^ g) = d n)
    (hd' : ∀ n, d' n ^ (l ^ g) = d' n) (x : ℂ_[l]) (h1 : HasSum (fun n => (l : ℂ_[l]) ^ n * d n) x)
    (h2 : HasSum (fun n => (l : ℂ_[l]) ^ n * d' n) x) : ∀ n, d n = d' n := by
  have hQ2 : 2 ≤ l ^ g := le_trans (Fact.out : l.Prime).two_le (Nat.le_self_pow hg.ne' l)
  have hL := norm_prime_padicComplex_lt_one₇ l
  have hLp := norm_prime_padicComplex_pos l
  set z : ℕ → ℂ_[l] := fun n => (l : ℂ_[l]) ^ n * (d n - d' n) with hz
  have hzs : HasSum z 0 := by
    have e : z = fun b => (l : ℂ_[l]) ^ b * d b - (l : ℂ_[l]) ^ b * d' b := by funext b; simp only [hz]; ring
    rw [e]; simpa using h1.sub h2
  have hzn : ∀ n, ‖z n‖ ≤ ‖(l : ℂ_[l])‖ ^ n := fun n => by
    simp only [hz]; rw [norm_mul, norm_pow]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (unit_of_pow _ _ hQ2 (hd n))
      (by rw [norm_neg]; exact unit_of_pow _ _ hQ2 (hd' n)))
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hz0 : ∀ m < n, z m = 0 := fun m hm => by simp only [hz]; rw [ih m hm, sub_self, mul_zero]
    have hb : ‖z n‖ ≤ ‖(l : ℂ_[l])‖ ^ (n + 1) := by
      have ht := hzs.tendsto_sum_nat
      have hev : ∀ᶠ M in atTop, ‖z n‖ ≤ max ‖∑ m ∈ Finset.range M, z m‖ (‖(l : ℂ_[l])‖ ^ (n + 1)) := by
        refine eventually_atTop.2 ⟨n + 1, fun M hM => ?_⟩
        have e : ∑ m ∈ Finset.range M, z m = z n + ∑ m ∈ Finset.Ico (n + 1) M, z m := by
          rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le n) (by omega : n ≤ M),
            ← Finset.sum_Ico_consecutive _ (Nat.le_succ n) (by omega : n + 1 ≤ M)]
          have : ∑ m ∈ Finset.Ico 0 n, z m = 0 := Finset.sum_eq_zero fun m hm => hz0 m (Finset.mem_Ico.mp hm).2
          rw [this, zero_add, Nat.Ico_succ_singleton, Finset.sum_singleton]
        have hrest : ‖∑ m ∈ Finset.Ico (n + 1) M, z m‖ ≤ ‖(l : ℂ_[l])‖ ^ (n + 1) :=
          sum_bd _ _ _ (by positivity) fun m hm =>
            (hzn m).trans (pow_le_pow_of_le_one hLp.le hL.le (Finset.mem_Ico.mp hm).1)
        have e2 : z n = ∑ m ∈ Finset.range M, z m + -(∑ m ∈ Finset.Ico (n + 1) M, z m) := by rw [e]; ring
        rw [e2]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl ?_)
        rw [norm_neg]; exact hrest
      by_contra hc
      push Not at hc
      have hpos : 0 < ‖z n‖ - ‖(l : ℂ_[l])‖ ^ (n + 1) := by linarith
      have h3 := (tendsto_norm_zero.comp ht).eventually (gt_mem_nhds hpos)
      obtain ⟨M, hM⟩ := (hev.and h3).exists
      simp only [Function.comp] at hM
      have := hM.1
      rcases le_total ‖∑ m ∈ Finset.range M, z m‖ (‖(l : ℂ_[l])‖ ^ (n + 1)) with h | h
      · rw [max_eq_right h] at this; linarith
      · rw [max_eq_left h] at this; linarith [hM.2, pow_nonneg hLp.le (n + 1)]
    have hzn' : ‖z n‖ = ‖(l : ℂ_[l])‖ ^ n * ‖d n - d' n‖ := by simp only [hz]; rw [norm_mul, norm_pow]
    rw [hzn', pow_succ] at hb
    have hlt : ‖d n - d' n‖ < 1 := by
      have := le_of_mul_le_mul_left hb (pow_pos hLp n)
      linarith
    by_contra hne
    rw [norm_sub_teichmuller_eq_one g hg _ _ (hd n) (hd' n) hne] at hlt
    exact lt_irrefl _ hlt

theorem mem_range_padic_of_pow_prime_eq_self {l : ℕ} [Fact l.Prime] (x : ℂ_[l]) (hx : x ^ l = x) : ∃ a : ℚ_[l], x = algebraMap ℚ_[l] ℂ_[l] a := by
  classical
  have hl := (Fact.out : l.Prime)
  set F : Polynomial ℤ_[l] := Polynomial.X ^ l - Polynomial.X with hF
  have hder : ∀ a : ℤ_[l], Polynomial.aeval a (Polynomial.derivative F) = (l : ℤ_[l]) * a ^ (l - 1) - 1 := by
    intro a; simp [hF, Polynomial.derivative_X_pow]
  have hlt1 : ‖(l : ℤ_[l])‖ < 1 := by
    rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hl.one_lt)
  have hder1 : ∀ a : ℤ_[l], ‖Polynomial.aeval a (Polynomial.derivative F)‖ = 1 := by
    intro a; rw [hder]
    have h1 : ‖(l : ℤ_[l]) * a ^ (l - 1)‖ < 1 :=
      lt_of_le_of_lt (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one a))) hlt1
    have e : (l : ℤ_[l]) * a ^ (l - 1) - 1 = -1 + (l : ℤ_[l]) * a ^ (l - 1) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, norm_one]; exact (ne_of_gt h1)),
      norm_neg, norm_one, max_eq_left h1.le]
  have hroot : ∀ a : ℕ, ∃ z : ℤ_[l], Polynomial.aeval z F = 0 ∧ ‖z - (a : ℤ_[l])‖ < 1 := by
    intro a
    have hFa : ‖Polynomial.aeval (a : ℤ_[l]) F‖ < ‖Polynomial.aeval (a : ℤ_[l]) (Polynomial.derivative F)‖ ^ 2 := by
      rw [hder1, one_pow]
      have e : Polynomial.aeval (a : ℤ_[l]) F = (((a : ℤ) ^ l - a : ℤ) : ℤ_[l]) := by simp [hF]
      rw [e, PadicInt.norm_int_lt_one_iff_dvd]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 (by push_cast; rw [ZMod.pow_card, sub_self])
    obtain ⟨z, hz, hz2, -⟩ := hensels_lemma hFa
    rw [hder1] at hz2
    exact ⟨z, hz, hz2⟩
  choose zr hzr hzd using hroot
  set w : ℕ → ℂ_[l] := fun a => algebraMap ℚ_[l] ℂ_[l] (zr a : ℚ_[l]) with hw
  have hwr : ∀ a, w a ^ l = w a := fun a => by
    have h := hzr a
    simp only [hF, map_sub, map_pow, Polynomial.aeval_X] at h
    have h' : (zr a) ^ l = zr a := sub_eq_zero.mp h
    simp only [hw]; rw [← map_pow]; congr 1; exact_mod_cast congrArg (fun z : ℤ_[l] => (z : ℚ_[l])) h'
  have hinj : Set.InjOn w (Finset.range l : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have hzz : zr a = zr b := by
      simp only [hw] at hab
      exact Subtype.ext ((algebraMap ℚ_[l] ℂ_[l]).injective hab)
    have hn : ‖((a : ℤ) - b : ℤ_[l])‖ < 1 := by
      have e : ((a : ℤ) - b : ℤ_[l]) = -(zr a - (a : ℤ_[l])) + (zr b - (b : ℤ_[l])) := by rw [hzz]; push_cast; ring
      rw [e]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (by rw [norm_neg]; exact hzd a) (hzd b))
    have hn' : ‖(((a : ℤ) - b : ℤ) : ℤ_[l])‖ < 1 := by push_cast; exact hn
    rw [PadicInt.norm_int_lt_one_iff_dvd] at hn'
    have : ((a : ℤ) - b).natAbs < l := by omega
    have h0 : (a : ℤ) - b = 0 := by
      rcases hn' with ⟨c, hc⟩
      by_contra hne
      have : l ≤ ((a : ℤ) - b).natAbs := by
        rw [hc, Int.natAbs_mul]
        have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hne hc
        rw [Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hc0)
      omega
    omega
  by_contra hnot
  push Not at hnot
  set S := (Finset.range l).image w with hS
  have hxS : x ∉ S := by
    intro h; obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h; exact hnot (zr a : ℚ_[l]) ha.symm
  set P : Polynomial ℂ_[l] := Polynomial.X ^ l - Polynomial.X with hP
  have hdeg : P.natDegree = l := by
    rw [hP, Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hl.one_lt]
  have hP0 : P ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hdeg; exact hl.ne_zero hdeg.symm
  have hsub : insert x S ⊆ P.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot, hP]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [hx, sub_self]
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy; rw [hwr, sub_self]
  have hc1 : (insert x S).card = l + 1 := by
    rw [Finset.card_insert_of_notMem hxS, hS, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hc2 := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  omega

theorem isClosed_range_algebraMap_padic (l : ℕ) [Fact l.Prime] : IsClosed (Set.range (algebraMap ℚ_[l] ℂ_[l])) :=
  (G0_A_qiso l).isClosedEmbedding.isClosed_range
end PadicTeichmullerRoots
end PadicSections.G.LocalCurveModels
