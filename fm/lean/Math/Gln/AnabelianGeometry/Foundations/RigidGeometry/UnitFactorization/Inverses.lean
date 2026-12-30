import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.UnitFactorization.Monomials
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem norm_le_of_hasSum_of_isUltrametricDist {S : Type} [NormedCommRing S] (hS : IsUltrametricDist S) {ι : Type} {f : ι → S} {s : S}
    (h : HasSum f s) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C) : ‖s‖ ≤ C := by
  have hcl : IsClosed {x : S | ‖x‖ ≤ C} := isClosed_le continuous_norm continuous_const
  exact hcl.mem_of_tendsto h (Eventually.of_forall fun t => ultrametric_norm_finset_sum_le₂ hS t f C hC fun i _ => hf i)
theorem exists_bound_lt_one_of_tendsto_zero (g : ℤ → ℝ) (h1 : Tendsto g atBot (𝓝 0)) (h2 : Tendsto g atTop (𝓝 0)) (hlt : ∀ i, g i < 1) :
    ∃ C < 1, ∀ i, g i ≤ C := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (h1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨b, hb⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  by_cases hne : (Finset.Icc a b).Nonempty
  · obtain ⟨m, _, hmax⟩ := Finset.exists_max_image (Finset.Icc a b) g hne
    refine ⟨max (1/2) (g m), max_lt (by norm_num) (hlt m), fun i => ?_⟩
    by_cases hi : i ∈ Finset.Icc a b
    · exact le_max_of_le_right (hmax i hi)
    · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
      rcases hi with hi | hi
      · exact le_max_of_le_left (ha i hi.le).le
      · exact le_max_of_le_left (hb i hi.le).le
  · refine ⟨1/2, by norm_num, fun i => ?_⟩
    by_cases hia : i ≤ a
    · exact (ha i hia).le
    · have : b ≤ i := by
        by_contra h
        exact hne ⟨i, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
      exact (hb i this).le
section L
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {K : Type} [NormedCommRing K] (L : Lr r ℂ_[l] K)
theorem exists_norm_coeff_eq_one_of_mul_eq_one {b c : K} (hbc : b * c = 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (j : Fin (r + 1)) :
    ∃ i, ‖L.co b j i‖ = 1 := by
  by_contra hno
  push Not at hno
  have hlt : ∀ i, ‖L.co b j i‖ < 1 := fun i => lt_of_le_of_ne ((norm_co_le_norm L b j i).trans hb) (hno i)
  have hsum := L.mu b c j 0
  rw [hbc, laurent_coeff_one] at hsum
  simp only [zero_sub, if_true] at hsum
  have tb := ((L.rg (L.co b)).1 ⟨b, rfl⟩).2 j
  have tc := ((L.rg (L.co c)).1 ⟨c, rfl⟩).2 j
  have hle1 : ∀ i, ‖L.co b j i * L.co c j (-i)‖ ≤ ‖L.co b j i‖ := fun i => by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ((norm_co_le_norm L c j _).trans hc)
  have hle2 : ∀ i, ‖L.co b j i * L.co c j (-i)‖ ≤ ‖L.co c j (-i)‖ := fun i => by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) ((norm_co_le_norm L b j _).trans hb)
  have t1 : Tendsto (fun i => ‖L.co b j i * L.co c j (-i)‖) atBot (𝓝 0) := by
    have := tb.norm; rw [norm_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun i => norm_nonneg _) hle1
  have t2 : Tendsto (fun i => ‖L.co b j i * L.co c j (-i)‖) atTop (𝓝 0) := by
    have := (tc.comp tendsto_neg_atTop_atBot).norm; rw [norm_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun i => norm_nonneg _) hle2
  obtain ⟨C, hC1, hC⟩ := exists_bound_lt_one_of_tendsto_zero _ t1 t2 fun i => lt_of_le_of_lt (hle1 i) (hlt i)
  have := norm_le_of_hasSum_of_isUltrametricDist L.ul.1 hsum ((norm_nonneg _).trans (hC 0)) hC
  rw [norm_one] at this
  linarith
theorem exists_least_norm_coeff_eq_one_of_mul_eq_one {b c : K} (hbc : b * c = 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (j : Fin (r + 1)) :
    ∃ N, ‖L.co b j N‖ = 1 ∧ ∀ i < N, ‖L.co b j i‖ < 1 := by
  have tb := ((L.rg (L.co b)).1 ⟨b, rfl⟩).2 j
  obtain ⟨a, ha⟩ := eventually_atBot.1 (tb.norm.eventually (gt_mem_nhds (by rw [norm_zero]; norm_num : ‖(0 : ℂ_[l])‖ < 1)))
  obtain ⟨N, hN, hmin⟩ := Int.exists_least_of_bdd (P := fun i => ‖L.co b j i‖ = 1)
    ⟨a, fun z hz => by
      by_contra h; push Not at h
      have := ha z h.le; rw [hz] at this; exact lt_irrefl _ this⟩ (exists_norm_coeff_eq_one_of_mul_eq_one L hbc hb hc j)
  refine ⟨N, hN, fun i hi => lt_of_le_of_ne ((norm_co_le_norm L b j i).trans hb) fun h => ?_⟩
  have := hmin i h; omega
end L
section S
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
theorem exists_inv_mem_rationalSeriesSubring (S : Sv P r) {b c : S.K} (hbc : b * c = 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hP : b ∈ RationalSeriesSubring₃ S) :
    ∃ y ∈ RationalSeriesSubring₃ S, b * y = 1 ∧ ‖y‖ ≤ 1 := by
  choose N hN hlt using fun j => exists_least_norm_coeff_eq_one_of_mul_eq_one S.C.toLr hbc hb hc j
  have hB : ∀ j, ∃ C < 1, ∀ i, (if i < N j then ‖S.C.co b j i‖ else 0) ≤ C := by
    intro j
    have tb := ((S.C.rg (S.C.co b)).1 ⟨b, rfl⟩).2 j
    have t1 : Tendsto (fun i => if i < N j then ‖S.C.co b j i‖ else 0) atBot (𝓝 0) := by
      have := tb.norm; rw [norm_zero] at this
      refine this.congr' (eventually_atBot.2 ⟨N j - 1, fun i hi => ?_⟩)
      show _ = ite _ _ _
      rw [if_pos (by omega)]
    have t2 : Tendsto (fun i => if i < N j then ‖S.C.co b j i‖ else 0) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N j, fun i hi => by show _ = ite _ _ _; rw [if_neg (by omega)]⟩)
    refine exists_bound_lt_one_of_tendsto_zero _ t1 t2 fun i => ?_
    split_ifs with h
    · exact hlt j i h
    · norm_num
  choose C hC1 hC using hB
  set ρ' := Finset.univ.sup' Finset.univ_nonempty C
  have hρ0 : 0 ≤ ρ' := by
    have h0 := hC 0 (N 0)
    rw [if_neg (lt_irrefl _)] at h0
    exact h0.trans (Finset.le_sup' C (Finset.mem_univ 0))
  have hρ1 : ρ' < 1 := (Finset.sup'_lt_iff _).2 fun j _ => hC1 j
  obtain ⟨y, hy, hby, hyn⟩ := exists_inv_mem_coeffSubringSeries S.C k.1.toSubring (isClosed_finiteExtension_padicComplex k) hP N ρ' hρ0 hρ1
    (fun j => ⟨(S.C.co b j (N j))⁻¹, k.1.inv_mem (hP j (N j)),
      mul_inv_cancel₀ (fun h => by have := hN j; rw [h, norm_zero] at this; exact zero_ne_one this),
      by rw [norm_inv, hN j, inv_one]⟩)
    (fun j i => (norm_co_le_norm S.C.toLr b j i).trans hb)
    (fun j i hi => by
      have := hC j i; rw [if_pos hi] at this
      exact this.trans (Finset.le_sup' C (Finset.mem_univ j)))
  exact ⟨y, hy, hby, hyn⟩
theorem coeff_eq_zero_of_mem_B_of_neg₂ {r' : ℕ} {S' : Sv P r'} {S : Sv P r} (W : DoubleSeries S S') {x : W.K} (hx : x ∈ W.C.B) (j : Fin (r' + 1)) {i : ℤ}
    (hi : i < 0) : W.C.co x j i = 0 := by
  have := congrFun (((W.C.ft x).2.1).1 hx) (j, (-i - 1).toNat)
  simp only [po, Pi.zero_apply] at this
  rwa [show -(((-i - 1).toNat : ℤ) + 1) = i by omega] at this
theorem rationalUnitInverses_holds : RationalUnitInverses := by
  intro l f r r' _ k ρ R _ P S S' W β hB hU hn hP
  obtain ⟨z, hzB, hβz, hzn⟩ := hU
  have h0 : ∀ j, ∃ v ∈ RationalSeriesSubring₃ S, W.C.co β j 0 * v = 1 ∧ ‖v‖ ≤ 1 := by
    intro j
    have hmu := W.C.mu β z j 0
    rw [hβz, laurent_coeff_one] at hmu
    simp only [if_true] at hmu
    have hs : HasSum (fun i => W.C.co β j i * W.C.co z j (0 - i)) (W.C.co β j 0 * W.C.co z j (0 - 0)) :=
      hasSum_single 0 fun i hi => by
        rcases lt_or_gt_of_ne hi with h | h
        · rw [coeff_eq_zero_of_mem_B_of_neg₂ W hB j h, zero_mul]
        · rw [coeff_eq_zero_of_mem_B_of_neg₂ W hzB j (by omega : (0 : ℤ) - i < 0), mul_zero]
    have he := hmu.unique hs
    rw [sub_zero] at he
    exact exists_inv_mem_rationalSeriesSubring S he.symm ((norm_co_le_norm W.C.toLr β j 0).trans hn) ((norm_co_le_norm W.C.toLr z j 0).trans hzn) (hP j 0)
  obtain ⟨y, hy, hβy, _⟩ := exists_inv_mem_coeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) hP 0 0 le_rfl zero_lt_one h0
    (fun j i => (norm_co_le_norm W.C.toLr β j i).trans hn)
    (fun j i hi => by rw [coeff_eq_zero_of_mem_B_of_neg₂ W hB j hi, norm_zero])
  exact ⟨y, hy, hβy⟩
end S
end PadicSections.G.LocalCurveModels.Q
