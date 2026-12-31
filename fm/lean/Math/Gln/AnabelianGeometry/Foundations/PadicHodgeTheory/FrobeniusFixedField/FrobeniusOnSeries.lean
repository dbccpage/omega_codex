import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusFixedField.TeichmullerApproximation
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusFixedField.GeneratingSubring
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
namespace ScalarTeichmullerLimits
open PadicSections.G.SectionDatumSenTheory LtL_P2_A LtL_P4_T TeichmullerExpansionApprox

theorem comp {l q : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) (ϖ : k.1) (hU : HilbertFormsHodgeTate.IsUniformizerWithResiduePower k ϖ q) (g : ℕ) (hg : 0 < g)
    (hT : ∀ c ∈ k.1, ‖c‖ ≤ 1 → ∃ t ∈ k.1, t ^ (l ^ g) = t ∧ ‖c - t‖ ≤ ‖(ϖ : ℂ_[l])‖)
    (e : ℕ) (he : ‖(ϖ : ℂ_[l])‖ ^ e = (l : ℝ)⁻¹) (hkc : IsClosed (k.1 : Set ℂ_[l]))
    (c : ℂ_[l]) (hc : c ∈ k.1) (hc1 : ‖c‖ ≤ 1) :
    ∃ d : ℕ → ℕ → ℂ_[l], (∀ n m, d n m ∈ k.1 ∧ d n m ^ (l ^ g) = d n m) ∧ ∃ cm : ℕ → ℂ_[l],
      (∀ m, cm m ∈ k.1 ∧ HasSum (fun n => (l : ℂ_[l]) ^ n * d n m) (cm m)) ∧
      c = ∑ m ∈ Finset.range e, cm m * (ϖ : ℂ_[l]) ^ m := by
  obtain ⟨d, hd, hN⟩ := expand k ϖ hU g hT e he c hc hc1
  have hQ2 : 2 ≤ l ^ g := le_trans (Fact.out : l.Prime).two_le (Nat.le_self_pow hg.ne' l)
  have hd1 : ∀ n m, ‖d n m‖ ≤ 1 := fun n m => unit_of_pow _ _ hQ2 (hd n m).2
  have hL := norm_prime_padicComplex_lt_one₇ l
  have hLp := norm_prime_padicComplex_pos l
  have hsum : ∀ m, Summable (fun n => (l : ℂ_[l]) ^ n * d n m) := fun m =>
    Summable.of_norm_bounded (summable_geometric_of_lt_one hLp.le hL) (fun n => by
      rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) (hd1 n m))
  refine ⟨d, hd, fun m => ∑' n, (l : ℂ_[l]) ^ n * d n m, fun m => ⟨?_, (hsum m).hasSum⟩, ?_⟩
  · refine hkc.mem_of_tendsto (hsum m).hasSum.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
    exact sum_mem fun n _ => mul_mem (pow_mem (natCast_mem _ l) n) (hd n m).1
  · set S : ℕ → ℂ_[l] := fun N => ∑ n ∈ Finset.range N, (l : ℂ_[l]) ^ n * ∑ m ∈ Finset.range e, d n m * (ϖ : ℂ_[l]) ^ m
    have hS1 : Tendsto S atTop (𝓝 (∑ m ∈ Finset.range e, (∑' n, (l : ℂ_[l]) ^ n * d n m) * (ϖ : ℂ_[l]) ^ m)) := by
      have e1 : S = fun N => ∑ m ∈ Finset.range e, (∑ n ∈ Finset.range N, (l : ℂ_[l]) ^ n * d n m) * (ϖ : ℂ_[l]) ^ m := by
        funext N; simp only [S, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
      rw [e1]
      exact tendsto_finsetSum _ fun m _ => ((hsum m).hasSum.tendsto_sum_nat).mul_const _
    have hS2 : Tendsto S atTop (𝓝 c) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one hLp.le hL)
      obtain ⟨r, -, hr1, hr⟩ := hN N
      have : S N - c = -((l : ℂ_[l]) ^ N * r) := by simp only [S]; rw [hr]; ring
      rw [this, norm_neg, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) hr1
    exact tendsto_nhds_unique hS2 hS1

section AL
open LtL_P4_R
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem alT (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ)
    (φ₃ : (S0 D te).topologicalClosure →+* (S0 D te).topologicalClosure)
    (phi_te_eq_pow : ∀ b (h : (te b : R) ∈ (S0 D te).topologicalClosure), (φ₃ ⟨_, h⟩ : R) = te b ^ l)
    (g : ℕ) (hg : 0 < g) (t : ℂ_[l]) (ht : t ∈ k.1) (htq : t ^ (l ^ g) = t) :
    ∃ h : D.al ⟨t, ht⟩ ∈ (S0 D te).topologicalClosure, (φ₃ ⟨_, h⟩ : R) = D.al ⟨t, ht⟩ ^ l := by
  obtain ⟨b, -, -, hb⟩ := exists_teichmuller_eq_al D te θ hB ⟨t, ht⟩ g hg htq
  refine ⟨hb ▸ te_mem_topologicalClosure D te b, ?_⟩
  have e : (⟨D.al ⟨t, ht⟩, hb ▸ te_mem_topologicalClosure D te b⟩ : (S0 D te).topologicalClosure) = ⟨_, te_mem_topologicalClosure D te b⟩ :=
    Subtype.ext hb.symm
  rw [e, phi_te_eq_pow, hb]

theorem tendsto_al (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (s : ℕ → ℂ_[l]) (hs : ∀ N, s N ∈ k.1) (x : ℂ_[l]) (hx : x ∈ k.1)
    (h : Tendsto s atTop (𝓝 x)) : Tendsto (fun N => D.al ⟨s N, hs N⟩) atTop (𝓝 (D.al ⟨x, hx⟩)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  have e : ∀ N, ‖D.al ⟨s N, hs N⟩ - D.al ⟨x, hx⟩‖ = ‖s N - x‖ * ‖(1 : R)‖ := fun N => by
    rw [norm_al_sub_al]; rfl
  simp only [e]
  simpa using h.mul_const ‖(1 : R)‖

theorem alS (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ)
    (φ₃ : (S0 D te).topologicalClosure →+* (S0 D te).topologicalClosure) (hφc : Continuous φ₃)
    (phi_te_eq_pow : ∀ b (h : (te b : R) ∈ (S0 D te).topologicalClosure), (φ₃ ⟨_, h⟩ : R) = te b ^ l)
    (hkc : IsClosed (k.1 : Set ℂ_[l])) (g : ℕ) (hg : 0 < g)
    (d : ℕ → ℂ_[l]) (hd : ∀ n, d n ∈ k.1 ∧ d n ^ (l ^ g) = d n) (x : ℂ_[l]) (hx : x ∈ k.1)
    (hxs : HasSum (fun n => (l : ℂ_[l]) ^ n * d n) x) :
    ∃ h : D.al ⟨x, hx⟩ ∈ (S0 D te).topologicalClosure, ∃ x' : ℂ_[l], ∃ hx' : x' ∈ k.1,
      (φ₃ ⟨_, h⟩ : R) = D.al ⟨x', hx'⟩ ∧ HasSum (fun n => (l : ℂ_[l]) ^ n * d n ^ l) x' := by
  have hQ2 : 2 ≤ l ^ g := le_trans (Fact.out : l.Prime).two_le (Nat.le_self_pow hg.ne' l)
  have hd1 : ∀ n, ‖d n‖ ≤ 1 := fun n => unit_of_pow _ _ hQ2 (hd n).2
  have hL := norm_prime_padicComplex_lt_one₇ l
  have hLp := norm_prime_padicComplex_pos l
  have hsum' : Summable (fun n => (l : ℂ_[l]) ^ n * d n ^ l) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one hLp.le hL) (fun n => by
      rw [norm_mul, norm_pow, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (hd1 n)))
  set x' := ∑' n, (l : ℂ_[l]) ^ n * d n ^ l with hx'def
  have hP : ∀ N, ∑ n ∈ Finset.range N, (l : ℂ_[l]) ^ n * d n ∈ k.1 := fun N =>
    sum_mem fun n _ => mul_mem (pow_mem (natCast_mem _ l) n) (hd n).1
  have hP' : ∀ N, ∑ n ∈ Finset.range N, (l : ℂ_[l]) ^ n * d n ^ l ∈ k.1 := fun N =>
    sum_mem fun n _ => mul_mem (pow_mem (natCast_mem _ l) n) (pow_mem (hd n).1 l)
  have hx'k : x' ∈ k.1 := hkc.mem_of_tendsto hsum'.hasSum.tendsto_sum_nat (Eventually.of_forall hP')
  choose hT hTφ using fun n => alT D te θ hB φ₃ phi_te_eq_pow g hg (d n) (hd n).1 (hd n).2
  have halP : ∀ N, D.al ⟨_, hP N⟩ = ∑ n ∈ Finset.range N, (l : R) ^ n * D.al ⟨d n, (hd n).1⟩ := fun N => by
    have : (⟨_, hP N⟩ : k.1) = ∑ n ∈ Finset.range N, (l : k.1) ^ n * ⟨d n, (hd n).1⟩ := Subtype.ext (by push_cast; rfl)
    rw [this, map_sum]; simp [map_mul, map_pow, map_natCast]
  have halP' : ∀ N, D.al ⟨_, hP' N⟩ = ∑ n ∈ Finset.range N, (l : R) ^ n * D.al ⟨d n, (hd n).1⟩ ^ l := fun N => by
    have : (⟨_, hP' N⟩ : k.1) = ∑ n ∈ Finset.range N, (l : k.1) ^ n * ⟨d n, (hd n).1⟩ ^ l := Subtype.ext (by push_cast; rfl)
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_pow, map_pow, map_natCast]
  have hmemP : ∀ N, D.al ⟨_, hP N⟩ ∈ (S0 D te).topologicalClosure := fun N => by
    rw [halP]; exact Subring.sum_mem _ fun n _ => Subring.mul_mem _ (Subring.pow_mem _ (natCast_mem _ l) n) (hT n)
  have ht1 := tendsto_al D _ hP x hx hxs.tendsto_sum_nat
  have ht2 := tendsto_al D _ hP' x' hx'k hsum'.hasSum.tendsto_sum_nat
  have hmem : D.al ⟨x, hx⟩ ∈ (S0 D te).topologicalClosure :=
    (Subring.isClosed_topologicalClosure _).mem_of_tendsto ht1 (Eventually.of_forall hmemP)
  refine ⟨hmem, x', hx'k, ?_, hsum'.hasSum⟩
  have hsub : Tendsto (fun N => (⟨_, hmemP N⟩ : (S0 D te).topologicalClosure)) atTop (𝓝 ⟨_, hmem⟩) := by
    rw [tendsto_subtype_rng]; exact ht1
  have h3 := (continuous_subtype_val.tendsto _).comp ((hφc.tendsto _).comp hsub)
  have hφP : ∀ N, ((φ₃ ⟨_, hmemP N⟩ : (S0 D te).topologicalClosure) : R) = D.al ⟨_, hP' N⟩ := fun N => by
    have e : (⟨_, hmemP N⟩ : (S0 D te).topologicalClosure) =
        ∑ n ∈ Finset.range N, (l : (S0 D te).topologicalClosure) ^ n * ⟨_, hT n⟩ := Subtype.ext (by
      show D.al ⟨_, hP N⟩ = _
      rw [halP]; push_cast; rfl)
    rw [e, map_sum, halP']
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_pow, map_natCast]
    push_cast
    rw [hTφ n]
  simp only [Function.comp_def, hφP] at h3
  exact tendsto_nhds_unique h3 ht2
end AL
end ScalarTeichmullerLimits
end PadicSections.G.LocalCurveModels
