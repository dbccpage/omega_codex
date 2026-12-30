import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FiniteTranslateGauge
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Heights.IdeleComponents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerGaugeEstimate
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.GodementJacquet.IdeleLocalComponents (loc one_le_prod' sub_le maxInv_one_eq_one norm_finiteComponent_idele_pos pv_rt_eq_one_of_mem one_le_maxInv_of_pos smallM q_ge)

theorem gauge_bound_finite_places (hB : St_base) (hsim : St_sim) (k : Type) [Field k] [NumberField k] (n : ℕ) (T Sb : Finset (Pl k))
    (b : ∀ v : Pl k, GL (Fin n) (v.adicCompletion k) → ℂ) (r0 : ℕ) (hLg : ∀ v, v ∉ T → v ∉ Sb → IsLocallyGaugeBounded v (b v) r0 1 1)
    (hK1 : ∀ v, v ∉ T → v ∉ Sb → ∀ x ∈ KO v n, b v x = 1) (hL : ∀ v : Pl k, ∃ (r : ℕ) (c B : ℝ), v ∉ T → IsLocallyGaugeBounded v (b v) r c B) :
    ∃ (r : ℕ) (M : (Ad k)ˣ) (B : ℝ), ∀ (y : G k n) (t : Fin n → (Ad k)ˣ) (o : G k n), Uni y → (∀ v, gv v o ∈ KO v n) →
      (∃ j, t j = 1) → (∀ j, ∀ v ∈ T, pv v (t j).val = 1) →
      ‖∏ᶠ v : {v // v ∉ T}, b v.1 (gv v.1 (y * dg t * o))‖ ≤ B * ∏ i : Fin n with i.val + 1 < n, ∏ᶠ v : Pl k, mx ‖pv v (rt t i).val‖ ^ r ∧
      (∏ᶠ v : {v // v ∉ T}, b v.1 (gv v.1 (y * dg t * o)) ≠ 0 → ∀ i : Fin n, i.val + 1 < n → IsIntegralAdele₂ (M.val * (rt t i).val)) := by
  have A := hB.bas k
  have hC := hB.cmp k n
  choose rF cF BF hF using hL
  set R := r0 + ∑ v ∈ Sb, rF v with hR
  have hRg : r0 ≤ R := Nat.le_add_right _ _
  have hRb : ∀ v ∈ Sb, rF v ≤ R := fun v hv =>
    (Finset.single_le_sum (f := rF) (fun _ _ => Nat.zero_le _) hv).trans (Nat.le_add_left _ _)
  obtain ⟨M, hMi, hMS⟩ := smallM A (q_ge hsim k) Sb cF
  refine ⟨n * R, M, ∏ v ∈ Sb, max (BF v) 1, fun y t o hy ho hj hT => ?_⟩
  obtain ⟨j0, hj0⟩ := hj
  set Bv : Pl k → ℝ := fun v => if v ∈ Sb then max (BF v) 1 else 1 with hBv
  set cv : Pl k → ℝ := fun v => if v ∈ Sb then cF v else 1 with hcv
  set Q : Pl k → ℝ := fun v => ∏ i : Fin n with i.val + 1 < n, mx ‖pv v (rt t i).val‖ ^ (n * R) with hQ
  have hloc : ∀ v, v ∉ T → ‖b v (gv v (y * dg t * o))‖ ≤ Bv v * Q v ∧
      (b v (gv v (y * dg t * o)) ≠ 0 → ∀ i : Fin n, i.val + 1 < n → ‖pv v (rt t i).val‖ ≤ cv v) := by
    intro v hvT
    by_cases hvS : v ∈ Sb
    · have := loc (hF v hvT) R (hRb v hvS) y t o hy (ho v) j0 hj0
      simp only [hBv, hcv, if_pos hvS]
      exact this
    · have := loc (hLg v hvT hvS) R hRg y t o hy (ho v) j0 hj0
      rw [max_self] at this
      simp only [hBv, hcv, if_neg hvS]
      exact this
  have hBv1 : ∀ v, 1 ≤ Bv v := fun v => by
    simp only [hBv]; split_ifs
    · exact le_max_right _ _
    · exact le_refl _
  have hQ1 : ∀ v, 1 ≤ Q v := fun v =>
    one_le_prod' _ _ fun i _ => one_le_pow₀ (one_le_maxInv_of_pos (norm_finiteComponent_idele_pos v (rt t i)))
  have hKO : ∀ᶠ v in cofinite, gv v (y * dg t * o) ∈ KO v n := hC.ae _
  have hU : ∀ᶠ v in cofinite, ∀ i : Fin n, ‖pv v (rt t i).val‖ = 1 :=
    Filter.eventually_all.2 fun i => GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation.norm_unit_ae A (rt t i)
  have hF0f := Filter.eventually_cofinite.1 (hKO.and hU)
  set F0 := Sb ∪ hF0f.toFinset with hF0
  have hout : ∀ v, v ∉ F0 → v ∉ Sb ∧ gv v (y * dg t * o) ∈ KO v n ∧ ∀ i, ‖pv v (rt t i).val‖ = 1 := by
    intro v hv
    rw [hF0, Finset.mem_union, not_or] at hv
    have h2 := not_not.1 fun h => hv.2 (hF0f.mem_toFinset.2 h)
    exact ⟨hv.1, h2.1, h2.2⟩
  have hb1 : ∀ v, v ∉ T → v ∉ F0 → b v (gv v (y * dg t * o)) = 1 := by
    intro v hvT hv
    obtain ⟨hS, hK, -⟩ := hout v hv
    exact hK1 v hvT hS _ hK
  set s := F0.subtype (fun v => v ∉ T) with hs
  have hprod : ∏ᶠ v : {v // v ∉ T}, b v.1 (gv v.1 (y * dg t * o)) = ∏ v ∈ s, b v.1 (gv v.1 (y * dg t * o)) := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    rw [Function.mem_mulSupport] at hv
    rw [Finset.mem_coe, hs, Finset.mem_subtype]
    by_contra h
    exact hv (hb1 v.1 v.2 h)
  have hfin : ∀ i : Fin n, ∏ᶠ v : Pl k, mx ‖pv v (rt t i).val‖ ^ (n * R) = ∏ v ∈ F0, mx ‖pv v (rt t i).val‖ ^ (n * R) := by
    intro i
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    rw [Function.mem_mulSupport] at hv
    rw [Finset.mem_coe]
    by_contra h
    exact hv (by rw [(hout v h).2.2 i, maxInv_one_eq_one, one_pow])
  constructor
  · rw [hprod, norm_prod]
    calc ∏ v ∈ s, ‖b v.1 (gv v.1 (y * dg t * o))‖ ≤ ∏ v ∈ s, (Bv v.1 * Q v.1) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => (hloc v.1 v.2).1
      _ = ∏ v ∈ s.map (Function.Embedding.subtype fun v => v ∉ T), (Bv v * Q v) := by
          rw [Finset.prod_map]; simp only [Function.Embedding.coe_subtype]
      _ ≤ ∏ v ∈ F0, (Bv v * Q v) := by
          refine sub_le (fun w hw => ?_) _ fun v _ => one_le_mul_of_one_le_of_one_le (hBv1 v) (hQ1 v)
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hw
          rw [hs, Finset.mem_subtype] at hv
          exact hv
      _ = (∏ v ∈ F0, Bv v) * ∏ v ∈ F0, Q v := Finset.prod_mul_distrib
      _ = (∏ v ∈ Sb, max (BF v) 1) * ∏ i : Fin n with i.val + 1 < n, ∏ᶠ v : Pl k, mx ‖pv v (rt t i).val‖ ^ (n * R) := by
          congr 1
          · simp only [hBv]
            rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 Finset.subset_union_left]
          · simp only [hQ]
            rw [Finset.prod_comm]
            exact Finset.prod_congr rfl fun i _ => (hfin i).symm
  · intro hne i hi v
    rw [map_mul, norm_mul]
    by_cases hvT : v ∈ T
    · rw [pv_rt_eq_one_of_mem t hT hvT i, norm_one, mul_one]; exact hMi v
    · by_cases hvF : v ∈ F0
      · have hmem : (⟨v, hvT⟩ : {v // v ∉ T}) ∈ s := Finset.mem_subtype.2 hvF
        rw [hprod] at hne
        have hc := (hloc v hvT).2 (Finset.prod_ne_zero_iff.1 hne _ hmem) i hi
        by_cases hvS : v ∈ Sb
        · simp only [hcv, if_pos hvS] at hc
          exact (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans (hMS v hvS)
        · simp only [hcv, if_neg hvS] at hc
          exact mul_le_one₀ (hMi v) (norm_nonneg _) hc
      · rw [(hout v hvF).2.2 i, mul_one]; exact hMi v

end GeneralLinearForms.Proofs₂.WhittakerGaugeEstimate
