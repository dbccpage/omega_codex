import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.GrowthOverNumberField
import Gln.GaussianModel.RankTwo.Automorphic.Covers.CharacterExtension

open Filter RamanujanSelberg GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open scoped Classical

theorem GeneralLinearForms.B.growth.list {r : Multiset ℂ} (h : ∀ z ∈ r, ‖z‖ = 1) : ∃ a : ℕ → ℂ, (Multiset.range r.card).map a = r ∧ ∀ i, ‖a i‖ = 1 := by
  induction r using Quotient.inductionOn with | h l => ?_
  refine ⟨(l.getD · 1), congrArg (Quotient.mk _) (List.ext_getElem (by simp) fun i _ h => by simp [h]), fun i => ?_⟩
  by_cases hi : i < l.length
  exacts [h _ (by simp [hi]), by simp [hi]]

theorem GeneralLinearForms.B.s_growth : GeneralLinearForms.B.St_growth := by
  intro size cond Z θ X A H n φ hn hφ
  obtain ⟨P, hP⟩ := s_growthK size cond Z θ X A H n φ hn hφ
  obtain ⟨e, he⟩ := Cmp.rat_places
  obtain ⟨ρ, -, hρ⟩ := Automorphic.isChar_iff.1 hφ
  choose r hr hr' using fun p => growth.list (s_uni _ (ρ (θ p)))
  simp only [uni_card] at hr
  have tr (p) (j : ℕ) : φ (θ p ^ j) = FunctorialLifts₂.ps j ((Multiset.range n).map (r p)) := by rw [hr, FunctorialLifts₂.ps, uni_pow, ← map_pow, hρ]
  have N (v : Pl ℚ) : Ideal.absNorm v.asIdeal = e v := Nat.cast_injective (R := ℝ) (he v).1
  refine ⟨fun i v => if e v ∈ P then 0 else r (e v) i, fun i v => ?_, (e.injective.tendsto_cofinite.eventually P.eventually_cofinite_notMem).mono fun v hv i _ => by simp [hv, hr'],
    P.eventually_cofinite_notMem.mono (e.surjective.forall.2 fun v hv j => by simp [(he v).2, tr, hv]), hP ℚ P _ le_rfl (e.surjective.forall.2 fun v w h => ?_)⟩
  · beta_reduce; split_ifs <;> simp [hr']
  · obtain rfl : w = v := by
      rw [← (growthK.above (fun v => (he v).1) w v).1 h, (growthK.above (fun v => (he v).1) w w).1 (N w ▸ Ideal.absNorm_mem _)]
    refine ⟨fun i => by split_ifs <;> simp [hr'], fun hv j => ?_⟩
    rw [primeDegreeK, N, ArithmeticFunction.cardFactors_apply_prime (e w).2, one_mul, tr, FunctorialLifts₂.ps, Multiset.map_map]
    simp only [hv]; rfl
