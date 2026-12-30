import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas

open NumberField Filter RamanujanSelberg
open Automorphic (IsChar)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Soluble
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.Local (lr sm Sliced)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.NoTransfers (IsCuspidalSystemOfRank sysOf)
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.WhittakerExponentBound (ind)
open Module (finrank)
open GeneralLinearForms.Cuspidal GeneralLinearForms.Cuspidal.Mem GeneralLinearForms.Descent GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (HasResidueDegreeOne)

namespace Cases
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] {a b : Sys k} {e : Pl k → ℂ} {S : Finset (Pl k)}

theorem close_of_ev {φ ψ : Pl k → ℂ} (h : φ =ᶠ[cofinite] ψ) : Close φ ψ := hasDirichletMean_zero_of_eventually_zero (h.mono fun v hv => by simp [hv])
theorem tr_nsmul (l : ℕ) (a : Sys k) : LanglandsGroupStatements.tr (l • a) = (l : ℂ) • LanglandsGroupStatements.tr a := funext fun v => by
  simp [LanglandsGroupStatements.tr, Multiset.sum_nsmul]
theorem cuspidal_of_rank {n : ℕ} (h : IsCuspidalSystemOfRank S n a) : IsCuspidalSystem a := h.imp fun _ h => (ev_notMem S).mono h.2
theorem cuspidal_twist_of_cuspidal (h : IsCuspidalSystem a) (he : IsCuspidalSystemOfRank S 1 (ch e)) : IsCuspidalSystem (tw a e) :=
  have ⟨f, b⟩ := h
  have ⟨θ, c, d⟩ := he
  have ⟨g, _, y, _⟩ := s_ExactTransfers_St_twI k f θ c
  ⟨g, (b.and (ev_notMem S)).mono fun v hv => y v _ _ hv.1 (d v hv.2)⟩
theorem tensor_character_eq_twist (a : Sys k) (e : Pl k → ℂ) : tn a (ch e) = tw a e := funext fun v => by simp [tn, tw, ten, ch, Multiset.bind_singleton]
theorem innerProduct_trace_twist_self {c : ℂ} (bd : Bd (LanglandsGroupStatements.tr a)) (he : IsCuspidalSystemOfRank S 1 (ch e)) (h : HasMeanInnerProduct (LanglandsGroupStatements.tr a) (LanglandsGroupStatements.tr a) c) : HasMeanInnerProduct (LanglandsGroupStatements.tr (tw a e)) (LanglandsGroupStatements.tr (tw a e)) c :=
  hasDirichletMean_congr_cofinite (Pair.bounded_mul_conj bd bd) ((eventually_mul_conj_eq_one_of_cuspidalSum (wa_of_cuspidal (cuspidal_of_rank he))).mono fun v hv => by
    simp only [tr_tw, map_mul]; rw [mul_mul_mul_comm, hv, mul_one]) h
theorem twist {R : Systems} (r : Rules R) (h : IsWeaklyAutomorphic a ∨ R k a) (h1 : HasMeanInnerProduct (LanglandsGroupStatements.tr a) (LanglandsGroupStatements.tr a) 1) (he : IsCuspidalSystemOfRank S 1 (ch e)) :
    Tm a ∧ Bd (LanglandsGroupStatements.tr (tw a e)) ∧ (¬ HasMeanInnerProduct (LanglandsGroupStatements.tr (tw a e)) (LanglandsGroupStatements.tr a) 0 → tw a e =ᶠ[cofinite] a) := by
  rcases h with h | h
  · have c := wa_of_cuspidal (cuspidal_twist_of_cuspidal ((isCuspidalSystem_iff_pairing_eq_one h).2 (pairing_eq_of_pair (by simpa [Pair] using h1))) he)
    exact ⟨(was k).tm _ h, bd c, eventuallyEq_of_weaklyAutomorphic_of_pairing_ne_zero c h (innerProduct_trace_twist_self (bd h) he h1) h1⟩
  · have g := (r.ring k).1
    have c := tensor_character_eq_twist a e ▸ g.tn _ _ h (r.low k S _ 1 one_le_two he)
    exact ⟨g.tm _ h, (auxiliary_assembly_step_holds k).tm _ (g.tm _ c), same_rep g c h (innerProduct_trace_twist_self ((auxiliary_assembly_step_holds k).tm _ (g.tm _ h)) he h1) h1⟩

variable [Algebra k K]
theorem tempered_res (h : Tm a) : Tm (res K a) := h.imp fun n h => (ev_up h).mono fun v hv => ⟨by simp [res, hv.1], fun z hz => by
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  rw [norm_pow, hv.2 y hy, one_pow]⟩
theorem frobenius_reciprocity_trace_pairing {δ : Sys K} (h : Bd (LanglandsGroupStatements.tr δ)) (h' : Bd (LanglandsGroupStatements.tr (res K a))) (c : ℂ) :
    HasMeanInnerProduct (LanglandsGroupStatements.tr (ind K δ : Sys k)) (LanglandsGroupStatements.tr a) c ↔ HasMeanInnerProduct (LanglandsGroupStatements.tr δ) (LanglandsGroupStatements.tr (res K a)) c := by
  rw [HasMeanInnerProduct, HasMeanInnerProduct, ← mean_pushforward_iff (K := k) (Pair.bounded_mul_conj h h')]
  refine iff_of_eq (congrArg (HasDirichletMean₂ · _) (funext fun v => ?_))
  simp only [trace_automorphicInduction, pf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  split_ifs with h
  · simp [tr_res a h, mem_fib.1 hw]
  · simp

variable [IsGalois k K]
theorem res_ind_res (a : Sys k) : res K (ind K (res K a) : Sys k) =ᶠ[cofinite] finrank k K • res K a :=
  (baseChange_automorphicInduction (K := k) (res K a)).trans (.of_eq (by simp [moved_res, ← IsGalois.card_aut_eq_finrank]))
theorem split (p : (finrank k K).Prime) (η : Cyclic.EtaOff K S e) : ∀ᶠ v in cofinite, LanglandsGroupStatements.tr (ind K (ch 1) : Sys k) v = ∑ i ∈ Finset.range (finrank k K), e v ^ i ∧
    (e v = 1 ∨ ∀ j, 0 < j → j < finrank k K → e v ^ j ≠ 1) := by
  have h := res_ind_res (K := K) (ch 1 : Sys k)
  rw [res_one] at h
  filter_upwards [ev_down (K := k) h, ev_notMem S] with v h hv
  have t : LanglandsGroupStatements.tr (ind K (ch 1) : Sys k) v = ∑ i ∈ Finset.range (finrank k K), e v ^ i := by
    simp [LanglandsGroupStatements.tr, η.2 v hv, Multiset.sum_sum, ch]
  refine ⟨t, or_iff_not_imp_left.2 fun ne => ?_⟩
  have z : LanglandsGroupStatements.tr (ind K (ch 1) : Sys k) v = 0 := by
    rw [trace_automorphicInduction, pf]
    refine Finset.sum_eq_zero fun w hw => ite_eq_right fun d => ne ?_
    have q := h w (mem_fib.1 hw)
    rw [res, mem_fib.1 hw, show w.asIdeal.inertiaDeg (𝓞 k) = 1 from d, η.2 v hv] at q
    have : e v ∈ (finrank k K • (ch 1 : Sys K)) w := by
      rw [← q]
      exact Multiset.mem_map.2 ⟨e v, Multiset.mem_sum.2 ⟨1, Finset.mem_range.2 p.one_lt, by simp [ch]⟩, pow_one _⟩
    simpa [ch] using Multiset.mem_of_mem_nsmul this
  have o : e v ^ finrank k K = 1 := by
    have := geom_sum_mul (e v) (finrank k K)
    rw [← t, z, zero_mul] at this
    exact (sub_eq_zero.1 this.symm)
  have := Fact.mk p
  exact fun j j0 jl hj => (Nat.le_of_dvd j0 (orderOf_eq_prime o ne ▸ orderOf_dvd_of_pow_eq_one hj)).not_gt jl
end Cases

end GeneralLinearForms.Soluble
