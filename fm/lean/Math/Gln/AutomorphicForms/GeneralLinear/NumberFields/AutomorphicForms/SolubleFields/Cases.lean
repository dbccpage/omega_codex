import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.PrimeDegreeSplitting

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
open GeneralLinearForms.Cuspidal GeneralLinearForms.Cuspidal.Mem GeneralLinearForms.Descent GeneralLinearForms.Soluble.Cases

theorem s_cases : St_cases := by
  intro E R r k K _ _ _ _ _ _ p a ha h1
  obtain ⟨⟨S, e, η⟩, -⟩ := E k K p
  have T := fun j => twist r ha h1 (η.1 j)
  have M := auxiliary_assembly_step_holds k
  have ba := M.tm _ (T 0).1
  have br := (auxiliary_assembly_step_holds K).tm _ (tempered_res (K := K) (T 0).1)
  have sp := split p η
  refine ⟨close_of_ev (tr_congr (res_ind_res a)), ?_⟩
  simp only [← frobenius_reciprocity_trace_pairing br br]
  by_cases h : ∀ j, 0 < j → j < finrank k K → HasMeanInnerProduct (LanglandsGroupStatements.tr (tw a (e ^ j))) (LanglandsGroupStatements.tr a) 0
  · refine .inl ((and_self_iff).2 ?_)
    have s := Pair.sum_l M (Finset.range (finrank k K)) (fun j => LanglandsGroupStatements.tr (tw a (e ^ j))) (fun j => if j = 0 then 1 else 0) ba fun j hj => ⟨(T j).2.1, by
      split_ifs with j0
      · rwa [j0, pow_zero, tw_one]
      · exact h j (Nat.pos_of_ne_zero j0) (Finset.mem_range.1 hj)⟩
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 p.pos)] at s
    refine Pair.congr M (Pair.bd_sum _ _ fun j _ => (T j).2.1) ba (sp.mono fun v hv => ?_) .rfl s
    rw [trace_automorphicInduction_baseChange, Pi.mul_apply, hv.1]
    simp [tr_tw, Finset.mul_sum]
  · push Not at h
    obtain ⟨j, j0, jl, h⟩ := h
    have q : LanglandsGroupStatements.tr (ind K (res K a) : Sys k) =ᶠ[cofinite] LanglandsGroupStatements.tr (finrank k K • a) := by
      filter_upwards [sp, tr_congr ((T j).2.2 h)] with v hv t
      rw [trace_automorphicInduction_baseChange, tr_nsmul, Pi.mul_apply, hv.1]
      rcases hv.2 with o | o
      · simp [o, mul_comm]
      · rw [tr_tw, Pi.pow_apply] at t
        simp [show LanglandsGroupStatements.tr a v = 0 from by_contra fun n => o j j0 jl ((mul_eq_left₀ n).1 t)]
    refine .inr ⟨Pair.congr M ?_ ba q.symm .rfl ?_, close_of_ev q⟩ <;> rw [tr_nsmul]
    · exact Pair.bd_smul _ ba
    · simpa using Pair.smul_l M (finrank k K) h1

end GeneralLinearForms.Soluble
