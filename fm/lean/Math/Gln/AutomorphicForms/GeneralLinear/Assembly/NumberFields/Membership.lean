import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.AllNumberFields
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.Matching
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.CuspidalSumLemmas

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground Pair

theorem s_mem : St_mem := by
  intro mn K _ _ S c γ hc hγ h
  have M := mn K
  obtain ⟨S', r, b, hb, e⟩ := hγ.fam
  have bb := fun i => M.tm _ (hb i).tm
  have ex : ∃ i, EqOff (S ∪ S') c (b i) := by
    by_contra no
    have := sum_r M Finset.univ (fun i => tr (b i)) (fun _ => 0) (M.tm _ hc.tm) fun i _ => ⟨bb i, by
      have := IsUnimodularCuspidalOff.ip M (hc.mono (Finset.subset_union_left (s₂ := S'))) ((hb i).mono Finset.subset_union_right)
      rwa [if_neg fun x => no ⟨i, x⟩] at this⟩
    rw [Finset.sum_const_zero] at this
    refine h (congr M (M.tm _ hc.tm) (bd_sum _ _ fun i _ => bb i) .rfl ((ev_notMem S').mono fun v hv => ?_) this)
    rw [← match_tr_sum, tr, tr, e v hv, Finset.sum_apply]
  obtain ⟨i, hi⟩ := ex
  refine ⟨∑ t ∈ Finset.univ.erase i, b t, IsWeaklyAutomorphic.sum _ _ fun t _ => (hb t).wa, ?_⟩
  filter_upwards [ev_notMem S', ev_notMem (S ∪ S')] with v h1 h2
  rw [e v h1, Pi.add_apply, hi v h2, Finset.sum_apply, Finset.add_sum_erase _ (fun t => b t v) (Finset.mem_univ i)]

end GeneralLinearForms.LanglandsGroupStatements
