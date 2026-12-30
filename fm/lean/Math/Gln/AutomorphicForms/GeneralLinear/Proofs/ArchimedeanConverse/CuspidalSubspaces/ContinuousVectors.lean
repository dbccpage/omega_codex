import Mathlib

namespace GeneralLinearForms.Proofs₂.CuspidalLevelSubspace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def IsClosedSubmodulePred (P : E → Prop) : Prop := ∃ Q : Submodule ℂ E, IsClosed (Q : Set E) ∧ ∀ v, v ∈ Q ↔ P v

theorem IsClosedSubmodulePred.congr {P P' : E → Prop} (h : IsClosedSubmodulePred P) (e : ∀ v, P v ↔ P' v) : IsClosedSubmodulePred P' := by
  obtain ⟨Q, c, hQ⟩ := h
  exact ⟨Q, c, fun v => (hQ v).trans (e v)⟩

theorem IsClosedSubmodulePred.all {ι : Sort*} {P : ι → E → Prop} (h : ∀ i, IsClosedSubmodulePred (P i)) : IsClosedSubmodulePred fun v => ∀ i, P i v := by
  choose Q c hQ using h
  refine ⟨⨅ i, Q i, ?_, fun v => ?_⟩
  · rw [Submodule.coe_iInf]; exact isClosed_iInter c
  · rw [Submodule.mem_iInf]; exact forall_congr' fun i => hQ i v

theorem IsClosedSubmodulePred.and {P P' : E → Prop} (h : IsClosedSubmodulePred P) (h' : IsClosedSubmodulePred P') : IsClosedSubmodulePred fun v => P v ∧ P' v := by
  obtain ⟨Q, c, hQ⟩ := h
  obtain ⟨Q', c', hQ'⟩ := h'
  exact ⟨Q ⊓ Q', c.inter c', fun v => by rw [Submodule.mem_inf, hQ, hQ']⟩

theorem IsClosedSubmodulePred.const {p : Prop} (hp : p) : IsClosedSubmodulePred fun _ : E => p :=
  ⟨⊤, isClosed_univ, fun _ => ⟨fun _ => hp, fun _ => trivial⟩⟩

theorem IsClosedSubmodulePred.eq (l l' : E →L[ℂ] ℂ) : IsClosedSubmodulePred fun v => l v = l' v :=
  ⟨LinearMap.ker (l - l').toLinearMap, (l - l').isClosed_ker, fun v => by
    rw [LinearMap.mem_ker]; show (l - l') v = 0 ↔ _
    rw [sub_apply, sub_eq_zero]⟩

theorem IsClosedSubmodulePred.zero {P : E → Prop} (h : IsClosedSubmodulePred P) : P 0 := by
  obtain ⟨Q, _, hQ⟩ := h
  exact (hQ 0).1 Q.zero_mem

theorem IsClosedSubmodulePred.bot : IsClosedSubmodulePred fun v : E => v = 0 :=
  ⟨⊥, by rw [Submodule.bot_coe]; exact isClosed_singleton, fun v => Submodule.mem_bot ℂ⟩

theorem IsClosedSubmodulePred.orb {X : Type} [TopologicalSpace X] (R : X → E →L[ℂ] E) (hR : ∀ x w, ‖R x w‖ ≤ ‖w‖) :
    IsClosedSubmodulePred fun v => Continuous fun x => R x v := by
  refine ⟨{ carrier := {v | Continuous fun x => R x v}
            add_mem' := fun {a b} ha hb => by
              have h : Continuous fun x => R x a + R x b := Continuous.add ha hb
              simpa only [Set.mem_ofPred_eq, map_add] using h
            zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using continuous_const
            smul_mem' := fun c a ha => by
              have h : Continuous fun x => c • R x a := Continuous.const_smul ha c
              simpa only [Set.mem_ofPred_eq, map_smul] using h }, ?_, fun v => Iff.rfl⟩
  refine IsSeqClosed.isClosed fun u v hu hv => ?_
  have hT : TendstoUniformly (fun n x => R x (u n)) (fun x => R x v) Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_atTop.1 hv ε hε).choose_spec |> fun h => Filter.eventually_atTop.2 ⟨_, h⟩] with n hn x
    rw [dist_eq_norm, ← map_sub]
    refine (hR x _).trans_lt ?_
    rwa [← dist_eq_norm, dist_comm]
  exact hT.continuous (Filter.Frequently.of_forall hu)

end GeneralLinearForms.Proofs₂.CuspidalLevelSubspace
