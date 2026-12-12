import Aleph.«1.1.0.0.174.TwoNessFloor»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/FormExhaustionSteps.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-! OWE-40. A context keeps its original form arity on appending forms.
An added rule affects just the instances of its own form. -/
namespace WitnessedDifference.FormExhaustionSteps

open WitnessedDifference.WdpBatch9 WitnessedDifference.RungIso
open WitnessedDifference.TwoNessFloor

theorem context_transport {r s : RungRegime} {c : RungCtx} (hc : wfCtx r c)
    (hd : r.data ≤ s.data) (hf : c.form < s.forms.length)
    (ha : r.forms.getD c.form 0 = s.forms.getD c.form 0) : wfCtx s c := by
  refine ⟨hf,hc.2.1.trans ha,hc.2.2.1,?_⟩
  intro slot hs
  cases slot with
  | none => trivial
  | some x => exact Nat.lt_of_lt_of_le (hc.2.2.2 _ hs) hd

theorem distinguishes_extend {r s : RungRegime} {f : Nat} (h : Distinguishes r f)
    (hd : r.data ≤ s.data) (ex : List Nat) (hf : s.forms = r.forms ++ ex)
    (hi : s.insts = r.insts) (hr : s.rules = r.rules) : Distinguishes s f := by
  obtain ⟨c,d,d',hc,hcf,h1,h2,hne⟩ := h
  have len := hc.1
  have ctx : wfCtx s c := context_transport hc hd
    (by rw [hf,List.length_append]; omega)
    (by rw [hf,getD_append_lt_list _ _ len])
  have same (i) : derivableRung s i ↔ derivableRung r i := by simp only [derivableRung,hi,hr]
  exact ⟨c,d,d',ctx,hcf,Nat.lt_of_lt_of_le h1 hd,Nat.lt_of_lt_of_le h2 hd,
    fun eq => hne ((same _).symm.trans (eq.trans (same _)))⟩

theorem distinguishes_step_keep {r s : RungRegime} {e : RungEvent} {f : Nat}
    (step : stepRung r e = some s) (hi : ∀ j args, e ≠ .admitInst j args)
    (hr : ∀ j, e ≠ .admitRuleAll j) (h : Distinguishes r f) : Distinguishes s f := by
  rcases step_cases step with ⟨_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨a,_,_,rfl⟩ |
    ⟨j,args,he,_⟩ | ⟨j,he,_⟩ | ⟨_,_,_,_,rfl⟩
  · exact h
  · exact distinguishes_extend h (Nat.le_succ _) [] (List.append_nil _).symm rfl rfl
  · exact distinguishes_extend h (Nat.le_refl _) [a] rfl rfl rfl
  · exact absurd he (hi j args)
  · exact absurd he (hr j)
  · exact h

theorem exhausted_step_keep {r s : RungRegime} {e : RungEvent} {f : Nat}
    (step : stepRung r e = some s) (hf : f < r.forms.length)
    (hd : e ≠ .admitDatum) (hi : ∀ j args, e ≠ .admitInst j args)
    (h : Exhausted r f) : Exhausted s f := by
  rcases step_cases step with ⟨_,_,rfl⟩ | ⟨he,_⟩ | ⟨a,_,_,rfl⟩ |
    ⟨j,args,he,_⟩ | ⟨j,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩
  · exact h
  · exact absurd he hd
  · intro c hc hcf d d' h1 h2
    have bound : c.form < r.forms.length := hcf ▸ hf
    exact h c (context_transport hc (Nat.le_refl _) bound
      (getD_append_lt_list _ _ bound)) hcf d d' h1 h2
  · exact absurd he (hi j args)
  · rcases Decidable.em (f = j) with rfl | hfj
    · exact exhausted_of_rule (mem_insertNew.mpr (Or.inr rfl))
    · intro c hc hcf d d' h1 h2
      have same (x : Nat) :
          derivableRung {r with rules := insertNew r.rules j} (plugCtx c x) ↔
          derivableRung r (plugCtx c x) := by
        simp [derivableRung,plugCtx,mem_insertNew,hcf,hfj]
      exact (same d).trans ((h c hc hcf d d' h1 h2).trans (same d').symm)
  · exact h

theorem fresh_form_exhausted {r : RungRegime} (hw : wf r) (a : Nat) :
    Exhausted {r with forms := r.forms ++ [a]} r.forms.length := by
  exact exhausted_of_no_inst (fun p hp => Nat.ne_of_lt ((hw.1 p hp).1))

theorem genesis_has_no_form : ¬ ∃ f, f < genesisRegime.forms.length ∧ Exhausted genesisRegime f :=
  fun ⟨_,hf,_⟩ => Nat.not_lt_zero _ hf

theorem genesis_admits_exhausted : ∃ s, stepRung genesisRegime (.admitForm 1) = some s ∧
    0 < s.forms.length ∧ Exhausted s 0 :=
  ⟨_, rfl, by decide, fresh_form_exhausted (r := genesisRegime) (by decide) 1⟩

theorem twoPoint_distinguishes : Distinguishes twoPoint 0 :=
  ⟨⟨0,[none]⟩,0,1,by decide,rfl,by decide,by decide,by decide⟩

theorem exhausted_of_no_two {s : RungRegime} (h : ¬ HoldsTwo s) (f : Nat) : Exhausted s f :=
  (exhausted_iff_not_distinguishes s f).2
    (fun d => h ((holdsTwo_iff_distinguishes s).2 ⟨f,d⟩))

theorem exhaustion_begun_by_inst : Distinguishes twoPoint 0 ∧
    ∃ s, stepRung twoPoint (.admitInst 0 [1]) = some s ∧ Exhausted s 0 := by
  obtain ⟨s,hs,hn⟩ := twoness_lost_by_inst.2.2.2
  exact ⟨twoPoint_distinguishes,s,hs,exhausted_of_no_two hn 0⟩

theorem exhaustion_begun_by_rule : Distinguishes twoPoint 0 ∧
    ∃ s, stepRung twoPoint (.admitRuleAll 0) = some s ∧ Exhausted s 0 := by
  obtain ⟨s,hs,hn⟩ := twoness_lost_by_rule.2
  exact ⟨twoPoint_distinguishes,s,hs,exhausted_of_no_two hn 0⟩

theorem exhaustion_ended_by_datum :
    ∃ r, Exhausted r 0 ∧ stepRung r .admitDatum = some twoPoint ∧ Distinguishes twoPoint 0 :=
  ⟨{twoPoint with data := 1},exhausted_of_le_one (by decide) _,rfl,twoPoint_distinguishes⟩

theorem exhaustion_ended_by_inst :
    ∃ r, Exhausted r 0 ∧ stepRung r (.admitInst 0 [0]) = some twoPoint ∧ Distinguishes twoPoint 0 :=
  ⟨{twoPoint with insts := []},exhausted_of_no_inst (by simp),by decide,twoPoint_distinguishes⟩

end WitnessedDifference.FormExhaustionSteps
