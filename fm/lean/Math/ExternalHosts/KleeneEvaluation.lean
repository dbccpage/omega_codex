import Mathlib.Computability.PartrecCode
import Computation.KleeneDeciders

/-! The external side of the Kleene-code admission. The core evaluation
relation has the same graph as Mathlib's partial-function evaluator. -/
namespace ExternalHosts.KleeneEvaluation

open OmegaCodex.Computation.KleeneDeciders

def translate : Code → Nat.Partrec.Code
  | .zero => .zero | .succ => .succ | .left => .left | .right => .right
  | .pair f g => .pair (translate f) (translate g)
  | .comp f g => .comp (translate f) (translate g)
  | .prec f g => .prec (translate f) (translate g)
  | .search f => .rfind' (translate f)

theorem pair_eq (a b : Nat) : pair a b=Nat.pair a b := rfl

theorem code_eq (c : Code) : encode c=Encodable.encode (translate c) := by
  change encode c=Nat.Partrec.Code.encodeCode (translate c)
  induction c <;> simp only [encode,translate,Nat.Partrec.Code.encodeCode,pair_eq, *] <;> omega

private theorem search_mem (c : Nat.Partrec.Code) (a lo k : Nat) :
    k ∈ (c.rfind').eval (Nat.pair a lo) ↔ lo≤k ∧ 0∈c.eval (Nat.pair a k) ∧
      ∀ j, lo≤j → j<k → ∃ v, v+1∈c.eval (Nat.pair a j) := by
  classical
  rw [Nat.Partrec.Code.eval,Nat.unpaired,Nat.unpair_pair,Part.mem_map_iff]
  constructor
  · rintro ⟨offset,found,rfl⟩
    obtain ⟨hit,before⟩ := Nat.mem_rfind.mp found
    have hzero : ∀ {z : Part Nat}, true∈((fun m : Nat => decide (m=0)) <$> z) → 0∈z := by
      intro z h
      obtain ⟨v,hv,eq⟩ := (Part.mem_map_iff _).mp h
      simpa using ((of_decide_eq_true eq) ▸ hv)
    refine ⟨by omega,hzero hit,?_⟩
    intro j hj bound
    have h := before (m:=j-lo) (by omega)
    obtain ⟨v,hv,eq⟩ := (Part.mem_map_iff _).mp h
    have j' : j-lo+lo=j := by omega
    rw [j'] at hv
    cases v with
    | zero => simp at eq
    | succ v => exact ⟨v,hv⟩
  · rintro ⟨bound,hit,before⟩
    refine ⟨k-lo,Nat.mem_rfind.mpr ⟨?_,?_⟩,by omega⟩
    · apply (Part.mem_map_iff _).mpr
      exact ⟨0,by simpa only [Nat.sub_add_cancel bound] using hit,rfl⟩
    · intro j hj
      obtain ⟨v,hv⟩ := before (j+lo) (by omega) (by omega)
      exact (Part.mem_map_iff _).mpr ⟨v+1,hv,by simp⟩

theorem eval_agrees (c : Code) : ∀ x v, Eval c x v ↔ v∈(translate c).eval x := by
  induction c with
  | zero =>
    intro x v; change _ ↔ v∈Part.some 0
    constructor
    · intro h; cases h; exact Part.mem_some _
    · intro h; have eq := Part.mem_unique h (Part.mem_some 0); subst v; exact .zero x
  | succ =>
    intro x v; change _ ↔ v∈Part.some (x+1)
    constructor
    · intro h; cases h; exact Part.mem_some _
    · intro h; have eq := Part.mem_unique h (Part.mem_some (x+1)); subst v; exact .succ x
  | left =>
    intro x v; change _ ↔ v∈Part.some x.unpair.1
    constructor
    · intro h; cases h; simp [pair_eq,Nat.unpair_pair]
    · intro h; have eq := Part.mem_unique h (Part.mem_some x.unpair.1); subst v
      have t := Eval.left x.unpair.1 x.unpair.2; rwa [pair_eq,Nat.pair_unpair] at t
  | right =>
    intro x v; change _ ↔ v∈Part.some x.unpair.2
    constructor
    · intro h; cases h; simp [pair_eq,Nat.unpair_pair]
    · intro h; have eq := Part.mem_unique h (Part.mem_some x.unpair.2); subst v
      have t := Eval.right x.unpair.1 x.unpair.2; rwa [pair_eq,Nat.pair_unpair] at t
  | comp a b ia ib =>
    intro x v
    change _ ↔ v∈Part.bind ((translate b).eval x) (fun t => (translate a).eval t)
    rw [Part.mem_bind_iff]; constructor
    · intro h; cases h with | comp h g => exact ⟨_,(ib _ _).mp h,(ia _ _).mp g⟩
    · rintro ⟨_,h,g⟩; exact .comp ((ib _ _).mpr h) ((ia _ _).mpr g)
  | pair a b ia ib =>
    intro x v
    change _ ↔ v∈Part.bind (Part.map Nat.pair ((translate a).eval x))
      (fun f => Part.map f ((translate b).eval x))
    rw [Part.mem_bind_iff]; constructor
    · intro h; cases h with | pair h g => exact ⟨_,Part.mem_map _ ((ia _ _).mp h),Part.mem_map _ ((ib _ _).mp g)⟩
    · rintro ⟨_,hf,hg⟩
      obtain ⟨m,hm,rfl⟩ := (Part.mem_map_iff _).mp hf
      obtain ⟨n,hn,rfl⟩ := (Part.mem_map_iff _).mp hg
      exact .pair ((ia _ _).mpr hm) ((ib _ _).mpr hn)
  | prec a b ia ib =>
    intro x v
    suffices go : ∀ k n v, Eval (.prec a b) (pair k n) v ↔ v∈
        ((translate a).prec (translate b)).eval (Nat.pair k n) by
      simpa [pair_eq,translate] using go x.unpair.1 x.unpair.2 v
    intro k n
    induction n with
    | zero =>
      intro v; rw [Nat.Partrec.Code.eval_prec_zero]
      constructor
      · intro h; generalize he : pair k 0=t at h
        cases h with
        | base h => have e := (pair_injective he).1; subst_vars; exact (ia _ _).mp h
        | stepRec _ _ => have e := (pair_injective he).2; omega
      · intro h; exact .base ((ia _ _).mpr h)
    | succ n ih =>
      intro v; rw [Nat.Partrec.Code.eval_prec_succ]
      change _ ↔ v∈Part.bind _ _
      rw [Part.mem_bind_iff]; constructor
      · intro h; generalize he : pair k (n+1)=t at h
        cases h with
        | base _ => have e := (pair_injective he).2; omega
        | stepRec prev step =>
          obtain ⟨rfl,eq⟩ := pair_injective he
          cases Nat.succ.inj eq
          exact ⟨_,(ih _).mp prev,(ib _ _).mp step⟩
      · rintro ⟨w,hw,hv⟩; exact .stepRec ((ih _).mpr hw) ((ib _ _).mpr hv)
  | search a ih =>
    intro x v
    have eq (b k : Nat) : Eval (.search a) (pair b k) v ↔
        v∈((translate a).rfind').eval (Nat.pair b k) := by
      rw [search_iff,search_mem]; simp only [SearchSpec,ih,pair_eq]
    simpa [pair_eq,translate] using eq x.unpair.1 x.unpair.2

/-- Every Mathlib partial-recursive program is in the comparison. -/
theorem translate_onto (p : Nat.Partrec.Code) : ∃ c, translate c=p := by
  induction p with
  | zero => exact ⟨.zero,rfl⟩
  | succ => exact ⟨.succ,rfl⟩
  | left => exact ⟨.left,rfl⟩
  | right => exact ⟨.right,rfl⟩
  | pair f g ih jh => obtain ⟨c,rfl⟩ := ih; obtain ⟨d,rfl⟩ := jh; exact ⟨.pair c d,rfl⟩
  | comp f g ih jh => obtain ⟨c,rfl⟩ := ih; obtain ⟨d,rfl⟩ := jh; exact ⟨.comp c d,rfl⟩
  | prec f g ih jh => obtain ⟨c,rfl⟩ := ih; obtain ⟨d,rfl⟩ := jh; exact ⟨.prec c d,rfl⟩
  | rfind' f ih => obtain ⟨c,rfl⟩ := ih; exact ⟨.search c,rfl⟩

theorem computes_iff_mathlib {α : Type} (name : α → Nat) (d : α → Bool) :
    Computes name d ↔ ∃ p : Nat.Partrec.Code, ∀ x n, n∈p.eval (name x) ↔ n=bit (d x) := by
  constructor
  · rintro ⟨c,dec⟩; exact ⟨translate c,fun x n => (eval_agrees c _ n).symm.trans (dec x n)⟩
  · rintro ⟨p,dec⟩; obtain ⟨c,rfl⟩ := translate_onto p
    exact ⟨c,fun x n => (eval_agrees c _ n).trans (dec x n)⟩

end ExternalHosts.KleeneEvaluation
