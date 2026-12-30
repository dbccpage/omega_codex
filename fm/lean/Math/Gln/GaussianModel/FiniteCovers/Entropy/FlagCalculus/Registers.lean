import Gln.GaussianModel.FiniteCovers.Entropy.FlagSupport

noncomputable section
namespace FiniteCoverTheory.Entropy
open GaussianFoundations Function

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} {Ω A : Type} {S T : Finset Reg}

theorem Rules.lens_ext {Ω A : Type*} {l m : Lens Ω A} (g : ∀ x, l.get x = m.get x) (s : ∀ a x, l.set a x = m.set a x) : l = m := by
  cases l; cases m; simp_all [funext_iff]

theorem Rules.rest_trans {Ω A B : Type*} (l : Lens Ω A) (m : Lens A B) {x y} :
    (l.trans m).rest x = (l.trans m).rest y ↔ m.rest (l.get x) = m.rest (l.get y) ∧ l.rest x = l.rest y := by
  rw [Lens.rest_eq_iff, l.eq_iff, m.rest_eq_iff]; simp

variable (G T) in
def Rules.whole : Model G (States T) :=
  ⟨⟨T.restrict, fun z s r => if h : r ∈ T then z ⟨r, h⟩ else s r, fun _ _ => by ext1; simp, fun _ => by simp, fun _ _ _ => by grind⟩,
    T, fun _ _ e => funext fun r => e r r.2, fun _ => ⟨by simp +contextual, by simp +contextual⟩⟩

@[simp] theorem Rules.whole_get (s) : (whole G T).lens.get s = T.restrict s := rfl
theorem Rules.whole_set (z s r) : (whole G T).lens.set z s r = if h : r ∈ T then z ⟨r, h⟩ else s r := rfl

theorem Rules.whole_rest {s s'} : (whole G T).lens.rest s = (whole G T).lens.rest s' ↔ ∀ r ∉ T, s r = s' r := by
  rw [Lens.rest_eq_iff, funext_iff]; simp [whole_set, -Prod.forall]

open Rules

namespace Model

structure Within (M : Model G Ω) (T : Finset Reg) : Prop where
  get : DependsOn M.lens.get T
  set (a) : ActsOn T (M.lens.set a)

variable {M N P : Model G Ω}

theorem exists_within (M : Model G Ω) : ∃ T, M.Within T := M.finitary.imp fun _ h => ⟨h.1, h.2⟩

theorem exists_whole (M : Model G Ω) : ∃ (T : Finset Reg) (l : Lens (States T) Ω), M = (whole G T).restrict l := by
  obtain ⟨T, d, h⟩ := M.finitary
  have e s : M.lens.get (padded T (T.restrict s)) = M.lens.get s := d fun _ => padded_restrict s
  have f a s : T.restrict (M.lens.set a (padded T (T.restrict s))) = T.restrict (M.lens.set a s) :=
    funext fun r => (h a).reads (fun _ => padded_restrict s) r r.2
  refine ⟨T, ⟨fun z => M.lens.get (padded T z), fun a z => T.restrict (M.lens.set a (padded T z)), by simp [e], fun _ => by ext1; simp [padded],
    by simp [f]⟩, Model.ext (lens_ext (fun s => (e s).symm) fun a s => funext fun r => ?_)⟩
  simpa [restrict, whole_set, f] using (h a).writes s r

theorem nonempty (M : Model G Ω) : Nonempty Ω := ⟨M.lens.get fun _ => 0⟩

theorem finite (M : Model G Ω) : Finite Ω := let ⟨_, l, _⟩ := M.exists_whole; .of_surjective l.get fun a => ⟨l.set a fun _ => 0, by simp⟩

variable (G Ω) in
theorem exists_fresh [Finite Ω] [Nonempty Ω] (T : Finset Reg) : ∃ (S : Finset Reg) (e : States S ≃ Ω),
    ((whole G S).restrict (.ofEquiv e)).Within S ∧ Disjoint T S := by
  let r : Reg := (⟨Nat.card Ω, Nat.card_pos⟩, T.sup Prod.snd + 1)
  refine ⟨{r}, (Equiv.piUnique _).trans (Finite.equivFin Ω).symm, ⟨fun s s' e => ?_, fun a => ⟨?_, ?_⟩⟩,
    Finset.disjoint_singleton_right.2 fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := Prod.snd) h)⟩
  · exact congrArg (Finite.equivFin Ω).symm (e r (by simp))
  · exact fun s r n => dite_eq_right n
  · intro _ _ _ r m; simp only [restrict, Lens.trans_set, Lens.ofEquiv_set, whole_set, Finset.mem_coe.1 m, dite_true]

theorem Within.get_set {N : Model G A} (h : M.Within S) (k : N.Within T) (d : Disjoint S T) (a s) : M.lens.get (N.lens.set a s) = M.lens.get s :=
  h.get fun r m => (k.set a).writes s r (Finset.disjoint_left.1 d m)

theorem Within.set_comm {N : Model G A} (h : M.Within S) (k : N.Within T) (d : Disjoint S T) (a b s) :
    N.lens.set b (M.lens.set a s) = M.lens.set a (N.lens.set b s) := by
  ext1 r
  have l {r} : r ∈ S → r ∉ T := (Finset.disjoint_left.1 d ·)
  by_cases m : r ∈ S
  · rw [(k.set b).writes _ r (l m), (h.set a).reads (fun r m => (k.set b).writes s r (l m)) r m]
  rw [(h.set a).writes _ r m]
  by_cases n : r ∈ T
  · exact (k.set b).reads (fun r m => (h.set a).writes s r (l · m)) r n
  · rw [(k.set b).writes _ r n, (k.set b).writes _ r n, (h.set a).writes _ r m]

theorem Within.exists_prod {N : Model G A} (h : M.Within S) (k : N.Within T) (d : Disjoint S T) :
    ∃ P : Model G (Ω × A), P.restrict .fst = M ∧ P.restrict .snd = N := by
  have a := h.get_set k d; have b := k.get_set h d.symm; have c := h.set_comm k d
  refine ⟨⟨⟨fun s => (M.lens.get s, N.lens.get s), fun x s => M.lens.set x.1 (N.lens.set x.2 s), by simp [b], by simp, by simp [c]⟩,
    S ∪ T, fun s s' e => Prod.ext (h.get (by grind)) (k.get (by grind)), fun x => ((h.set _).mono (by simp)).comp ((k.set _).mono (by simp))⟩,
    Model.ext (lens_ext (fun _ => rfl) (by simp [restrict])), Model.ext (lens_ext (fun _ => rfl) (by simp [restrict, ← c]))⟩

variable (G) in
theorem exists_pi {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → Type) [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] :
    ∃ (P : Model G (∀ i, A i)) (r : ι ↪ Reg), ∀ i, (P.restrict (.apply i)).Within {r i} := by
  obtain ⟨n, inj⟩ := exists_injective_nat ι
  let r : ι ↪ Reg := ⟨fun i => (⟨Nat.card (A i), Nat.card_pos⟩, n i), fun _ _ e => inj congr($e.2)⟩
  have e (i) : Fin (r i).1 ≃ A i := (Finite.equivFin _).symm
  clear_value r
  have (a : ∀ i, A i) (s : State) : ∃ t : State, (∀ i, t (r i) = (e i).symm (a i)) ∧ ∀ x, (∀ i, r i ≠ x) → t x = s x := by
    obtain ⟨t, h⟩ := r.injective.surjective_comp_right' (γ := ℕ) 0 fun i => (e i).symm (a i)
    refine ⟨fun x => if ∃ i, r i = x then Fin.ofNat _ (t x) else s x, fun i => ?_, by grind⟩
    simp [show t (r i) = _ from congrFun h i]
  choose t at' off using this
  have ext {s s' : State} (a : ∀ i, s (r i) = s' (r i)) (b : ∀ x, (∀ i, r i ≠ x) → s x = s' x) : s = s' := funext fun x => by
    by_cases h : ∃ i, r i = x
    · obtain ⟨i, rfl⟩ := h; exact a i
    · exact b x (by simpa using h)
  refine ⟨⟨⟨fun s i => e i (s (r i)), t, by simp [at'], fun s => ext (by simp [at']) (off _ _), fun _ _ _ => ext (by simp [at']) fun x h => by simp [off _ _ x h]⟩,
    .map r .univ, fun s s' h => funext fun i => congrArg _ (h _ (by simp)), fun a => ⟨fun s x h => off _ _ _ (by simpa using h), fun _ x h => ?_⟩⟩, r,
    fun i => ⟨fun s s' h => congrArg (e i) (h _ (by simp)), fun a => ⟨fun s x n => ?_, fun _ x h => ?_⟩⟩⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 h; simp [at']
  · by_cases h : ∃ i, r i = x
    · obtain ⟨j, rfl⟩ := h; simp [restrict, at', show j ≠ i by simpa using n]
    · exact off _ _ x (by simpa using h)
  · obtain rfl := Finset.mem_singleton.1 h; simp [restrict, at']

instance [Finite Ω] [Nonempty Ω] : Nonempty (Model G Ω) := let ⟨S, e, _⟩ := exists_fresh G Ω ∅; ⟨(whole G S).restrict (.ofEquiv e)⟩

theorem exists_extend (M : Model G Ω) [Finite A] [Nonempty A] (l : Lens A Ω) : ∃ M' : Model G A, M'.restrict l = M := by
  obtain ⟨T, h⟩ := M.exists_within
  obtain ⟨S, e, k, d⟩ := exists_fresh G (Set.range l.rest) T
  obtain ⟨P, rfl, -⟩ := h.exists_prod k d
  have g (x) (f : Set.range l.rest) : l.get (f.1 x) = x ∧ l.rest (f.1 x) = f := by
    obtain ⟨_, a, rfl⟩ := f; exact ⟨l.get_set .., l.rest_set ..⟩
  exact ⟨P.restrict (.ofEquiv ⟨fun x => x.2.1 x.1, fun a => (l.get a, ⟨_, a, rfl⟩), fun x => by simp [g], l.set_get⟩),
    Model.ext (lens_ext (fun _ => (g _ _).1) fun a s => congrArg (P.lens.set · s) (Prod.ext (l.get_set ..) (Subtype.ext ((l.rest_set ..).trans (g _ _).2))))⟩

structure Moves (γ : Gates) (M N : Model G Ω) : Prop where
  get (s) : N.lens.get (γ.1 s) = M.lens.get s
  set (a s) : N.lens.set a (γ.1 s) = γ.1 (M.lens.set a s)

theorem Moves.restrict {γ} (h : Moves γ M N) (l : Lens Ω A) : Moves γ (M.restrict l) (N.restrict l) := by
  constructor <;> simp [Model.restrict, h.get, h.set]

theorem exists_moves (M N : Model G Ω) : ∃ γ, Moves γ M N := by
  have swap {M N : Model G Ω} {S T} (h : M.Within S) (k : N.Within T) (d : Disjoint S T) : ∃ γ, Moves γ M N := by
    obtain ⟨P, rfl, rfl⟩ := h.exists_prod k d
    exact ⟨⟨_, P.perm_mem (.prodComm Ω Ω)⟩, by simp [restrict], by simp [restrict]⟩
  obtain ⟨S, h⟩ := M.exists_within; obtain ⟨T, k⟩ := N.exists_within
  have := M.finite; have := M.nonempty
  obtain ⟨R, e, p, d⟩ := exists_fresh G Ω (S ∪ T)
  rw [Finset.disjoint_union_left] at d
  obtain ⟨γ, a⟩ := swap h p d.1; obtain ⟨δ, b⟩ := swap p k d.2.symm
  exact ⟨δ * γ, by simp [a.get, b.get], by simp [a.set, b.set]⟩

end Model
end FiniteCoverTheory.Entropy
