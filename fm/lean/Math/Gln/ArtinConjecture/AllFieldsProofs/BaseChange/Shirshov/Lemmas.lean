import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.ShirshovLemma

variable {α : Type} [LinearOrder α]

def Pow (N : ℕ) (w : List α) : Prop :=
  ∃ u : List α, u ≠ [] ∧ (List.replicate N u).flatten <:+: w

def Div (m : ℕ) (w : List α) : Prop :=
  ∃ us : List (List α), us.length = m ∧ us.Nodup ∧ (∀ u ∈ us, u ≠ []) ∧
    us.flatten <:+: w ∧ ∀ vs : List (List α), vs.Perm us → vs ≠ us → vs.flatten < us.flatten

omit [LinearOrder α] in
theorem Pow.mono {N : ℕ} {w w' : List α} (h : w <:+: w') (hp : Pow N w) : Pow N w' := by
  obtain ⟨u, h1, h2⟩ := hp
  exact ⟨u, h1, h2.trans h⟩

theorem Div.mono {m : ℕ} {w w' : List α} (h : w <:+: w') (hp : Div m w) : Div m w' := by
  obtain ⟨us, h1, h2, h3, h4, h5⟩ := hp
  exact ⟨us, h1, h2, h3, h4.trans h, h5⟩

theorem lt_append_left : ∀ (p : List α) {a b : List α}, a < b → p ++ a < p ++ b
  | [], _, _, h => h
  | _ :: p, _, _, h => List.Lex.cons (lt_append_left p h)

theorem lt_append_right : ∀ {a b : List α}, a.length = b.length → a < b →
    ∀ s t : List α, a ++ s < b ++ t
  | [], [], _, h, _, _ => absurd h (lt_irrefl _)
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | x :: a, y :: b, hl, h, s, t => by
    cases h with
    | rel h => exact List.Lex.rel h
    | cons h => exact List.Lex.cons (lt_append_right (by simpa using hl) h s t)

def Blk (x : α) (t : List α) : Prop :=
  ∃ (v : List α) (a : ℕ), v ≠ [] ∧ 0 < a ∧ (∀ y ∈ v, x < y) ∧ t = v ++ List.replicate a x

theorem Blk.ne_nil {x : α} {t : List α} (h : Blk x t) : t ≠ [] := by
  obtain ⟨v, a, hv, ha, hy, rfl⟩ := h
  simp [hv]

theorem Blk.head {x : α} {t : List α} (h : Blk x t) : ∃ y t', x < y ∧ t = y :: t' := by
  obtain ⟨v, a, hv, ha, hy, rfl⟩ := h
  cases v with
  | nil => exact absurd rfl hv
  | cons y v => exact ⟨y, v ++ List.replicate a x, hy y (by simp), rfl⟩

theorem Blk.last {x : α} {t : List α} (h : Blk x t) :
    ∃ y c, x < y ∧ t = y :: c ++ [x] := by
  obtain ⟨v, a, hv, ha, hy, rfl⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  cases v with
  | nil => exact absurd rfl hv
  | cons y v =>
    refine ⟨y, v ++ List.replicate k x, hy y (by simp), ?_⟩
    simp [List.replicate_succ', List.append_assoc]

def key (t : List α) : List (WithTop α) := t.map (fun a : α => (a : WithTop α)) ++ [⊤]

omit [LinearOrder α] in
theorem key_injective : Function.Injective (key (α := α)) := fun _ _ h =>
  List.map_injective_iff.2 WithTop.coe_injective (List.append_left_injective _ h)

theorem key_lt : ∀ {t t' : List α}, key t < key t' →
    (∀ s s' : List α, t ++ s < t' ++ s') ∨ ∃ e, e ≠ [] ∧ t = t' ++ e
  | [], [], h => absurd h (lt_irrefl _)
  | [], b :: t', h => by
    simp only [key, List.map_nil, List.nil_append, List.map_cons, List.cons_append] at h
    cases h with
    | rel h => exact absurd h not_top_lt
  | a :: t, [], _ => Or.inr ⟨a :: t, by simp, rfl⟩
  | a :: t, b :: t', h => by
    simp only [key, List.map_cons, List.cons_append] at h
    rcases List.cons_lt_cons_iff.1 h with h | ⟨h1, h2⟩
    · exact Or.inl fun s s' => List.Lex.rel (WithTop.coe_lt_coe.1 h)
    · obtain rfl := WithTop.coe_injective h1
      rcases key_lt (t := t) (t' := t') h2 with h3 | ⟨e, he, rfl⟩
      · exact Or.inl fun s s' => List.Lex.cons (h3 s s')
      · exact Or.inr ⟨e, he, rfl⟩

@[ext] structure T (α : Type) (K : ℕ) where
  val : List α
  le : val.length ≤ K

instance (K : ℕ) : LinearOrder (T α K) :=
  LinearOrder.lift' (fun t => key t.1) (fun _ _ h => T.ext (key_injective h))

instance [Finite α] (K : ℕ) : Finite (T α K) :=
  haveI := (List.finite_length_le α K).to_subtype
  Finite.of_injective (β := {t : List α | t.length ≤ K}) (fun t => ⟨t.1, t.2⟩)
    fun _ _ h => T.ext (congrArg Subtype.val h)

def spell {K : ℕ} (bs : List (T α K)) : List α := (bs.map T.val).flatten

omit [LinearOrder α] in
theorem spell_append {K : ℕ} (a b : List (T α K)) : spell (a ++ b) = spell a ++ spell b := by
  simp [spell]

omit [LinearOrder α] in
theorem spell_flatten {K : ℕ} : ∀ us : List (List (T α K)),
    spell us.flatten = (us.map spell).flatten
  | [] => rfl
  | u :: us => by simp [spell_append, spell_flatten us]

omit [LinearOrder α] in
theorem spell_infix {K : ℕ} {a b : List (T α K)} (h : a <:+: b) : spell a <:+: spell b := by
  obtain ⟨p, q, rfl⟩ := h
  exact ⟨spell p, spell q, by simp [spell_append]⟩

omit [LinearOrder α] in
theorem spell_cons {K : ℕ} (t : T α K) (b : List (T α K)) : spell (t :: b) = t.1 ++ spell b :=
  rfl

theorem spell_lt {x : α} {K : ℕ} : ∀ {bs cs : List (T α K)},
    (∀ t ∈ bs, Blk x t.1) → (∀ t ∈ cs, Blk x t.1) → (spell bs).length = (spell cs).length →
    bs < cs → spell bs < spell cs
  | [], [], _, _, _, h => absurd h (lt_irrefl _)
  | [], c :: cs, _, hc, hl, _ => by
    have h1 := (hc c (by simp)).ne_nil
    simp [spell] at hl
    have := List.length_pos_of_ne_nil h1
    omega
  | _ :: _, [], _, _, _, h => absurd h (List.not_lt_nil _)
  | b :: bs, c :: cs, hb, hc, hl, h => by
    rw [spell_cons, spell_cons, List.length_append, List.length_append] at hl
    rw [spell_cons, spell_cons]
    rcases List.cons_lt_cons_iff.1 h with h | ⟨h1, h2⟩
    · rcases key_lt (t := b.1) (t' := c.1) h with h3 | ⟨e, he, hbe⟩
      · exact h3 _ _
      · rw [hbe, List.append_assoc]
        apply lt_append_left
        have hlen : (spell cs).length = e.length + (spell bs).length := by
          rw [hbe, List.length_append] at hl
          omega
        obtain ⟨d, cs', hcs⟩ : ∃ d cs', cs = d :: cs' := by
          cases cs with
          | nil =>
            have := List.length_pos_of_ne_nil he
            simp [spell] at hlen
            omega
          | cons d cs' => exact ⟨d, cs', rfl⟩
        obtain ⟨y, d', hy, hd⟩ := (hc d (by simp [hcs])).head
        obtain ⟨z, e', rfl⟩ := List.exists_cons_of_ne_nil he
        have hz : z = x := by
          obtain ⟨v, a, hv, ha, hvy, hbv⟩ := hb b (by simp)
          obtain ⟨y', c', _, hc'⟩ := (hc c (by simp)).last
          rcases List.append_eq_append_iff.1 (hbe.symm.trans hbv) with
            ⟨a', hva, _⟩ | ⟨c'', _, hr⟩
          · exact absurd (hvy x (by rw [hva, hc']; simp)) (lt_irrefl _)
          · exact List.eq_of_mem_replicate (n := a) (by rw [hr]; simp)
        subst hz
        rw [hcs, spell_cons, hd]
        exact List.Lex.rel hy
    · subst h1
      exact lt_append_left _
        (spell_lt (fun t ht => hb t (List.mem_cons_of_mem _ ht))
          (fun t ht => hc t (List.mem_cons_of_mem _ ht)) (by omega) h2)

theorem spell_inj {x : α} {K : ℕ} {bs cs : List (T α K)}
    (hb : ∀ t ∈ bs, Blk x t.1) (hc : ∀ t ∈ cs, Blk x t.1) (h : spell bs = spell cs) : bs = cs := by
  rcases lt_trichotomy bs cs with h' | h' | h'
  · exact absurd h (spell_lt hb hc (by rw [h]) h').ne
  · exact h'
  · exact absurd h.symm (spell_lt hc hb (by rw [h]) h').ne

theorem perm_map_exists {β γ : Type} (f : β → γ) : ∀ (vs : List γ) (us : List β),
    vs.Perm (us.map f) → ∃ us' : List β, us'.Perm us ∧ us'.map f = vs
  | [], us, h => by
    have := h.length_eq
    simp only [List.length_nil, List.length_map] at this
    obtain rfl := List.length_eq_zero_iff.1 this.symm
    exact ⟨[], List.Perm.refl _, rfl⟩
  | v :: vs, us, h => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (h.subset (List.mem_cons_self ..))
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hb
    have h' : vs.Perm ((p ++ q).map f) := by
      rw [List.map_append, List.map_cons] at h
      rw [List.map_append]
      exact List.Perm.cons_inv (h.trans List.perm_middle)
    obtain ⟨us', h1, rfl⟩ := perm_map_exists f vs (p ++ q) h'
    exact ⟨b :: us', (h1.cons b).trans List.perm_middle.symm, rfl⟩

theorem shift {x : α} {us : List (List α)} (hne : us ≠ []) (hnd : us.Nodup)
    (hu : ∀ u ∈ us, ∃ y c, x < y ∧ u = y :: c ++ [x])
    (hord : ∀ vs : List (List α), vs.Perm us → vs ≠ us → vs.flatten < us.flatten) :
    Div (us.length + 1) us.flatten := by
  obtain ⟨u0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨y0, c0, hy0, rfl⟩ := hu u0 (by simp)
  have hrest : ∀ u ∈ rest, ∃ y c, x < y ∧ u = y :: c ++ [x] :=
    fun u h => hu u (List.mem_cons_of_mem _ h)
  obtain ⟨cs, hcs, hcsy⟩ : ∃ cs : List (List α), cs.map (· ++ [x]) = rest ∧
      ∀ c ∈ cs, ∃ y c', x < y ∧ c = y :: c' := by
    refine ⟨rest.map List.dropLast, ?_, ?_⟩
    · rw [List.map_map]
      refine (List.map_congr_left ?_).trans (List.map_id _)
      intro u hu'
      obtain ⟨y, c, _, rfl⟩ := hrest u hu'
      simp only [Function.comp_apply, List.dropLast_concat, id]
    · intro c hc
      obtain ⟨u, hu', rfl⟩ := List.mem_map.1 hc
      obtain ⟨y, c, hy, rfl⟩ := hrest u hu'
      exact ⟨y, c, hy, List.dropLast_concat⟩
  subst hcs
  have hflat : ∀ ds : List (List α),
      (ds.map ([x] ++ ·)).flatten ++ [x] = [x] ++ (ds.map (· ++ [x])).flatten := by
    intro ds
    induction ds with
    | nil => simp
    | cons d ds ih =>
      rw [List.map_cons, List.map_cons, List.flatten_cons, List.flatten_cons, List.append_assoc,
        ih]
      simp [List.append_assoc]
  have hnew : ∀ ds : List (List α),
      ((y0 :: c0) :: (ds.map ([x] ++ ·) ++ [[x]])).flatten =
        ((y0 :: c0 ++ [x]) :: ds.map (· ++ [x])).flatten := by
    intro ds
    rw [List.flatten_cons, List.flatten_cons, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, hflat, List.append_assoc]
  refine ⟨(y0 :: c0) :: (cs.map ([x] ++ ·) ++ [[x]]), by simp, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_cons] at hnd
    have hcnd : cs.Nodup := List.Nodup.of_map _ hnd.2
    refine List.nodup_cons.2 ⟨?_, List.nodup_append.2
      ⟨hcnd.map (List.append_right_injective [x]), by simp, ?_⟩⟩
    · intro hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨d, _, hd⟩ := List.mem_map.1 hm
        simp at hd
        exact hy0.ne hd.1
      · simp at hm
        exact hy0.ne hm.1.symm
    · intro a ha b hb hab
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, c', _, rfl⟩ := hcsy d hd
      simp at hb
      subst hb
      simp at hab
  · intro u hu'
    rcases List.mem_cons.1 hu' with rfl | hu'
    · simp
    rcases List.mem_append.1 hu' with hu' | hu'
    · obtain ⟨d, _, rfl⟩ := List.mem_map.1 hu'
      simp
    · simp at hu'
      simp [hu']
  · rw [hnew]
  · intro vs hp hne'
    cases vs with
    | nil => simp at hp
    | cons h t =>
      by_cases hh : h = y0 :: c0
      · subst hh
        have hpt := List.Perm.cons_inv hp
        obtain ⟨A, B, rfl⟩ := List.append_of_mem (hpt.mem_iff.2 (by simp : [x] ∈ _))
        have hAB : (A ++ B).Perm (cs.map ([x] ++ ·)) :=
          List.Perm.cons_inv (a := [x])
            ((List.perm_middle.symm.trans hpt).trans (List.perm_append_singleton _ _))
        obtain ⟨cs', hcs', hmap⟩ := perm_map_exists _ _ _ hAB
        have hp' : ((y0 :: c0 ++ [x]) :: cs'.map (· ++ [x])).Perm
            ((y0 :: c0 ++ [x]) :: cs.map (· ++ [x])) := (hcs'.map _).cons _
        rw [hnew]
        cases B with
        | nil =>
          rw [List.append_nil] at hmap
          rw [← hmap, hnew]
          refine hord _ hp' fun he => hne' ?_
          rw [List.cons_inj_right] at he
          rw [← hmap, List.map_injective_iff.2 (List.append_left_injective [x]) he]
        | cons b B =>
          obtain ⟨d, hd, rfl⟩ := List.mem_map.1
            (hAB.subset (show b ∈ A ++ b :: B by simp))
          obtain ⟨y, d', hy, rfl⟩ := hcsy d hd
          refine lt_of_lt_of_le (b := ((y0 :: c0 ++ [x]) :: cs'.map (· ++ [x])).flatten) ?_ ?_
          · rw [← hnew, hmap]
            simp only [List.flatten_cons, List.flatten_append, List.append_assoc]
            exact lt_append_left _ (lt_append_left _ (List.Lex.cons (List.Lex.rel hy)))
          · rcases eq_or_ne ((y0 :: c0 ++ [x]) :: cs'.map (· ++ [x]))
              ((y0 :: c0 ++ [x]) :: cs.map (· ++ [x])) with he | he
            · rw [he]
            · exact (hord _ hp' he).le
      · have hm : h ∈ cs.map ([x] ++ ·) ++ [[x]] :=
          (List.mem_cons.1 (hp.subset (List.mem_cons_self ..))).resolve_left hh
        obtain ⟨h', rfl⟩ : ∃ h', h = x :: h' := by
          rcases List.mem_append.1 hm with hm | hm
          · obtain ⟨d, _, rfl⟩ := List.mem_map.1 hm
            exact ⟨d, rfl⟩
          · simp at hm
            exact ⟨[], hm⟩
        exact List.Lex.rel hy0

theorem decomp {x : α} {N Ls : ℕ} : ∀ (n : ℕ) (w : List α), w.length ≤ n →
    (∀ y ∈ w, x ≤ y) → w.head? ≠ some x →
    (∀ v : List α, v <:+: w → (∀ y ∈ v, x < y) → v.length < Ls) →
    ¬ List.replicate N x <:+: w →
    ∃ bs : List (T α (Ls + N)), (∀ t ∈ bs, Blk x t.1) ∧ spell bs <:+: w ∧
      spell bs <+: w ∧ w.length ≤ bs.length * (Ls + N) + Ls := by
  intro n
  induction n with
  | zero =>
    intro w hw _ _ _ _
    exact ⟨[], by simp, List.nil_infix, List.nil_prefix, by simp; omega⟩
  | succ n ih =>
    intro w hw hge hhd hv hx
    let v := w.takeWhile (fun y => decide (y ≠ x))
    let rest := w.dropWhile (fun y => decide (y ≠ x))
    have hwv : v ++ rest = w := List.takeWhile_append_dropWhile
    have hvgt : ∀ y ∈ v, x < y := fun y hy =>
      lt_of_le_of_ne (hge y (by rw [← hwv]; simp [hy]))
        (Ne.symm (by simpa using List.mem_takeWhile_imp hy))
    have hvlen := hv v (List.takeWhile_prefix _).isInfix hvgt
    by_cases hr : rest = []
    · refine ⟨[], by simp, List.nil_infix, List.nil_prefix, ?_⟩
      rw [hr, List.append_nil] at hwv
      rw [← hwv]
      omega
    let run := rest.takeWhile (fun y => decide (y = x))
    let rest' := rest.dropWhile (fun y => decide (y = x))
    have hrr : run ++ rest' = rest := List.takeWhile_append_dropWhile
    have hrun : run = List.replicate run.length x :=
      List.eq_replicate_iff.2 ⟨rfl, fun y hy => by simpa using List.mem_takeWhile_imp hy⟩
    have hrhd : rest.head hr = x := by
      have := List.head_dropWhile_not (fun y => decide (y ≠ x))  hr
      simpa [rest] using this
    have hrunpos : 0 < run.length := by
      obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil hr
      have : z = x := by simpa [hz] using hrhd
      subst this
      simp [run, hz]
    have hrunN : run.length < N := by
      by_contra hcon
      apply hx
      have h1 : List.replicate N x <:+: run := by
        rw [hrun, show run.length = N + (run.length - N) by omega, List.replicate_add]
        exact (List.prefix_append _ _).isInfix
      exact h1.trans ((List.takeWhile_prefix _).isInfix.trans
        (List.dropWhile_suffix _).isInfix)
    have hvne : v ≠ [] := by
      intro hv0
      apply hhd
      rw [← hwv, hv0, List.nil_append, List.head?_eq_some_head hr, hrhd]
    have hr'w : rest' <:+ w := (List.dropWhile_suffix _).trans (List.dropWhile_suffix _)
    have hlen : w.length = v.length + run.length + rest'.length := by
      rw [← hwv, ← hrr, List.length_append, List.length_append]
      omega
    have hr'hd : rest'.head? ≠ some x := by
      intro hh
      have hne' : rest' ≠ [] := by
        intro h0
        rw [h0] at hh
        simp at hh
      rw [List.head?_eq_some_head hne', Option.some_inj] at hh
      have := List.head_dropWhile_not (fun y => decide (y = x)) hne'
      simp at this
      exact this hh
    obtain ⟨bs, hb1, _, hb3, hb4⟩ := ih rest' (by omega)
      (fun y hy => hge y (hr'w.subset hy)) hr'hd
      (fun v' hv' h' => hv v' (hv'.trans hr'w.isInfix) h')
      (fun h' => hx (h'.trans hr'w.isInfix))
    let t : T α (Ls + N) := ⟨v ++ run, by rw [List.length_append]; omega⟩
    have hpre : spell (t :: bs) <+: w := by
      rw [spell_cons, ← hwv, ← hrr, ← List.append_assoc]
      exact (List.prefix_append_right_inj _).2 hb3
    refine ⟨t :: bs, ?_, hpre.isInfix, hpre, ?_⟩
    · intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨v, run.length, hvne, hrunpos, hvgt, by rw [← hrun]⟩
      · exact hb1 s hs
    · rw [List.length_cons, Nat.succ_mul]
      omega

theorem insert_step {x : α} {N m Ls LT : ℕ} (hm : 0 < m) {P : α → Prop}
    (hP : ∀ y, P y → x < y)
    (hLs : ∀ w : List α, (∀ y ∈ w, P y) → Ls ≤ w.length → Pow N w ∨ Div (m + 1) w)
    (hLT : ∀ bs : List (T α (Ls + N)), LT ≤ bs.length → Pow N bs ∨ Div m bs)
    (w : List α) (hw : ∀ y ∈ w, y = x ∨ P y) (hlen : N + LT * (Ls + N) + Ls + 1 ≤ w.length) :
    Pow N w ∨ Div (m + 1) w := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnp, hnd⟩ := hcon
  have hx : ¬ List.replicate N x <:+: w := fun h => hnp ⟨[x], by simp, by
    have : (List.replicate N [x]).flatten = List.replicate N x := by simp
    rwa [this]⟩
  have hv : ∀ v : List α, v <:+: w → (∀ y ∈ v, x < y) → v.length < Ls := by
    intro v hv hgt
    by_contra hl
    rcases hLs v (fun y hy => (hw y (hv.subset hy)).resolve_left (hgt y hy).ne') (by omega)
      with h | h
    · exact hnp (h.mono hv)
    · exact hnd (h.mono hv)
  let w' := w.dropWhile (fun y => decide (y = x))
  let run := w.takeWhile (fun y => decide (y = x))
  have hrw : run ++ w' = w := List.takeWhile_append_dropWhile
  have hrunN : run.length < N := by
    by_contra hc
    apply hx
    have hrun : run = List.replicate run.length x :=
      List.eq_replicate_iff.2 ⟨rfl, fun y hy => by simpa using List.mem_takeWhile_imp hy⟩
    have h1 : List.replicate N x <:+: run := by
      rw [hrun, show run.length = N + (run.length - N) by omega, List.replicate_add]
      exact (List.prefix_append _ _).isInfix
    exact h1.trans (List.takeWhile_prefix _).isInfix
  have hw'w : w' <:+ w := List.dropWhile_suffix _
  have hhd : w'.head? ≠ some x := by
    intro hh
    have hne' : w' ≠ [] := by
      intro h0
      rw [h0] at hh
      simp at hh
    rw [List.head?_eq_some_head hne', Option.some_inj] at hh
    have := List.head_dropWhile_not (fun y => decide (y = x)) hne'
    simp at this
    exact this hh
  obtain ⟨bs, hblk, hinf, _, hbl⟩ := decomp (Ls := Ls) (N := N) w'.length w' le_rfl
    (fun y hy => (hw y (hw'w.subset hy)).elim (fun h => h.ge) (fun h => (hP y h).le))
    hhd (fun v h => hv v (h.trans hw'w.isInfix)) (fun h => hx (h.trans hw'w.isInfix))
  have hlw : w.length = run.length + w'.length := by rw [← hrw, List.length_append]
  have hLTle : LT ≤ bs.length := by
    by_contra hc
    have : bs.length * (Ls + N) ≤ LT * (Ls + N) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hsw : spell bs <:+: w := hinf.trans hw'w.isInfix
  rcases hLT bs hLTle with ⟨u, hu, huinf⟩ | ⟨us, husl, husn, husne, husinf, hord⟩
  · apply hnp
    refine ⟨spell u, ?_, ?_⟩
    · obtain ⟨t, u', rfl⟩ := List.exists_cons_of_ne_nil hu
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      have : t ∈ bs := huinf.subset (by simp [List.replicate_succ])
      rw [spell_cons]
      simp [(hblk t this).ne_nil]
    · have := (spell_infix huinf).trans hsw
      rwa [spell_flatten, List.map_replicate] at this
  · apply hnd
    have hblku : ∀ u ∈ us, ∀ t ∈ u, Blk x t.1 := fun u hu t ht =>
      hblk t (husinf.subset (List.mem_flatten.2 ⟨u, hu, ht⟩))
    have hlenim : (us.map spell).length + 1 = m + 1 := by rw [List.length_map, husl]
    have key' : Div (m + 1) (us.map spell).flatten := by
      rw [← hlenim]
      refine shift (x := x) ?_ ?_ ?_ ?_
      · intro h
        rw [List.map_eq_nil_iff] at h
        rw [h] at husl
        simp at husl
        omega
      · exact husn.map_on fun a ha b hb h => spell_inj (hblku a ha) (hblku b hb) h
      · intro u' hu'
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hu'
        obtain ⟨u1, t, rfl⟩ := (List.eq_nil_or_concat' u).resolve_left (husne u hu)
        obtain ⟨y, c, hy, hc⟩ := (hblku _ hu t (by simp)).last
        cases u1 with
        | nil => exact ⟨y, c, hy, by simp [spell, hc]⟩
        | cons t1 u1 =>
          obtain ⟨y1, t1', hy1, ht1⟩ := (hblku _ hu t1 (by simp)).head
          exact ⟨y1, t1' ++ spell u1 ++ (y :: c), hy1, by simp [spell, ht1, hc]⟩
      · intro vs hp hne'
        obtain ⟨us', hus', rfl⟩ := perm_map_exists _ _ _ hp
        rw [← spell_flatten, ← spell_flatten]
        refine spell_lt (x := x) ?_ ?_ ?_ (hord us' hus' fun h => hne' (by rw [h]))
        · intro t ht
          obtain ⟨u, hu, htu⟩ := List.mem_flatten.1 ht
          exact hblku u (hus'.subset hu) t htu
        · intro t ht
          obtain ⟨u, hu, htu⟩ := List.mem_flatten.1 ht
          exact hblku u hu t htu
        · rw [spell_flatten, spell_flatten]
          exact ((hus'.map spell).flatten).length_eq
    exact key'.mono (by rw [← spell_flatten]; exact (spell_infix husinf).trans hsw)

theorem main (N : ℕ) : ∀ (m : ℕ) (α : Type) [LinearOrder α] [Finite α], ∃ L : ℕ,
    ∀ w : List α, L ≤ w.length → Pow N w ∨ Div (m + 1) w := by
  intro m
  induction m with
  | zero =>
    intro α _ _
    refine ⟨1, fun w hw => Or.inr ⟨[w], rfl, by simp, ?_, by simp, ?_⟩⟩
    · intro u hu
      simp at hu
      subst hu
      exact List.ne_nil_of_length_pos hw
    · intro vs hp hne
      exact absurd (List.perm_singleton.1 hp) hne
  | succ m ih =>
    intro α _ _
    have := Fintype.ofFinite α
    suffices h : ∀ s : Finset α, ∃ L : ℕ, ∀ w : List α, (∀ y ∈ w, y ∈ s) → L ≤ w.length →
        Pow N w ∨ Div (m + 1 + 1) w by
      obtain ⟨L, hL⟩ := h Finset.univ
      exact ⟨L, fun w hw => hL w (fun y _ => Finset.mem_univ y) hw⟩
    intro s
    induction s using Finset.induction_on_min with
    | empty =>
      refine ⟨1, fun w hw hl => ?_⟩
      cases w with
      | nil => simp at hl
      | cons y w => exact absurd (hw y (by simp)) (by simp)
    | insert x s hxs ihs =>
      obtain ⟨Ls, hLs⟩ := ihs
      obtain ⟨LT, hLT⟩ := ih (T α (Ls + N))
      exact ⟨N + LT * (Ls + N) + Ls + 1, fun w hw hl =>
        insert_step (Nat.succ_pos m) (P := (· ∈ s)) hxs hLs hLT w
          (fun y hy => Finset.mem_insert.1 (hw y hy)) hl⟩

theorem shirshov (r N m : ℕ) : ∃ L : ℕ, ∀ w : List (Fin r), L ≤ w.length →
    (∃ u : List (Fin r), u ≠ [] ∧ (List.replicate N u).flatten <:+: w) ∨
    ∃ u : Fin m → List (Fin r), (List.ofFn u).flatten <:+: w ∧
      ∀ π : Equiv.Perm (Fin m), π ≠ 1 → (List.ofFn (u ∘ π)).flatten < (List.ofFn u).flatten := by
  cases m with
  | zero =>
    exact ⟨0, fun w _ => Or.inr ⟨Fin.elim0, by simp,
      fun π hπ => absurd (Subsingleton.elim π 1) hπ⟩⟩
  | succ m =>
    obtain ⟨L, hL⟩ := main N m (Fin r)
    refine ⟨L, fun w hw => ?_⟩
    rcases hL w hw with h | ⟨us, hl, hn, _, hinf, hord⟩
    · exact Or.inl h
    · refine Or.inr ⟨fun i => us[i.1]'(by omega), ?_⟩
      have hof : List.ofFn (fun i : Fin (m + 1) => us[i.1]'(by omega)) = us :=
        List.ext_getElem (by rw [List.length_ofFn, hl]) (fun i h1 h2 => by rw [List.getElem_ofFn])
      refine ⟨by rw [hof]; exact hinf, fun π hπ => ?_⟩
      rw [hof]
      refine hord _ ((Equiv.Perm.ofFn_comp_perm π _).trans (List.Perm.of_eq hof)) fun he => hπ ?_
      have he' := List.ofFn_injective (he.trans hof.symm)
      ext i
      have := congrFun he' i
      simp only [Function.comp_apply] at this
      simpa using (hn.getElem_inj_iff).1 this

end ArtinAllFieldsProofs.ShirshovLemma
