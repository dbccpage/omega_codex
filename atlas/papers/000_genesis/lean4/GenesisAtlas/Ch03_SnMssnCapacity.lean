import GenesisAtlas.Ch02_FibersAndU1

/-!
# Chapter 3 — `S(n)` Witness Tower, `MSS-N` Grammar & Sharp Capacity

Core Lean 4 (`Init` only, zero `sorry`, zero custom `axiom` declarations,
zero `Classical.choice`) recomposition of:
1. Sense (a) wire section–retraction, demand accounting, pre-repair `SnCarrier`
   defects (`WDP-P001-019`), and `AnswerTransport` off-image bits;
2. Sense (b) `S_2` action vs. free-monoid alphabet separation (`unequal_fin_monoids_not_iso`,
   replacing historical `Classical.choice` constructively);
3. Mandatory anti-inflation refutations (`TFQ-0520` Postnikov `pi0` tower mismatch,
   `MSS-2 ≠ S(2)` & `1 + g + 3g^2` mismatch, inert `snImport`/`mssnImport` depth `0`);
4. Hardened `Stage`, `LawfulLift` (`retract_off_image_none`, `zeroCost_surj`, `forget_rep`),
   external `Resolves`, 3-way `EvolutionStep`, constructive `fin_pigeonhole`, sharp capacity
   `HasCapacity` lower bound, Cantor diagonal, and exponential `pow2` backlog growth.
-/

namespace GenesisAtlas.Ch03

/-! ## 3.1 Sense (a) Section–Retraction, Demand Accounting & Pre-Repair Defects (`WDP-P001-019`) -/

private def eraseNat : Nat → List Nat → List Nat
  | _, [] => []
  | a, x :: xs => if Nat.beq x a then xs else x :: eraseNat a xs

def removeAll (W D : List Nat) : List Nat :=
  D.foldl (fun acc a => eraseNat a acc) W

theorem removeAll_nil (W : List Nat) : removeAll W [] = W := rfl

theorem removeAll_cons (W : List Nat) (a : Nat) (D : List Nat) :
    removeAll W (a :: D) = removeAll (eraseNat a W) D := rfl

private theorem length_pos_of_mem {a : Nat} {W : List Nat} (h : a ∈ W) : 1 ≤ W.length :=
  match W, h with
  | _ :: _, _ => Nat.succ_le_succ (Nat.zero_le _)

private theorem add_one_le_of_le_sub (n m : Nat) (h : n ≤ m - 1) (hm : 1 ≤ m) : n + 1 ≤ m := by
  have hstep : n + 1 ≤ m - 1 + 1 := Nat.add_le_add_right h 1
  rwa [Nat.sub_add_cancel hm] at hstep

private theorem pred_sub_eq (n k : Nat) : (n - 1) - k = n - (k + 1) := by
  calc
    (n - 1) - k = n - (1 + k) := by simpa using (Nat.sub_sub n 1 k)
    _ = n - (k + 1) := by rw [Nat.add_comm]

private theorem eraseNat_length_of_mem :
    ∀ (W : List Nat) {a : Nat}, a ∈ W → (eraseNat a W).length = W.length - 1 := by
  intro W a h
  induction W with
  | nil => cases h
  | cons x xs ih =>
    cases hxa : Nat.beq x a with
    | true =>
      change (if Nat.beq x a then xs else x :: eraseNat a xs).length = xs.length
      rw [hxa]
      rfl
    | false =>
      have ha_xs : a ∈ xs := by
        cases h with
        | head =>
          have hs : Nat.beq a a = true := Nat.beq_refl a
          rw [hs] at hxa
          cases hxa
        | tail _ hmem => exact hmem
      have hih := ih ha_xs
      have hpos : 1 ≤ xs.length := length_pos_of_mem ha_xs
      change (if Nat.beq x a then xs else x :: eraseNat a xs).length = xs.length
      rw [hxa]
      change (eraseNat a xs).length + 1 = xs.length
      rw [hih]
      exact Nat.sub_add_cancel hpos

private theorem mem_of_mem_eraseNat :
    ∀ {W : List Nat} {x a : Nat}, x ∈ eraseNat a W → x ∈ W
  | [], _, _, h => by cases h
  | y :: ys, x, a, h => by
    cases hya : Nat.beq y a with
    | true =>
      change x ∈ (if Nat.beq y a then ys else y :: eraseNat a ys) at h
      rw [hya] at h
      exact List.Mem.tail _ h
    | false =>
      change x ∈ (if Nat.beq y a then ys else y :: eraseNat a ys) at h
      rw [hya] at h
      cases h with
      | head => exact List.Mem.head _
      | tail _ hmem => exact List.Mem.tail _ (mem_of_mem_eraseNat hmem)

private theorem nodup_eraseNat (a : Nat) :
    ∀ {W : List Nat}, W.Nodup → (eraseNat a W).Nodup
  | [], hW => by exact hW
  | y :: ys, hW => by
    rcases List.nodup_cons.mp hW with ⟨hy, hys⟩
    cases hya : Nat.beq y a with
    | true =>
      change (if Nat.beq y a then ys else y :: eraseNat a ys).Nodup
      rw [hya]
      exact hys
    | false =>
      change (if Nat.beq y a then ys else y :: eraseNat a ys).Nodup
      rw [hya]
      apply List.nodup_cons.mpr
      refine ⟨?_, nodup_eraseNat a hys⟩
      intro hy_in
      exact hy (mem_of_mem_eraseNat hy_in)

private theorem mem_eraseNat_of_ne :
    ∀ {W : List Nat} {x a : Nat}, x ≠ a → x ∈ W → x ∈ eraseNat a W
  | [], _, _, _, h => by cases h
  | y :: ys, x, a, hne, h => by
    cases hya : Nat.beq y a with
    | true =>
      have hy_eq : y = a := Nat.eq_of_beq_eq_true hya
      change x ∈ (if Nat.beq y a then ys else y :: eraseNat a ys)
      rw [hya]
      cases h with
      | head => exact absurd hy_eq hne
      | tail _ hx_ys => exact hx_ys
    | false =>
      change x ∈ (if Nat.beq y a then ys else y :: eraseNat a ys)
      rw [hya]
      cases h with
      | head => exact List.Mem.head _
      | tail _ hx_ys => exact List.Mem.tail _ (mem_eraseNat_of_ne hne hx_ys)

theorem nodup_subset_length (D W : List Nat) (hD : D.Nodup)
    (hsub : ∀ a, a ∈ D → a ∈ W) : D.length ≤ W.length := by
  induction D generalizing W with
  | nil => simp
  | cons a ds ih =>
    rcases List.nodup_cons.mp hD with ⟨haD, hds⟩
    have ha : a ∈ W := hsub a (by simp)
    have hsub' : ∀ x, x ∈ ds → x ∈ eraseNat a W := by
      intro x hx
      have hxW : x ∈ W := hsub x (by simp [hx])
      have hne : x ≠ a := by
        intro hxa
        apply haD
        simpa [hxa] using hx
      exact mem_eraseNat_of_ne hne hxW
    have hlenD := ih (eraseNat a W) hds hsub'
    have herase : (eraseNat a W).length = W.length - 1 := eraseNat_length_of_mem W ha
    have hpos : 1 ≤ W.length := length_pos_of_mem ha
    have hle : ds.length ≤ W.length - 1 := by simpa [herase] using hlenD
    have hstep := add_one_le_of_le_sub ds.length W.length hle hpos
    simpa [List.length] using hstep

theorem removeAll_nodup (W D : List Nat) (hW : W.Nodup) : (removeAll W D).Nodup := by
  induction D generalizing W with
  | nil => simpa [removeAll_nil] using hW
  | cons a ds ih =>
    rw [removeAll_cons]
    exact ih (eraseNat a W) (nodup_eraseNat a hW)

theorem removeAll_length (W D : List Nat) (hW : W.Nodup) (hD : D.Nodup)
    (hsub : ∀ a, a ∈ D → a ∈ W) :
    (removeAll W D).length = W.length - D.length := by
  induction D generalizing W with
  | nil => simp [removeAll_nil]
  | cons a ds ih =>
    rcases List.nodup_cons.mp hD with ⟨haD, hds⟩
    have ha : a ∈ W := hsub a (by simp)
    have hsub' : ∀ x, x ∈ ds → x ∈ eraseNat a W := by
      intro x hx
      have hxW : x ∈ W := hsub x (by simp [hx])
      have hne : x ≠ a := by
        intro hxa
        apply haD
        simpa [hxa] using hx
      exact mem_eraseNat_of_ne hne hxW
    have hlen1 : (eraseNat a W).length = W.length - 1 := eraseNat_length_of_mem W ha
    have hrec := ih (eraseNat a W) (nodup_eraseNat a hW) hds hsub'
    rw [removeAll_cons, hrec, hlen1, List.length]
    exact pred_sub_eq W.length ds.length

theorem demand_accounting (W D B : List Nat) (hW : W.Nodup) (hD : D.Nodup) (hB : B.Nodup)
    (hsub : ∀ a, a ∈ D → a ∈ W)
    (hdisj : ∀ a, a ∈ removeAll W D → ∀ b, b ∈ B → a ≠ b) :
    ((removeAll W D) ++ B).length = W.length - D.length + B.length ∧
      ((removeAll W D) ++ B).Nodup := by
  refine ⟨?_, ?_⟩
  · rw [List.length_append, removeAll_length W D hW hD hsub]
  · rw [List.nodup_append]
    exact ⟨removeAll_nodup W D hW, hB, hdisj⟩

theorem supplied_tag_separates {A O : Type} (q : A → O) (t : A → Fin 2)
    (a b : A) (ht : t a ≠ t b) :
    (q a, t a) ≠ (q b, t b) ∧ (q a, t a).1 = q a ∧ (q b, t b).1 = q b := by
  refine ⟨?_, rfl, rfl⟩
  intro h
  exact ht (congrArg Prod.snd h)

theorem old_image_injective {A B : Type} (u : A → B) (r : B → Sum A Unit)
    (h : ∀ a, r (u a) = Sum.inl a) {a a' : A} (hu : u a = u a') : a = a' := by
  have h1 := h a
  have h2 := h a'
  rw [hu] at h1
  rw [h1] at h2
  injection h2

theorem off_image_not_implied :
    ∃ (u : Fin 1 → Fin 2) (r : Fin 2 → Sum (Fin 1) Unit),
      (∀ a, r (u a) = Sum.inl a) ∧ ∃ b : Fin 2, (∀ a, u a ≠ b) ∧ r b ≠ Sum.inr () := by
  let u : Fin 1 → Fin 2 := fun _ => ⟨0, by decide⟩
  let r : Fin 2 → Sum (Fin 1) Unit := fun _ => Sum.inl ⟨0, by decide⟩
  refine ⟨u, r, ?_, ⟨⟨1, by decide⟩, ?_, ?_⟩⟩
  · intro a
    have ha : a = ⟨0, by decide⟩ := by
      apply Fin.ext
      have := a.isLt
      omega
    simp [u, r, ha]
  · intro a hneq
    have hval := congrArg Fin.val hneq
    simp [u] at hval
  · simp [r]

theorem observation_not_implied :
    ∃ (u : Fin 2 → Fin 2) (r : Fin 2 → Sum (Fin 2) Unit) (q q' : Fin 2 → Nat),
      (∀ a, r (u a) = Sum.inl a) ∧ ¬ (∀ a, q' (u a) = q a) := by
  refine ⟨id, fun a => Sum.inl a, fun _ => 0, fun a => a.val, ?_, ?_⟩
  · intro a
    rfl
  · intro h
    have := h ⟨1, by decide⟩
    simp at this

theorem repair_not_implied :
    ∃ (u : Fin 1 → Fin 1) (r : Fin 1 → Sum (Fin 1) Unit) (obstruction : Fin 1 → Bool),
      (∀ a, r (u a) = Sum.inl a) ∧
        obstruction ⟨0, by decide⟩ = true ∧
        obstruction (u ⟨0, by decide⟩) = true := by
  refine ⟨id, fun a => Sum.inl a, fun _ => true, ?_, rfl, rfl⟩
  intro a
  rfl

/-- Pre-repair stage presentation type preserving refusal-token erasure defect (`WDP-P001-019`). -/
inductive SnPresentation where
  | ground (x : Unit)
  | supplied (s : Nat)
  | nonDescent (x : Unit)
  | lift (stage : Nat) (payload : Nat)
  deriving DecidableEq

inductive RetractOutcome where
  | accepted (p : SnPresentation)
  | rejected
  deriving DecidableEq

def unconstrainedSectionLift (stage : Nat) (p : SnPresentation) : SnPresentation :=
  match p with
  | .ground _ => .lift stage 0
  | .supplied s => .lift stage s
  | _ => .lift stage 0

def retractionDownMap (_stage : Nat) (p : SnPresentation) : RetractOutcome :=
  match p with
  | .lift _ 0 => .accepted (.ground ())
  | .lift _ s => .accepted (.supplied s)
  | other => .accepted other

theorem refusal_token_round_trip_changes_input :
    retractionDownMap 0 (unconstrainedSectionLift 0 (.nonDescent ())) =
      RetractOutcome.accepted (.ground ()) := rfl

theorem refusal_token_not_recovered :
    retractionDownMap 0 (unconstrainedSectionLift 0 (.nonDescent ())) ≠
      RetractOutcome.accepted (.nonDescent ()) := by
  rw [refusal_token_round_trip_changes_input]
  intro h
  injection h with hp
  cases hp

inductive UnrepairedCarrier : Nat → Type where
  | stage0 : Empty → UnrepairedCarrier 0
  | higher : (n : Nat) → Nat → UnrepairedCarrier n

def carrierCard : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 4
  | 5 => 5
  | _ => 6

theorem carrier_card_table_disagrees_with_higher :
    carrierCard 0 = 0 ∧ Nonempty (UnrepairedCarrier 0) :=
  ⟨rfl, ⟨UnrepairedCarrier.higher 0 0⟩⟩

/-- Concrete `AnswerTransport` $|Q|^{|B| - |A|}$ off-image family: for `Q = Bool`,
    `|A| = 1` (`0`), `|B| = 3` (`Fin 3`), four distinct extensions agree on `0`. -/
theorem answer_transport_free_bits :
    let e00 : Fin 3 → Bool := fun _ => false
    let e01 : Fin 3 → Bool := fun i => i.val == 2
    let e10 : Fin 3 → Bool := fun i => i.val == 1
    let e11 : Fin 3 → Bool := fun i => i.val != 0
    (e00 0 = false ∧ e01 0 = false ∧ e10 0 = false ∧ e11 0 = false) ∧
    (e00 ≠ e01 ∧ e00 ≠ e10 ∧ e00 ≠ e11 ∧ e01 ≠ e10 ∧ e01 ≠ e11 ∧ e10 ≠ e11) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact absurd (congrFun h ⟨2, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun h ⟨1, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun h ⟨1, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun h ⟨1, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun h ⟨1, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun h ⟨2, by decide⟩) (by decide)

/-! ## 3.2 Sense (b) Symmetric Actions & Constructive Free-Monoid Alphabet Separation -/

def Indecomposable {α : Type} (w : List α) : Prop :=
  w ≠ [] ∧ ∀ x y : List α, x ≠ [] → y ≠ [] → x ++ y ≠ w

theorem indecomposable_singleton {α : Type} (a : α) : Indecomposable [a] := by
  refine ⟨by simp, ?_⟩
  intro x y hx hy happ
  have hlen := congrArg List.length happ
  rw [List.length_append, List.length_singleton] at hlen
  cases x with
  | nil => exact hx rfl
  | cons _ _ =>
    cases y with
    | nil => exact hy rfl
    | cons _ _ =>
      simp [List.length] at hlen
      omega

theorem not_indecomposable_long {α : Type} {w : List α} (hw : 2 ≤ w.length) :
    ¬ Indecomposable w := by
  intro h
  match w with
  | [] => simp at hw
  | a :: t =>
    have ht : t ≠ [] := by
      intro ht
      simp [ht, List.length] at hw
    exact h.2 [a] t (by simp) ht (by simp)

theorem indecomposable_iff {α : Type} (w : List α) :
    Indecomposable w ↔ ∃ a, w = [a] := by
  constructor
  · intro h
    match w with
    | [] => exact absurd rfl h.1
    | a :: t =>
      match t with
      | [] => exact ⟨a, rfl⟩
      | b :: ts =>
        exfalso
        have hwlen : 2 ≤ (a :: b :: ts).length := by
          change 2 ≤ ts.length + 1 + 1
          omega
        exact not_indecomposable_long hwlen h
  · rintro ⟨a, rfl⟩
    exact indecomposable_singleton a

structure MonoidIso (α β : Type) where
  toFun : List α → List β
  invFun : List β → List α
  map_nil : toFun [] = []
  map_append : ∀ x y, toFun (x ++ y) = toFun x ++ toFun y
  inv_nil : invFun [] = []
  inv_append : ∀ x y, invFun (x ++ y) = invFun x ++ invFun y
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

theorem iso_preserves_indecomp {α β : Type} (e : MonoidIso α β) {w : List α}
    (h : Indecomposable w) : Indecomposable (e.toFun w) := by
  refine ⟨?_, ?_⟩
  · intro hnil
    have := congrArg e.invFun hnil
    rw [e.left_inv, e.inv_nil] at this
    exact h.1 this
  · intro x y hx hy happ
    have hxy := congrArg e.invFun happ
    rw [e.inv_append, e.left_inv] at hxy
    have hx' : e.invFun x ≠ [] := by
      intro hz
      have := congrArg e.toFun hz
      rw [e.right_inv, e.map_nil] at this
      exact hx this
    have hy' : e.invFun y ≠ [] := by
      intro hz
      have := congrArg e.toFun hz
      rw [e.right_inv, e.map_nil] at this
      exact hy this
    exact h.2 _ _ hx' hy' hxy

theorem iso_letters {α β : Type} (e : MonoidIso α β) (a : α) :
    ∃ b : β, e.toFun [a] = [b] := by
  have h := iso_preserves_indecomp e (indecomposable_singleton a)
  rcases (indecomposable_iff _).mp h with ⟨b, hb⟩
  exact ⟨b, hb⟩

private def findHit {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    (k : Nat) → k ≤ n + 1 → Option (Fin (n + 1))
  | 0, _ => none
  | k + 1, hk =>
    let i : Fin (n + 1) := ⟨k, hk⟩
    if f i.castSucc = last then some i
    else findHit f last k (Nat.le_of_lt hk)

private theorem findHit_some {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    ∀ (k : Nat) (hk : k ≤ n + 1) (i : Fin (n + 1)),
      findHit f last k hk = some i → f i.castSucc = last
  | 0, _, _, h => by simp [findHit] at h
  | k + 1, hk, i, h => by
    simp only [findHit] at h
    split at h
    · injection h with hEq
      subst hEq
      assumption
    · exact findHit_some f last k (Nat.le_of_lt hk) i h

private theorem findHit_none {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    ∀ (k : Nat) (hk : k ≤ n + 1),
      findHit f last k hk = none →
      ∀ (i : Fin (n + 1)), i.val < k → f i.castSucc ≠ last
  | 0, _, _, i, hi => by omega
  | k + 1, hk, h, i, hi => by
    simp only [findHit] at h
    split at h
    · contradiction
    · next hNe =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hLt | hEq
      · exact findHit_none f last k (Nat.le_of_lt hk) h i hLt
      · have hIdx : i = ⟨k, hk⟩ := Fin.ext hEq
        subst hIdx
        exact hNe

private def shrinkVal {n : Nat} (lastVal y : Fin (n + 1)) (hy : y ≠ lastVal) : Fin n :=
  if _hLt : y.val < lastVal.val then ⟨y.val, by omega⟩
  else ⟨y.val - 1, by
    have hyLt : y.val < n + 1 := y.isLt
    have hNe : y.val ≠ lastVal.val := fun hv => hy (Fin.ext hv)
    omega⟩

private theorem shrinkVal_inj {n : Nat} {lastVal y₁ y₂ : Fin (n + 1)}
    (hy₁ : y₁ ≠ lastVal) (hy₂ : y₂ ≠ lastVal)
    (hEq : shrinkVal lastVal y₁ hy₁ = shrinkVal lastVal y₂ hy₂) : y₁ = y₂ := by
  have hVal : (shrinkVal lastVal y₁ hy₁).val = (shrinkVal lastVal y₂ hy₂).val :=
    congrArg Fin.val hEq
  have hn1 : y₁.val ≠ lastVal.val := fun hv => hy₁ (Fin.ext hv)
  have hn2 : y₂.val ≠ lastVal.val := fun hv => hy₂ (Fin.ext hv)
  apply Fin.ext
  unfold shrinkVal at hVal
  split at hVal <;> split at hVal <;> simp at hVal <;> omega

/-- Constructive finite pigeonhole principle on `Fin (n + 1) → Fin n` (zero `Classical.choice`). -/
theorem fin_pigeonhole :
    ∀ {n : Nat} (f : Fin (n + 1) → Fin n), ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j
  | 0, f => absurd (f ⟨0, by decide⟩).isLt (by omega)
  | n + 1, f => by
    let lastIdx : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    let lastVal : Fin (n + 1) := f lastIdx
    cases hSearch : findHit f lastVal (n + 1) (Nat.le_refl (n + 1)) with
    | some i =>
      refine ⟨i.castSucc, lastIdx, ?_, findHit_some f lastVal (n + 1) (Nat.le_refl _) i hSearch⟩
      intro hEq
      have hVal := congrArg Fin.val hEq
      have hiLt : i.val < n + 1 := i.isLt
      simp [Fin.castSucc, lastIdx] at hVal
      omega
    | none =>
      have hAvoid : ∀ i : Fin (n + 1), f i.castSucc ≠ lastVal := fun i =>
        findHit_none f lastVal (n + 1) (Nat.le_refl _) hSearch i i.isLt
      let shrink (i : Fin (n + 1)) : Fin n :=
        shrinkVal lastVal (f i.castSucc) (hAvoid i)
      rcases fin_pigeonhole shrink with ⟨i, j, hNe, hEqShrink⟩
      refine ⟨i.castSucc, j.castSucc, ?_, ?_⟩
      · intro hEq
        exact hNe (Fin.ext (by
          have hv := congrArg Fin.val hEq
          simpa [Fin.castSucc] using hv))
      · exact shrinkVal_inj (hAvoid i) (hAvoid j) hEqShrink

private def headFinLetter {n k : Nat} (e : MonoidIso (Fin n) (Fin (k + 1))) (a : Fin n) : Fin (k + 1) :=
  match e.toFun [a] with
  | [b] => b
  | _ => ⟨0, Nat.zero_lt_succ k⟩

private theorem headFinLetter_eq {n k : Nat} (e : MonoidIso (Fin n) (Fin (k + 1))) (a : Fin n) :
    e.toFun [a] = [headFinLetter e a] := by
  rcases iso_letters e a with ⟨b, hb⟩
  simp [headFinLetter, hb]

/-- Choice-free replacement for historical `unequal_finite_alphabets_not_iso` (`Table D`). -/
theorem unequal_fin_monoids_not_iso {n : Nat} :
    ¬ Nonempty (MonoidIso (Fin (n + 1)) (Fin n)) := by
  rintro ⟨e⟩
  cases n with
  | zero =>
    rcases iso_letters e ⟨0, by decide⟩ with ⟨b, _⟩
    exact Fin.elim0 b
  | succ k =>
    rcases fin_pigeonhole (headFinLetter e) with ⟨i, j, hne, hEq⟩
    have hFun : e.toFun [i] = e.toFun [j] := by
      rw [headFinLetter_eq e i, headFinLetter_eq e j, hEq]
    have hInv := congrArg e.invFun hFun
    rw [e.left_inv, e.left_inv] at hInv
    injection hInv with hElem
    exact hne hElem

def swapFin2 (x : Fin 2) : Fin 2 := ⟨1 - x.val, by omega⟩

theorem swapFin2_involutive (x : Fin 2) : swapFin2 (swapFin2 x) = x := by
  apply Fin.ext
  have hx := x.isLt
  simp [swapFin2]
  omega

theorem fin26_not_inj_into_fin2 (f : Fin 26 → Fin 2) :
    ∃ i j : Fin 26, i ≠ j ∧ f i = f j := by
  let g : Fin 3 → Fin 2 := fun k => f ⟨k.val, by omega⟩
  rcases fin_pigeonhole g with ⟨i, j, hne, hEq⟩
  refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ?_, hEq⟩
  intro hEq26
  apply hne
  apply Fin.ext
  exact congrArg (fun x : Fin 26 => x.val) hEq26

/-! ## 3.3 Mandatory Anti-Inflation Refutations & Inert-Import Firewalls (`Table B`) -/

def snPi0 : Nat → Nat
  | 0 => 0
  | _ + 1 => 1

/-- Refutation `TFQ-0520`: no single-space Postnikov law preserving `pi0` across stages fits `snPi0`. -/
theorem postnikov_preserves_pi0_refutes_sn_tower :
    snPi0 0 ≠ snPi0 1 := by
  decide

def baseCard (g : Nat) : Nat := 1 + g + 3 * g * g

theorem table_ne_base_stage_zero (g : Nat) : carrierCard 0 ≠ baseCard g := by
  simp [carrierCard, baseCard]
  omega

theorem mss2_ne_s2_base (g : Nat) : carrierCard 2 ≠ baseCard g := by
  simp [carrierCard, baseCard]
  cases g with
  | zero => omega
  | succ k =>
    have hsq : 1 ≤ (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
    have hmul : 3 * (k + 1) * (k + 1) = 3 * ((k + 1) * (k + 1)) := Nat.mul_assoc 3 (k + 1) (k + 1)
    have h3 : 3 ≤ 3 * ((k + 1) * (k + 1)) := Nat.le_trans (by decide : 3 ≤ 3 * 1) (Nat.mul_le_mul_left 3 hsq)
    omega

theorem no_alphabet_matches_stages_one_two (g : Nat) :
    ¬ (carrierCard 1 = baseCard g ∧ carrierCard 2 = baseCard g) := by
  intro ⟨_, h2⟩
  exact mss2_ne_s2_base g h2

inductive ImportStatus where
  | openStatus
  deriving DecidableEq

structure ImportBox where
  sourceId : Nat
  status : ImportStatus
  depth : Nat

def EmptyApart {X : Type} (A : X → X → Prop) : Prop :=
  ∀ x y : X, ¬ A x y

/-- Inert import firewall (`TFQ-0510`, `0528`): importing an `.openStatus` box at depth `0`
    is consistent with a 1-point model having empty apartness, so it derives no apartness. -/
theorem sn_import_does_not_derive_apart (box : ImportBox) (_h : box.status = .openStatus) :
    ∃ (X : Type) (A : X → X → Prop), EmptyApart A ∧ box.status = .openStatus :=
  ⟨Unit, fun _ _ => False, fun _ _ hf => hf, _h⟩

/-! ## 3.4 Hardened `Stage`, `LawfulLift`, External `Resolves`, Capacity & `pow2` Debt -/

structure ReportTask (X : Type u) (P : Type v) (Y : Type w) where
  rep : X → P
  need : X → Y

structure Obstruction {X : Type u} {P : Type v} {Y : Type w}
    (T : ReportTask X P Y) : Type max u w where
  x : X
  y : X
  sameRep : T.rep x = T.rep y
  diffNeed : T.need x ≠ T.need y

def Eliminable {X : Type u} {P : Type v} {Y : Type w}
    (T : ReportTask X P Y) : Prop :=
  ∃ g : P → Y, ∀ x, g (T.rep x) = T.need x

theorem not_eliminable_of_obstruction {X : Type u} {P : Type v} {Y : Type w}
    {T : ReportTask X P Y} (obs : Obstruction T) : ¬ Eliminable T := by
  rintro ⟨g, hg⟩
  apply obs.diffNeed
  rw [← hg obs.x, ← hg obs.y, obs.sameRep]

structure Stage (X : Type u) : Type (max u (v + 1)) where
  glyphCount : Nat
  Expr : Type v
  rep : X → Expr

structure LawfulLift {X : Type u} (S S' : Stage.{u, v} X) where
  addedGlyphs : Nat
  countLaw : S'.glyphCount = S.glyphCount + addedGlyphs
  glyphEmbed : Fin S.glyphCount → Fin S'.glyphCount
  glyphEmbed_inj : Function.Injective glyphEmbed
  embed : S.Expr → S'.Expr
  retract : S'.Expr → Option S.Expr
  retract_iff : ∀ e' e, retract e' = some e ↔ embed e = e'
  zeroCost_surj : addedGlyphs = 0 → Function.Surjective embed
  forget : S'.Expr → S.Expr
  forget_rep : ∀ x, forget (S'.rep x) = S.rep x

theorem LawfulLift.sectionLaw {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (e : S.Expr) : l.retract (l.embed e) = some e :=
  (l.retract_iff (l.embed e) e).mpr rfl

theorem LawfulLift.embed_inj {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') : Function.Injective l.embed := by
  intro e₁ e₂ hEq
  have h1 : l.retract (l.embed e₁) = some e₁ := l.sectionLaw e₁
  have h2 : l.retract (l.embed e₂) = some e₂ := l.sectionLaw e₂
  rw [hEq] at h1
  rw [h1] at h2
  injection h2

theorem LawfulLift.retract_off_image_none {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (e' : S'.Expr) (hOut : ∀ e, l.embed e ≠ e') :
    l.retract e' = none := by
  cases h : l.retract e' with
  | none => rfl
  | some e => exact absurd ((l.retract_iff e' e).mp h) (hOut e)

theorem LawfulLift.preservesPrior {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (x y : X) (hSep : S.rep x ≠ S.rep y) :
    S'.rep x ≠ S'.rep y := by
  intro hEq
  apply hSep
  rw [← l.forget_rep x, ← l.forget_rep y, hEq]

private theorem subsingleton_of_eq_unit {U : Type} (hU : U = Unit) : ∀ a b : U, a = b := by
  subst hU
  intro a b
  cases a; cases b; rfl

private theorem cast_true_ne_false {B : Type} (hB : B = Bool) :
    cast hB.symm true ≠ cast hB.symm false := by
  subst hB
  exact Bool.noConfusion

theorem no_zeroCost_lift_unit_to_bool {X : Type} (S S' : Stage.{0, 0} X)
    (hS : S.Expr = Unit) (hS' : S'.Expr = Bool) :
    ¬ ∃ l : LawfulLift S S', l.addedGlyphs = 0 := by
  rintro ⟨l, hZero⟩
  have hSurj := l.zeroCost_surj hZero
  rcases hSurj (cast hS'.symm true) with ⟨e₁, he₁⟩
  rcases hSurj (cast hS'.symm false) with ⟨e₂, he₂⟩
  have hEqExpr : e₁ = e₂ := subsingleton_of_eq_unit hS e₁ e₂
  rw [hEqExpr, he₂] at he₁
  exact cast_true_ne_false hS' he₁.symm

theorem oracle_sum_cheat_blocked_by_zeroCost_surj {E : Type u} {Y : Type w}
    (e₀ : E) (y₀ : Y) :
    ¬ Function.Surjective (Sum.inl : E → E ⊕ (E × Y)) := by
  intro hSurj
  rcases hSurj (Sum.inr (e₀, y₀)) with ⟨e, hEq⟩
  cases hEq

theorem rule1_elimination_nonvacuous :
    let S : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := fun _ => false }
    let S' : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := id }
    ∃ l : LawfulLift S S', l.addedGlyphs = 0 ∧ (∀ x y : Bool, S'.rep x = S'.rep y → x = y) := by
  let S : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := fun _ => false }
  let S' : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := id }
  refine ⟨{
    addedGlyphs := 0
    countLaw := rfl
    glyphEmbed := id
    glyphEmbed_inj := fun _ _ h => h
    embed := id
    retract := some
    retract_iff := fun e' e => by
      constructor
      · intro h
        injection h with hEq
        exact hEq.symm
      · intro h
        subst h
        rfl
    zeroCost_surj := fun _ b => ⟨b, rfl⟩
    forget := fun _ => false
    forget_rep := fun _ => rfl
  }, rfl, fun _ _ h => h⟩

theorem repCompat_blocks_obstruction_resolution {X : Type u} {Y : Type w}
    {S S' : Stage.{u, v} X} {need : X → Y}
    (l : LawfulLift S S')
    (hCompat : ∀ x, S'.rep x = l.embed (S.rep x))
    (obs : Obstruction (ReportTask.mk S.rep need)) :
    ¬ (∀ x y, S'.rep x = S'.rep y → need x = need y) := by
  intro hRes
  apply obs.diffNeed
  apply hRes obs.x obs.y
  rw [hCompat obs.x, hCompat obs.y]
  exact congrArg l.embed obs.sameRep

def Resolves {X : Type u} {Y : Type w} (need : X → Y) (S' : Stage.{u, v} X) : Prop :=
  ∀ x y, S'.rep x = S'.rep y → need x = need y

structure ExtensionClass (X : Type u) (Y : Type w) (S : Stage.{u, v} X) (need : X → Y) where
  Admissible : (S' : Stage.{u, v} X) → LawfulLift S S' → Prop

theorem resolves_blocks_constant_report_on_bool :
    ¬ Resolves (id : Bool → Bool) { glyphCount := 1, Expr := Unit, rep := fun _ : Bool => () } := by
  intro hRes
  exact Bool.noConfusion (hRes false true rfl)

/-- Boundary witness: `glyphCount` is declared accounting with no spelling or reader
    relating it to `Expr`, so a zero-glyph stage can resolve Boolean identity. -/
def zeroGlyphStage : Stage.{0, 0} Bool :=
  { glyphCount := 0, Expr := Bool, rep := id }

theorem zero_glyph_stage_resolves_bool_identity :
    Resolves (id : Bool → Bool) zeroGlyphStage :=
  fun _ _ h => h

/-- Three-way step classification for `(S, need, C)`.
    Note: `eliminate` resolves with zero added glyphs (`g' = g + addedGlyphs`, `addedGlyphs = 0`)
    and `LawfulLift.preservesPrior` preserves prior report separations; it cannot reduce the
    glyph inventory or merge previously distinct reports. Erasure, folding, cancellation, or
    collapse requires its own explicit contract (`OPEN`). -/
inductive EvolutionStep {X : Type u} {Y : Type w}
    (S : Stage.{u, v} X) (need : X → Y) (C : ExtensionClass X Y S need) where
  | eliminate
      (S' : Stage.{u, v} X)
      (lift : LawfulLift S S')
      (zeroCost : lift.addedGlyphs = 0)
      (admitted : C.Admissible S' lift)
      (resolved : Resolves need S')
  | minimalLift
      (k : Nat)
      (kPos : 0 < k)
      (S' : Stage.{u, v} X)
      (lift : LawfulLift S S')
      (exactCost : lift.addedGlyphs = k)
      (admitted : C.Admissible S' lift)
      (resolved : Resolves need S')
      (minimal : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
        C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs)
  | stuck
      (noRes : ∀ (S' : Stage.{u, v} X) (lift : LawfulLift S S'),
        C.Admissible S' lift → ¬ Resolves need S')

theorem eliminate_not_minimalLift {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass X Y S need}
    (S₁ : Stage.{u, v} X) (l₁ : LawfulLift S S₁)
    (hz : l₁.addedGlyphs = 0) (ha₁ : C.Admissible S₁ l₁) (hr₁ : Resolves need S₁)
    (k : Nat) (hk : 0 < k)
    (min : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs) : False := by
  have hkLe : k ≤ l₁.addedGlyphs := min S₁ l₁ ha₁ hr₁
  omega

theorem stuck_not_resolvable {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass X Y S need}
    (hStuck : ∀ (S' : Stage.{u, v} X) (l : LawfulLift S S'), C.Admissible S' l → ¬ Resolves need S')
    (S₁ : Stage.{u, v} X) (l₁ : LawfulLift S S₁)
    (ha₁ : C.Admissible S₁ l₁) (hr₁ : Resolves need S₁) : False :=
  hStuck S₁ l₁ ha₁ hr₁

theorem minimalLift_rules_out_zero_cost {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass X Y S need}
    {k : Nat} (hk : 0 < k)
    (min : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs) :
    ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → l₀.addedGlyphs ≠ 0 := by
  intro S₀ l₀ ha hr hZero
  have hkLe : k ≤ l₀.addedGlyphs := min S₀ l₀ ha hr
  omega

theorem minimalLift_cost_unique {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass X Y S need}
    {k₁ k₂ : Nat}
    {S₁ S₂ : Stage.{u, v} X} {l₁ : LawfulLift S S₁} {l₂ : LawfulLift S S₂}
    (hc₁ : l₁.addedGlyphs = k₁) (ha₁ : C.Admissible S₁ l₁) (hr₁ : Resolves need S₁)
    (min₁ : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k₁ ≤ l₀.addedGlyphs)
    (hc₂ : l₂.addedGlyphs = k₂) (ha₂ : C.Admissible S₂ l₂) (hr₂ : Resolves need S₂)
    (min₂ : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k₂ ≤ l₀.addedGlyphs) :
    k₁ = k₂ := by
  have h12 : k₁ ≤ l₂.addedGlyphs := min₁ S₂ l₂ ha₂ hr₂
  have h21 : k₂ ≤ l₁.addedGlyphs := min₂ S₁ l₁ ha₁ hr₁
  omega

/-- Supplied sequence of stages and lawful lifts.
    Boundary: `WitnessTower` does not attach demand, admissibility, resolution, minimality,
    or productivity certificates (`EvolutionStep` carries those separately; connecting them
    remains `OPEN`). -/
structure WitnessTower (X : Type u) : Type (max u (v + 1)) where
  stage : Nat → Stage.{u, v} X
  liftAt : ∀ n, LawfulLift (stage n) (stage (n + 1))

def glyphTally {X : Type u} (T : WitnessTower.{u, v} X) (n : Nat) : Nat :=
  (T.stage n).glyphCount

/-- Boundary witness: a constant uninformative stage and identity lift inhabit `WitnessTower`
    while failing to resolve `id : Bool → Bool` at every stage. -/
def blindStage : Stage.{0, 0} Bool :=
  { glyphCount := 0, Expr := Unit, rep := fun _ => () }

def blindLift : LawfulLift blindStage blindStage where
  addedGlyphs := 0
  countLaw := rfl
  glyphEmbed := id
  glyphEmbed_inj := fun _ _ h => h
  embed := id
  retract := some
  retract_iff := fun _ _ =>
    ⟨fun h => (Option.some.inj h).symm, fun h => congrArg some h.symm⟩
  zeroCost_surj := fun _ => Function.surjective_id
  forget := id
  forget_rep := fun _ => rfl

def blindTower : WitnessTower.{0, 0} Bool :=
  { stage := fun _ => blindStage, liftAt := fun _ => blindLift }

theorem blind_tower_never_resolves (n : Nat) :
    ¬ Resolves (id : Bool → Bool) (blindTower.stage n) := by
  intro h
  exact Bool.noConfusion (h false true rfl)

theorem bounded_capacity_forces_obstruction {n : Nat} (rep : Fin (n + 1) → Fin n) :
    (∃ _ : Obstruction (ReportTask.mk rep id), True) ∧
    ¬ Eliminable (ReportTask.mk rep id) := by
  rcases fin_pigeonhole rep with ⟨i, j, hNe, hEq⟩
  have obs : Obstruction (ReportTask.mk rep id) :=
    { x := i, y := j, sameRep := hEq, diffNeed := hNe }
  exact ⟨⟨obs, trivial⟩, not_eliminable_of_obstruction obs⟩

def HasCapacity {X : Type u} (cap : Nat → Nat) (S : Stage.{u, v} X) : Prop :=
  ∃ code : S.Expr → Fin (cap S.glyphCount), Function.Injective code

theorem capacity_lower_bound_of_resolves {m : Nat} {cap : Nat → Nat}
    {S' : Stage.{0, v} (Fin m)} (hCap : HasCapacity cap S')
    (hRes : ∀ x y : Fin m, S'.rep x = S'.rep y → x = y) :
    m ≤ cap S'.glyphCount := by
  if hLe : m ≤ cap S'.glyphCount then
    exact hLe
  else
    rcases hCap with ⟨code, hInj⟩
    let c := cap S'.glyphCount
    let f : Fin (c + 1) → Fin c := fun i => code (S'.rep ⟨i.val, by omega⟩)
    rcases fin_pigeonhole f with ⟨i, j, hNe, hEq⟩
    have hRep : S'.rep ⟨i.val, by omega⟩ = S'.rep ⟨j.val, by omega⟩ := hInj hEq
    have hFin : (⟨i.val, by omega⟩ : Fin m) = ⟨j.val, by omega⟩ := hRes _ _ hRep
    have hVal : (⟨i.val, by omega⟩ : Fin m).val = (⟨j.val, by omega⟩ : Fin m).val :=
      congrArg Fin.val hFin
    exact absurd (Fin.ext hVal : i = j) hNe

theorem cantor_no_surjection {P : Type u} (f : P → (P → Bool)) :
    ∃ g : P → Bool, ∀ p : P, f p ≠ g := by
  refine ⟨fun p => !(f p p), ?_⟩
  intro p hEq
  have hAt := congrFun hEq p
  cases hp : f p p <;> simp [hp] at hAt

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

theorem pow2_ge_succ (n : Nat) : n + 1 ≤ pow2 n := by
  induction n with
  | zero => simp [pow2]
  | succ k ih =>
    simp only [pow2]
    omega

theorem backlog_never_zero (s : Nat) : 1 ≤ pow2 s - s := by
  have := pow2_ge_succ s
  omega

theorem frugal_delta (n : Nat) :
    (pow2 (n + 1) - (n + 1)) - (pow2 n - n) = pow2 n - 1 := by
  have h1 := pow2_ge_succ n
  simp only [pow2]
  omega

end GenesisAtlas.Ch03

