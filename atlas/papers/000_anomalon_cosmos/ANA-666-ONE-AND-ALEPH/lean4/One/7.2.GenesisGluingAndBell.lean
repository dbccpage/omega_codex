import Init
import One.«7.0.GenesisGroundAndFibers»

namespace Aleph.Models.Genesis

namespace Ch05
/-!
# Chapter 5 — Finite Obstruction Calculus, Multi-Observer Gluing & Cyclic Monodromy

Core Lean 4 (`Init` only, zero `sorry`, zero custom `axiom` declarations,
zero `Classical.choice`) recomposition of:
1. Local pairwise edge validity vs. global 3-cycle coloring failure and partial
   translation coherence (`PartialTranslation`, `Coherent`, `PartialMatching`);
2. Linear-code fiber shrinkage (`evenParity`), path cochain determination, and
   sender-view conflict chromaticity (`K = 2` needing `3` tags);
3. Multi-observer family adequacy (`JointAdequate` while each observer is locally
   obstructed) and cyclic `+1 mod 3` monodromy collapsing inhabited carriers;
4. Constructive common carrier quotient (`faithful_iff_noDrift`), cover-refinement
   invariance (`cover_refinement_preserves_drift`), flat positive control, and discrete
   `H¹(C₃; ℤ/2)` and `ℤ` coboundary exactness vs. triangle obstruction `(2, 2, 2)`.
-/


/-! ## 5.1 Local Edge Validity, Partial Translations & Mutual Coherence -/

def localEdgeValid (c₁ c₂ : Bool) : Prop := c₁ ≠ c₂

theorem triangle_local_edges_valid_but_no_global_2coloring :
    localEdgeValid false true ∧
    ¬ ∃ col : Fin 3 → Bool,
      localEdgeValid (col 0) (col 1) ∧
      localEdgeValid (col 1) (col 2) ∧
      localEdgeValid (col 2) (col 0) := by
  refine ⟨Bool.noConfusion, ?_⟩
  rintro ⟨col, h01, h12, h20⟩
  cases hc0 : col 0 <;> cases hc1 : col 1 <;> cases hc2 : col 2 <;> simp_all [localEdgeValid]

structure PartialTranslation (P₁ : Type u) (P₂ : Type v) where
  r12 : P₁ → Option P₂
  r21 : P₂ → Option P₁

def Coherent {P₁ : Type u} {P₂ : Type v} (t : PartialTranslation P₁ P₂) : Prop :=
  ∀ p q, t.r12 p = some q ↔ t.r21 q = some p

theorem coherent_r12_inj {P₁ : Type u} {P₂ : Type v} {t : PartialTranslation P₁ P₂}
    (hc : Coherent t) {p₁ p₂ : P₁} {q : P₂}
    (h1 : t.r12 p₁ = some q) (h2 : t.r12 p₂ = some q) : p₁ = p₂ := by
  have hb1 : t.r21 q = some p₁ := (hc p₁ q).mp h1
  have hb2 : t.r21 q = some p₂ := (hc p₂ q).mp h2
  rw [hb1] at hb2
  injection hb2

theorem coherent_r21_inj {P₁ : Type u} {P₂ : Type v} {t : PartialTranslation P₁ P₂}
    (hc : Coherent t) {q₁ q₂ : P₂} {p : P₁}
    (h1 : t.r21 q₁ = some p) (h2 : t.r21 q₂ = some p) : q₁ = q₂ := by
  have hf1 : t.r12 p = some q₁ := (hc p q₁).mpr h1
  have hf2 : t.r12 p = some q₂ := (hc p q₂).mpr h2
  rw [hf1] at hf2
  injection hf2

theorem one_way_round_trip_not_coherent :
    let t : PartialTranslation Bool Unit :=
      { r12 := fun _ => some (), r21 := fun _ => some false }
    (t.r12 false = some () ∧ t.r21 () = some false) ∧ ¬ Coherent t := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro hc
  have hFalse : (false : Bool) = true := coherent_r12_inj hc rfl rfl
  exact Bool.noConfusion hFalse

def SharedCore {P₁ : Type u} {P₂ : Type v} (t : PartialTranslation P₁ P₂) : Type (max u v) :=
  { pq : P₁ × P₂ // t.r12 pq.1 = some pq.2 }

theorem sharedCore_fst_inj {P₁ : Type u} {P₂ : Type v} (t : PartialTranslation P₁ P₂) :
    Function.Injective (fun c : SharedCore t => c.val.1) := by
  rintro ⟨⟨p₁, q₁⟩, h1⟩ ⟨⟨p₂, q₂⟩, h2⟩ hEq
  dsimp at hEq
  subst hEq
  rw [h1] at h2
  injection h2 with hq
  subst hq
  rfl

theorem sharedCore_snd_inj {P₁ : Type u} {P₂ : Type v} (t : PartialTranslation P₁ P₂)
    (hc : Coherent t) :
    Function.Injective (fun c : SharedCore t => c.val.2) := by
  rintro ⟨⟨p₁, q₁⟩, h1⟩ ⟨⟨p₂, q₂⟩, h2⟩ hEq
  dsimp at hEq
  subst hEq
  have hp : p₁ = p₂ := coherent_r12_inj hc h1 h2
  subst hp
  rfl

theorem partial_coherent_non_total_example :
    let t : PartialTranslation Unit Bool :=
      { r12 := fun _ => some false
        r21 := fun b => if b then none else some () }
    Coherent t ∧ t.r21 true = none := by
  refine ⟨?_, rfl⟩
  intro p q
  cases p
  cases q <;> simp

theorem r12_inj_with_r21_collapse_not_coherent :
    let t : PartialTranslation Bool Bool :=
      { r12 := some, r21 := fun _ => some false }
    Function.Injective t.r12 ∧
    (t.r12 false = some false ∧ t.r21 false = some false) ∧
    ¬ Coherent t := by
  refine ⟨?_, ⟨rfl, rfl⟩, ?_⟩
  · intro _ _ hEq
    injection hEq
  · intro hc
    have hEq : (false : Bool) = true :=
      coherent_r21_inj (q₁ := false) (q₂ := true) (p := false) hc rfl rfl
    exact Bool.noConfusion hEq

def TransIdent {P₁ : Type u} {P₂ : Type v} (t : PartialTranslation P₁ P₂)
    (p : P₁) (q : P₂) : Prop :=
  t.r12 p = some q ∨ t.r21 q = some p

def PartialMatching {P₁ : Type u} {P₂ : Type v} (J : P₁ → P₂ → Prop) : Prop :=
  (∀ p q q', J p q → J p q' → q = q') ∧
  (∀ p p' q, J p q → J p' q → p = p')

theorem common_carrier_requires_partial_matching
    {P₁ : Type u} {P₂ : Type v} {C : Type w}
    (t : PartialTranslation P₁ P₂)
    (i₁ : P₁ → C) (i₂ : P₂ → C)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    (hCompat : ∀ p q, TransIdent t p q → i₁ p = i₂ q) :
    PartialMatching (TransIdent t) := by
  refine ⟨?_, ?_⟩
  · intro p q q' hq hq'
    apply hi₂
    rw [← hCompat p q hq, ← hCompat p q' hq']
  · intro p p' q hp hp'
    apply hi₁
    rw [hCompat p q hp, hCompat p' q hp']

theorem coherent_implies_partial_matching {P₁ : Type u} {P₂ : Type v}
    {t : PartialTranslation P₁ P₂} (hc : Coherent t) :
    PartialMatching (TransIdent t) := by
  refine ⟨?_, ?_⟩
  · intro p q q' hq hq'
    have hr1 : t.r21 q = some p := by
      rcases hq with h12 | h21
      · exact (hc p q).mp h12
      · exact h21
    have hr2 : t.r21 q' = some p := by
      rcases hq' with h12 | h21
      · exact (hc p q').mp h12
      · exact h21
    exact coherent_r21_inj hc hr1 hr2
  · intro p p' q hp hp'
    have hf1 : t.r12 p = some q := by
      rcases hp with h12 | h21
      · exact h12
      · exact (hc p q).mpr h21
    have hf2 : t.r12 p' = some q := by
      rcases hp' with h12 | h21
      · exact h12
      · exact (hc p' q).mpr h21
    exact coherent_r12_inj hc hf1 hf2

theorem asymmetric_collapse_fails_partial_matching :
    let t : PartialTranslation Unit Bool :=
      { r12 := fun _ => some false, r21 := fun _ => some () }
    (t.r12 () = some false ∧ t.r21 false = some ()) ∧
    ¬ PartialMatching (TransIdent t) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro hMatch
  have hEq : (false : Bool) = true :=
    hMatch.1 () false true (Or.inl rfl) (Or.inr rfl)
  exact Bool.noConfusion hEq

/-! ## 5.2 Linear-Code Fiber Shrinkage & Sender-View Chromaticity (`K = 2` vs. `3` Tags) -/

def evenParity (x : Bool × Bool × Bool) : Bool :=
  Bool.xor (Bool.xor x.1 x.2.1) x.2.2

theorem even_parity_code_injective_on_first_two
    {x y : Bool × Bool × Bool}
    (hx : evenParity x = false) (hy : evenParity y = false)
    (h12 : (x.1, x.2.1) = (y.1, y.2.1)) : x = y := by
  rcases x with ⟨a₁, b₁, c₁⟩
  rcases y with ⟨a₂, b₂, c₂⟩
  cases a₁ <;> cases b₁ <;> cases c₁ <;>
  cases a₂ <;> cases b₂ <;> cases c₂ <;>
  simp [evenParity] at hx hy h12 ⊢

def pathDiff (f : Fin 3 → Bool) : Bool × Bool :=
  (Bool.xor (f 0) (f 1), Bool.xor (f 1) (f 2))

theorem path_cochain_determined_by_diff_and_offset {f g : Fin 3 → Bool}
    (hDiff : pathDiff f = pathDiff g)
    (hOff : f 0 = g 0) :
    ∀ i : Fin 3, f i = g i := by
  have h1 : f 1 = g 1 := by
    have hf01 : Bool.xor (f 0) (f 1) = Bool.xor (g 0) (g 1) := congrArg Prod.fst hDiff
    cases hf0 : f 0 <;> cases hg0 : g 0 <;>
    cases hf1 : f 1 <;> cases hg1 : g 1 <;>
    simp_all
  have h2 : f 2 = g 2 := by
    have hf12 : Bool.xor (f 1) (f 2) = Bool.xor (g 1) (g 2) := congrArg Prod.snd hDiff
    cases hf1 : f 1 <;> cases hg1 : g 1 <;>
    cases hf2 : f 2 <;> cases hg2 : g 2 <;>
    simp_all
  intro i
  rcases i with ⟨k, hk⟩
  match k with
  | 0 => exact hOff
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => omega

def ViewConflict {X : Type u} {P : Type v} {H : Type w} {Y : Type r}
    (q : X → P) (h : X → H) (f : X → Y) (u v : H) : Prop :=
  ∃ x y : X, h x = u ∧ h y = v ∧ q x = q y ∧ f x ≠ f y

def ValidViewTag {X : Type u} {P : Type v} {H : Type w} {Y : Type r} {T : Type s}
    (q : X → P) (h : X → H) (f : X → Y) (c : H → T) : Prop :=
  ∀ x y : X, q x = q y → c (h x) = c (h y) → f x = f y

theorem validViewTag_iff_proper_coloring {X : Type u} {P : Type v} {H : Type w}
    {Y : Type r} {T : Type s} [DecidableEq Y]
    (q : X → P) (h : X → H) (f : X → Y) (c : H → T) :
    ValidViewTag q h f c ↔ ∀ u v : H, ViewConflict q h f u v → c u ≠ c v := by
  constructor
  · intro hValid u v ⟨x, y, hx, hy, hq, hf⟩ hcu
    apply hf
    apply hValid x y hq
    rw [hx, hy, hcu]
  · intro hCol x y hq hch
    if hf : f x = f y then
      exact hf
    else
      exact False.elim (hCol (h x) (h y) ⟨x, y, rfl, rfl, hq, hf⟩ hch)

theorem view_conflict_self_loop_blocks_all_tags {X : Type u} {P : Type v} {H : Type w}
    {Y : Type r} (q : X → P) (h : X → H) (f : X → Y) {u : H}
    (hLoop : ViewConflict q h f u u) :
    ¬ ∃ (T : Type s) (c : H → T), ValidViewTag q h f c := by
  rintro ⟨_, c, hValid⟩
  rcases hLoop with ⟨x, y, hx, hy, hq, hf⟩
  apply hf
  apply hValid x y hq
  rw [hx, hy]

inductive SenderState where
  | s0 | s1 | s2 | s3 | s4
  deriving DecidableEq

inductive SenderView where
  | u | v | w
  deriving DecidableEq

def senderQ : SenderState → Bool
  | .s0 | .s1 | .s2 => false
  | .s3 | .s4 => true

def senderH : SenderState → SenderView
  | .s0 => .u
  | .s1 => .v
  | .s2 => .w
  | .s3 => .v
  | .s4 => .w

def senderF : SenderState → Bool
  | .s0 => false
  | .s1 => true
  | .s2 => true
  | .s3 => false
  | .s4 => true

theorem sender_view_k2_needs_three_tags :
    (¬ ∃ c : SenderView → Bool, ValidViewTag senderQ senderH senderF c) ∧
    ValidViewTag senderQ senderH senderF id := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have huv : c .u ≠ c .v := fun hEq => Bool.noConfusion (hc .s0 .s1 rfl hEq)
    have huw : c .u ≠ c .w := fun hEq => Bool.noConfusion (hc .s0 .s2 rfl hEq)
    have hvw : c .v ≠ c .w := fun hEq => Bool.noConfusion (hc .s3 .s4 rfl hEq)
    cases hcu : c .u <;> cases hcv : c .v <;> cases hcw : c .w <;> simp_all
  · intro x y hq hch
    cases x <;> cases y <;> simp [senderQ, senderH, senderF] at hq hch ⊢

/-! ## 5.3 Multi-Observer Families & Cyclic `+1 mod 3` Monodromy -/

structure StaticObs {X : Type u} {P : Type v} {Y : Type w}
    (rep : X → P) (need : X → Y) : Type (max u w) where
  x : X
  y : X
  sameRep : rep x = rep y
  diffNeed : need x ≠ need y

structure ObserverFamily (X : Type u) (n : Nat) (P : Fin n → Type v) where
  rep : (i : Fin n) → X → P i

def JointRep {X : Type u} {n : Nat} {P : Fin n → Type v}
    (F : ObserverFamily X n P) (x : X) : (i : Fin n) → P i :=
  fun i => F.rep i x

def JointAdequate {X : Type u} {n : Nat} {P : Fin n → Type v} {Y : Type w}
    (F : ObserverFamily X n P) (need : X → Y) : Prop :=
  ∀ x y, JointRep F x = JointRep F y → need x = need y

private def obsRep (i : Fin 2) (x : Fin 3) : Bool :=
  match i.val, x.val with
  | 0, 2 => true
  | 0, _ => false
  | _, 0 => false
  | _, _ => true

private def obsNeed (x : Fin 3) : Bool :=
  match x.val with
  | 1 => true
  | _ => false

private def jointFam : ObserverFamily (Fin 3) 2 (fun _ => Bool) :=
  { rep := obsRep }

theorem joint_adequate_while_each_observer_obstructed :
    (∀ i : Fin 2, ∃ _ : StaticObs (jointFam.rep i) obsNeed, True) ∧
    JointAdequate jointFam obsNeed := by
  refine ⟨?_, ?_⟩
  · intro i
    have h01 : i = 0 ∨ i = 1 := by
      rcases i with ⟨k, hk⟩
      match k with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
      | _ + 2 => omega
    rcases h01 with rfl | rfl
    · exact ⟨{ x := 0, y := 1, sameRep := rfl, diffNeed := Bool.noConfusion }, trivial⟩
    · exact ⟨{ x := 1, y := 2, sameRep := rfl, diffNeed := Bool.noConfusion }, trivial⟩
  · intro x y hEq
    have h0 := congrFun hEq 0
    have h1 := congrFun hEq 1
    rcases x with ⟨kx, hkx⟩
    rcases y with ⟨ky, hky⟩
    match kx, ky with
    | 0, 0 | 1, 1 | 2, 2 => rfl
    | 0, 1 | 1, 0 => exact absurd h1 Bool.noConfusion
    | 0, 2 | 2, 0 | 1, 2 | 2, 1 => exact absurd h0 Bool.noConfusion
    | _ + 3, _ | _, _ + 3 => omega

def TripleCoherent {P₁ : Type u} {P₂ : Type v} {P₃ : Type w}
    (t12 : PartialTranslation P₁ P₂)
    (t23 : PartialTranslation P₂ P₃)
    (t31 : PartialTranslation P₃ P₁) : Prop :=
  ∀ p : P₁, Option.bind (Option.bind (t12.r12 p) t23.r12) t31.r12 = some p

theorem pairwise_coherent_triple_monodromy_fails :
    let t12 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
    let t23 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
    let t31 : PartialTranslation (Fin 3) (Fin 3) :=
      { r12 := fun i => some ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
        r21 := fun j => some ⟨(j.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ }
    Coherent t12 ∧ Coherent t23 ∧ Coherent t31 ∧ ¬ TripleCoherent t12 t23 t31 := by
  let t12 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
  let t23 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
  let t31 : PartialTranslation (Fin 3) (Fin 3) :=
    { r12 := fun i => some ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      r21 := fun j => some ⟨(j.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ }
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _; constructor <;> intro h <;> injection h with hEq <;> rw [hEq]
  · intro _ _; constructor <;> intro h <;> injection h with hEq <;> rw [hEq]
  · intro p q
    rcases p with ⟨kp, hkp⟩
    rcases q with ⟨kq, hkq⟩
    match kp, kq with
    | 0, 0 | 0, 1 | 0, 2
    | 1, 0 | 1, 1 | 1, 2
    | 2, 0 | 2, 1 | 2, 2 => simp
    | _ + 3, _ | _, _ + 3 => omega
  · intro hTrip
    have h0 := hTrip 0
    simp [Option.bind] at h0

theorem triple_monodromy_forces_collapse {C : Type u} (q : Fin 3 → C)
    (hStep : ∀ i : Fin 3, q ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ = q i) :
    q 0 = q 1 ∧ q 1 = q 2 := by
  have h01 : q 1 = q 0 := hStep 0
  have h12 : q 2 = q 1 := hStep 1
  exact ⟨h01.symm, h12.symm⟩

theorem triple_monodromy_no_inhabited_carrier {C : Type u} (c : C) (e₁ e₂ e₃ : C → Fin 3)
    (h12 : ∀ x, (some (e₁ x) : Option (Fin 3)) = some (e₂ x))
    (h23 : ∀ x, (some (e₂ x) : Option (Fin 3)) = some (e₃ x))
    (h31 : ∀ x, (some ⟨((e₃ x).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Option (Fin 3)) =
      some (e₁ x)) : False := by
  have he12 : e₁ c = e₂ c := by injection h12 c
  have he23 : e₂ c = e₃ c := by injection h23 c
  have he31 : (⟨((e₃ c).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = e₁ c := by
    injection h31 c
  have hVal := congrArg Fin.val he31
  rw [← he23, ← he12] at hVal
  rcases hEc : e₁ c with ⟨k, hk⟩
  rw [hEc] at hVal
  match k with
  | 0 | 1 | 2 => simp at hVal
  | _ + 3 => omega

theorem empty_carrier_vacuously_commutes :
    ∃ (e₁ e₂ e₃ : Empty → Fin 3),
      (∀ x, (some (e₁ x) : Option (Fin 3)) = some (e₂ x)) ∧
      (∀ x, (some (e₂ x) : Option (Fin 3)) = some (e₃ x)) ∧
      (∀ x, (some ⟨((e₃ x).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Option (Fin 3)) =
        some (e₁ x)) :=
  ⟨Empty.elim, Empty.elim, Empty.elim,
   fun x => Empty.elim x, fun x => Empty.elim x, fun x => Empty.elim x⟩

/-! ## 5.4 `BundleTerms` Faithful Quotients & Cover-Refinement Invariance -/

abbrev Arrow (P Q : Type) := P → Option Q

structure BundleTerms (X : Type) (n : Nat) where
  P : Fin n → Type
  R : Fin n → Type
  D : (i : Fin n) → P i → P i → R i
  Z : (i : Fin n) → R i → Prop
  rep : (i : Fin n) → X → P i
  trans : (i j : Fin n) → Arrow (P i) (P j)

def Same {X : Type} {n : Nat} (T : BundleTerms X n) (i : Fin n) (p q : T.P i) : Prop :=
  T.Z i (T.D i p q)

def BundleCoherent {X : Type} {n : Nat} (T : BundleTerms X n) (i j : Fin n) : Prop :=
  (∀ p q, T.trans i j p = some q ↔ T.trans j i q = some p) ∧
  (∀ p p' q q', T.trans i j p = some q → T.trans i j p' = some q' →
    (Same T i p p' ↔ Same T j q q'))

structure FaithfulCarrier {X : Type} {n : Nat} (T : BundleTerms X n) where
  Carrier : Type
  name : (i : Fin n) → T.P i → Carrier
  reflects : ∀ i p q, name i p = name i q ↔ Same T i p q
  respects : ∀ i j p q, T.trans i j p = some q → name i p = name j q

abbrev Token {X : Type} {n : Nat} (T : BundleTerms X n) := Sigma T.P

inductive TokenPath {X : Type} {n : Nat} (T : BundleTerms X n) :
    Token T → Token T → Prop where
  | id (p) : TokenPath T p p
  | within (i p q) : Same T i p q → TokenPath T ⟨i, p⟩ ⟨i, q⟩
  | across (i j p q) : T.trans i j p = some q → TokenPath T ⟨i, p⟩ ⟨j, q⟩
  | rev {a b} : TokenPath T a b → TokenPath T b a
  | join {a b c} : TokenPath T a b → TokenPath T b c → TokenPath T a c

def NoDrift {X : Type} {n : Nat} (T : BundleTerms X n) : Prop :=
  ∀ i p q, TokenPath T ⟨i, p⟩ ⟨i, q⟩ → Same T i p q

theorem tokenPath_names {X : Type} {n : Nat} {T : BundleTerms X n}
    (C : FaithfulCarrier T) {a b : Token T}
    (h : TokenPath T a b) : C.name a.1 a.2 = C.name b.1 b.2 := by
  induction h with
  | id => rfl
  | within i p q e => exact (C.reflects i p q).mpr e
  | across i j p q e => exact C.respects i j p q e
  | rev _ ih => exact ih.symm
  | join _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def pathSetoid {X : Type} {n : Nat} (T : BundleTerms X n) : Setoid (Token T) :=
  ⟨TokenPath T, ⟨TokenPath.id, TokenPath.rev, TokenPath.join⟩⟩

def gluedCarrier {X : Type} {n : Nat} (T : BundleTerms X n) (h : NoDrift T) :
    FaithfulCarrier T where
  Carrier := Quotient (pathSetoid T)
  name := fun i p => Quotient.mk _ ⟨i, p⟩
  reflects := fun i p q =>
    ⟨fun eq => h i p q (Quotient.exact eq), fun s => Quotient.sound (TokenPath.within i p q s)⟩
  respects := fun i j p q e => Quotient.sound (TokenPath.across i j p q e)

theorem faithful_iff_noDrift {X : Type} {n : Nat} (T : BundleTerms X n) :
    Nonempty (FaithfulCarrier T) ↔ NoDrift T :=
  ⟨fun ⟨C⟩ i p q e => (C.reflects i p q).mp (tokenPath_names C e),
   fun h => ⟨gluedCarrier T h⟩⟩

theorem tracking_closes {X : Type} (T : BundleTerms X 3) (x : X)
    (h12 : T.trans 0 1 (T.rep 0 x) = some (T.rep 1 x))
    (h23 : T.trans 1 2 (T.rep 1 x) = some (T.rep 2 x))
    (h31 : T.trans 2 0 (T.rep 2 x) = some (T.rep 0 x)) :
    Option.bind (Option.bind (T.trans 0 1 (T.rep 0 x)) (T.trans 1 2)) (T.trans 2 0) =
      some (T.rep 0 x) := by
  rw [h12]
  change Option.bind (T.trans 1 2 (T.rep 1 x)) (T.trans 2 0) = some (T.rep 0 x)
  rw [h23]
  exact h31

structure SubBundle {X : Type} {n m : Nat}
    (T : BundleTerms X n) (T' : BundleTerms X m) where
  idx : Fin n → Fin m
  mapP : (i : Fin n) → T.P i → T'.P (idx i)
  preservesTrans : ∀ i j p q, T.trans i j p = some q →
    T'.trans (idx i) (idx j) (mapP i p) = some (mapP j q)
  preservesSame : ∀ i p q, Same T i p q → Same T' (idx i) (mapP i p) (mapP i q)
  reflectsSame : ∀ i p q, Same T' (idx i) (mapP i p) (mapP i q) → Same T i p q

theorem subBundle_lifts_path {X : Type} {n m : Nat}
    {T : BundleTerms X n} {T' : BundleTerms X m} (E : SubBundle T T') :
    ∀ {a b : Token T}, TokenPath T a b →
      TokenPath T' ⟨E.idx a.1, E.mapP a.1 a.2⟩ ⟨E.idx b.1, E.mapP b.1 b.2⟩
  | _, _, .id _ => TokenPath.id _
  | _, _, .within i p q hS => TokenPath.within _ _ _ (E.preservesSame i p q hS)
  | _, _, .across i j p q hT => TokenPath.across _ _ _ _ (E.preservesTrans i j p q hT)
  | _, _, .rev h => TokenPath.rev (subBundle_lifts_path E h)
  | _, _, .join h₁ h₂ => TokenPath.join (subBundle_lifts_path E h₁) (subBundle_lifts_path E h₂)

theorem cover_refinement_preserves_drift {X : Type} {n m : Nat}
    {T : BundleTerms X n} {T' : BundleTerms X m} (E : SubBundle T T')
    (hDrift : ¬ NoDrift T) : ¬ Nonempty (FaithfulCarrier T') := by
  intro ⟨C'⟩
  apply hDrift
  intro i p q hPath
  have hPath' := subBundle_lifts_path E hPath
  have hSame' := ((faithful_iff_noDrift T').mp ⟨C'⟩) (E.idx i) (E.mapP i p) (E.mapP i q) hPath'
  exact E.reflectsSame i p q hSame'

def literalBundle {X : Type} (n : Nat) (V : Fin n → Type)
    (q : (i : Fin n) → X → V i) (r : (i j : Fin n) → Arrow (V i) (V j)) :
    BundleTerms X n where
  P := V
  R := fun i => V i × V i
  D := fun _ a b => (a, b)
  Z := fun _ p => p.1 = p.2
  rep := q
  trans := r

def twistTrans (_i _j : Fin 3) (b : Bool) : Option Bool :=
  match _i.val, _j.val with
  | 0, 1 => some b
  | 1, 0 => some b
  | 1, 2 => some b
  | 2, 1 => some b
  | 2, 0 => some (!b)
  | 0, 2 => some (!b)
  | _, _ => if _i = _j then some b else none

def twistedBundle : BundleTerms Bool 3 :=
  literalBundle 3 (fun _ => Bool) (fun _ b => b) twistTrans

theorem twisted_no_faithful_carrier : ¬ Nonempty (FaithfulCarrier twistedBundle) := by
  intro hNon
  have hNo := (faithful_iff_noDrift twistedBundle).mp hNon
  have h01 : TokenPath twistedBundle ⟨0, false⟩ ⟨1, false⟩ :=
    @TokenPath.across _ _ twistedBundle 0 1 false false rfl
  have h12 : TokenPath twistedBundle ⟨1, false⟩ ⟨2, false⟩ :=
    @TokenPath.across _ _ twistedBundle 1 2 false false rfl
  have h20 : TokenPath twistedBundle ⟨2, false⟩ ⟨0, true⟩ :=
    @TokenPath.across _ _ twistedBundle 2 0 false true rfl
  have hLoop : TokenPath twistedBundle ⟨0, false⟩ ⟨0, true⟩ :=
    TokenPath.join h01 (TokenPath.join h12 h20)
  have hSame := hNo 0 false true hLoop
  exact Bool.noConfusion hSame

theorem twisted_refinement_no_faithful_carrier {m : Nat}
    {T' : BundleTerms Bool m} (E : SubBundle twistedBundle T') :
    ¬ Nonempty (FaithfulCarrier T') :=
  cover_refinement_preserves_drift E (fun h =>
    twisted_no_faithful_carrier ((faithful_iff_noDrift twistedBundle).mpr h))

def flatBundle : BundleTerms Bool 3 :=
  literalBundle 3 (fun _ => Bool) (fun _ b => b) (fun _ _ b => some b)

theorem flatBundle_has_faithful_carrier : Nonempty (FaithfulCarrier flatBundle) :=
  ⟨{ Carrier := Bool
     name := fun _ b => b
     reflects := fun _ _ _ => Iff.rfl
     respects := fun _ _ _ _ h => Option.some.inj h }⟩

/-! ## 5.5 Discrete `H¹(C₃; ℤ/2)` & Integer Triangle Obstruction `(2, 2, 2)` -/

def cycle3Delta (f : Fin 3 → Bool) : Bool × Bool × Bool :=
  (Bool.xor (f 0) (f 1), Bool.xor (f 1) (f 2), Bool.xor (f 2) (f 0))

theorem cycle3_coboundary_even (f : Fin 3 → Bool) :
    let d := cycle3Delta f
    Bool.xor (Bool.xor d.1 d.2.1) d.2.2 = false := by
  cases hf0 : f 0 <;> cases hf1 : f 1 <;> cases hf2 : f 2 <;>
  simp [cycle3Delta, hf0, hf1, hf2]

theorem cycle3_all_true_not_coboundary :
    ¬ ∃ f : Fin 3 → Bool, cycle3Delta f = (true, true, true) := by
  rintro ⟨f, hf⟩
  have hEven := cycle3_coboundary_even f
  rw [hf] at hEven
  exact Bool.noConfusion hEven

theorem path_every_1cochain_is_coboundary (d : Bool × Bool) :
    ∃ f : Fin 3 → Bool, pathDiff f = d := by
  rcases d with ⟨d1, d2⟩
  refine ⟨fun i => match i.val with | 0 => false | 1 => d1 | _ => Bool.xor d1 d2, ?_⟩
  cases d1 <;> cases d2 <;> rfl

theorem cycle3_coboundary_iff_even (d : Bool × Bool × Bool) :
    (∃ f : Fin 3 → Bool, cycle3Delta f = d) ↔
      Bool.xor (Bool.xor d.1 d.2.1) d.2.2 = false := by
  constructor
  · rintro ⟨f, rfl⟩
    exact cycle3_coboundary_even f
  · rcases d with ⟨d0, d1, d2⟩
    intro hEven
    refine ⟨fun i => match i.val with | 0 => false | 1 => d0 | _ => Bool.xor d0 d1, ?_⟩
    cases d0 <;> cases d1 <;> cases d2 <;>
    first
    | rfl
    | (exfalso; exact Bool.noConfusion hEven)

theorem cycle3_single_defect_not_coboundary :
    ¬ ∃ f : Fin 3 → Bool, cycle3Delta f = (true, false, false) := by
  intro hEx
  have hFalse := (cycle3_coboundary_iff_even (true, false, false)).mp hEx
  exact Bool.noConfusion hFalse

theorem int_cycle3_coboundary_sum_zero (g : Fin 3 → Int) :
    (g 0 - g 1) + (g 1 - g 2) + (g 2 - g 0) = 0 := by
  omega

theorem int_cycle3_222_not_coboundary :
    ¬ ∃ g : Fin 3 → Int, g 0 - g 1 = 2 ∧ g 1 - g 2 = 2 ∧ g 2 - g 0 = 2 := by
  rintro ⟨g, h01, h12, h20⟩
  have hSum := int_cycle3_coboundary_sum_zero g
  omega
end Ch05

namespace Ch06
/-!
# Chapter 6 — Signed Bell Reconstructions, PR Negative Mass & Five `14/5` Objects

Core Lean 4 (`Init` only, zero `sorry`, zero custom `axiom` declarations,
zero `Classical.choice`) recomposition of:
1. Nonnegative global weight tables (`finite_chsh_bound`: `-2·W ≤ S ≤ +2·W`) and
   local PR-box realization vs. global non-existence (`pr_box_no_global_distribution`);
2. Tight signed negative-mass lower bound (`pr_box_signed_negative_mass_lower_bound`:
   `W ≤ 2·N`) and constructive tightness witness (`codexSignedPR`: `W = 16`, `N = 8`);
3. Strict five-way separation of distinct `14/5` CHSH objects (Q2 receipt tuple,
   isotropic tuple, §19.11 tuple, Wigner tuple, and cleared `decide` integer
   comparisons `14 > 2*5`, `14*14 < 8*25` without claiming Hilbert/Tsirelson attainment).
-/


/-! ## 6.1 Finite Integer CHSH Bound & Nonnegative Global Table Refusal -/

abbrev Assign := Bool × Bool × Bool × Bool

def bSign (b : Bool) : Int :=
  if b then 1 else -1

def allAssigns : List Assign :=
  (Bool.false :: Bool.true :: []).flatMap fun a0 =>
  (Bool.false :: Bool.true :: []).flatMap fun a1 =>
  (Bool.false :: Bool.true :: []).flatMap fun b0 =>
  (Bool.false :: Bool.true :: []).map fun b1 =>
    (a0, a1, b0, b1)

def corrE00 (σ : Assign) : Int := bSign σ.1 * bSign σ.2.2.1
def corrE01 (σ : Assign) : Int := bSign σ.1 * bSign σ.2.2.2
def corrE10 (σ : Assign) : Int := bSign σ.2.1 * bSign σ.2.2.1
def corrE11 (σ : Assign) : Int := bSign σ.2.1 * bSign σ.2.2.2

def chshTerm (σ : Assign) : Int :=
  corrE00 σ + corrE01 σ + corrE10 σ - corrE11 σ

theorem chshTerm_pm_two (σ : Assign) : chshTerm σ = 2 ∨ chshTerm σ = -2 := by
  rcases σ with ⟨a0, a1, b0, b1⟩
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

def sumWeights (w : Assign → Nat) : List Assign → Nat
  | [] => 0
  | σ :: l => w σ + sumWeights w l

def sumWeighted (w : Assign → Nat) (f : Assign → Int) : List Assign → Int
  | [] => 0
  | σ :: l => (w σ : Int) * f σ + sumWeighted w f l

private theorem neg_two_mul_nat_le_two_mul_nat :
    ∀ n : Nat, (-2 : Int) * (n : Int) ≤ 2 * (n : Int)
  | 0 => by decide
  | k + 1 => by
    have ih := neg_two_mul_nat_le_two_mul_nat k
    have hL : (-2 : Int) * ((k + 1 : Nat) : Int) = (-2 : Int) * (k : Int) + (-2) := by omega
    have hR : (2 : Int) * ((k + 1 : Nat) : Int) = (2 : Int) * (k : Int) + 2 := by omega
    rw [hL, hR]
    exact Int.add_le_add ih (by decide)

theorem finite_chsh_bound (w : Assign → Nat) :
    ∀ l : List Assign,
      -2 * (sumWeights w l : Int) ≤ sumWeighted w chshTerm l ∧
      sumWeighted w chshTerm l ≤ 2 * (sumWeights w l : Int)
  | [] => by simp [sumWeights, sumWeighted]
  | σ :: l => by
    have ih := finite_chsh_bound w l
    have hL : (-2 : Int) * (sumWeights w (σ :: l) : Int) =
        (-2 : Int) * (w σ : Int) + (-2 : Int) * (sumWeights w l : Int) := by
      simp only [sumWeights]
      omega
    have hR : (2 : Int) * (sumWeights w (σ :: l) : Int) =
        (2 : Int) * (w σ : Int) + (2 : Int) * (sumWeights w l : Int) := by
      simp only [sumWeights]
      omega
    have hBase := neg_two_mul_nat_le_two_mul_nat (w σ)
    rcases chshTerm_pm_two σ with hPos | hNeg
    · refine ⟨?_, ?_⟩
      · simp only [sumWeighted, hPos]
        rw [hL, Int.mul_comm (w σ : Int) 2]
        exact Int.add_le_add hBase ih.1
      · simp only [sumWeighted, hPos]
        rw [hR, Int.mul_comm (w σ : Int) 2]
        exact Int.add_le_add (Int.le_refl _) ih.2
    · refine ⟨?_, ?_⟩
      · simp only [sumWeighted, hNeg]
        rw [hL, Int.mul_comm (w σ : Int) (-2)]
        exact Int.add_le_add (Int.le_refl _) ih.1
      · simp only [sumWeighted, hNeg]
        rw [hR, Int.mul_comm (w σ : Int) (-2)]
        exact Int.add_le_add hBase ih.2

theorem sumWeighted_chshTerm_decomp (w : Assign → Nat) :
    ∀ l : List Assign,
      sumWeighted w chshTerm l =
        sumWeighted w corrE00 l + sumWeighted w corrE01 l +
        sumWeighted w corrE10 l - sumWeighted w corrE11 l
  | [] => by simp [sumWeighted]
  | σ :: l => by
    have ih := sumWeighted_chshTerm_decomp w l
    have hTerm : chshTerm σ = corrE00 σ + corrE01 σ + corrE10 σ - corrE11 σ := rfl
    have hMul : (w σ : Int) * chshTerm σ =
        (w σ : Int) * corrE00 σ + (w σ : Int) * corrE01 σ +
        (w σ : Int) * corrE10 σ - (w σ : Int) * corrE11 σ := by
      rw [hTerm, Int.mul_sub, Int.mul_add, Int.mul_add]
    simp only [sumWeighted, hMul, ih]
    omega

theorem pr_box_no_global_distribution (w : Assign → Nat)
    (hPos : 0 < sumWeights w allAssigns) :
    let M : Int := (sumWeights w allAssigns : Int)
    ¬ (sumWeighted w corrE00 allAssigns = M ∧
       sumWeighted w corrE01 allAssigns = M ∧
       sumWeighted w corrE10 allAssigns = M ∧
       sumWeighted w corrE11 allAssigns = -M) := by
  intro M ⟨h00, h01, h10, h11⟩
  have hBound := (finite_chsh_bound w allAssigns).2
  have hDecomp := sumWeighted_chshTerm_decomp w allAssigns
  have hEq4 : sumWeighted w chshTerm allAssigns = ((4 * sumWeights w allAssigns : Nat) : Int) := by
    omega
  have hEq2 : (2 : Int) * (sumWeights w allAssigns : Int) = ((2 * sumWeights w allAssigns : Nat) : Int) := by
    omega
  rw [hEq4, hEq2] at hBound
  have hNat : 4 * sumWeights w allAssigns ≤ 2 * sumWeights w allAssigns := Int.ofNat_le.mp hBound
  omega

theorem pr_box_locally_consistent :
    (∃ σ : Assign, corrE00 σ = 1) ∧
    (∃ σ : Assign, corrE01 σ = 1) ∧
    (∃ σ : Assign, corrE10 σ = 1) ∧
    (∃ σ : Assign, corrE11 σ = -1) := by
  refine ⟨⟨(true, true, true, true), by decide⟩,
          ⟨(true, true, true, true), by decide⟩,
          ⟨(true, true, true, true), by decide⟩,
          ⟨(true, true, true, false), by decide⟩⟩

/-! ## 6.2 Signed PR Negative-Mass Lower Bound `W ≤ 2·N` & Tight Witness -/

def intPosPart : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc _ => 0

def intNegPart : Int → Nat
  | Int.ofNat _ => 0
  | Int.negSucc n => n + 1

theorem int_pos_sub_neg (z : Int) :
    z = (intPosPart z : Int) - (intNegPart z : Int) := by
  cases z with
  | ofNat n => simp [intPosPart, intNegPart]
  | negSucc n =>
    simp [intPosPart, intNegPart]
    omega

def sumInt (v : Assign → Int) : List Assign → Int
  | [] => 0
  | σ :: l => v σ + sumInt v l

def sumSignedWeighted (v : Assign → Int) (f : Assign → Int) : List Assign → Int
  | [] => 0
  | σ :: l => v σ * f σ + sumSignedWeighted v f l

theorem sumInt_eq_pos_sub_neg (v : Assign → Int) :
    ∀ l : List Assign,
      sumInt v l =
        (sumWeights (fun σ => intPosPart (v σ)) l : Int) -
        (sumWeights (fun σ => intNegPart (v σ)) l : Int)
  | [] => by simp [sumInt, sumWeights]
  | σ :: l => by
    have ih := sumInt_eq_pos_sub_neg v l
    have hz := int_pos_sub_neg (v σ)
    simp only [sumInt, sumWeights]
    omega

theorem sumSignedWeighted_eq_pos_sub_neg (v f : Assign → Int) :
    ∀ l : List Assign,
      sumSignedWeighted v f l =
        sumWeighted (fun σ => intPosPart (v σ)) f l -
        sumWeighted (fun σ => intNegPart (v σ)) f l
  | [] => by simp [sumSignedWeighted, sumWeighted]
  | σ :: l => by
    have ih := sumSignedWeighted_eq_pos_sub_neg v f l
    have hz := int_pos_sub_neg (v σ)
    have hMul : v σ * f σ =
        ((intPosPart (v σ) : Int) * f σ) - ((intNegPart (v σ) : Int) * f σ) :=
      (congrArg (· * f σ) hz).trans (Int.sub_mul _ _ _)
    simp only [sumSignedWeighted, sumWeighted, hMul, ih]
    omega

theorem sumSignedWeighted_chshTerm_decomp (v : Assign → Int) :
    ∀ l : List Assign,
      sumSignedWeighted v chshTerm l =
        sumSignedWeighted v corrE00 l + sumSignedWeighted v corrE01 l +
        sumSignedWeighted v corrE10 l - sumSignedWeighted v corrE11 l
  | [] => by simp [sumSignedWeighted]
  | σ :: l => by
    have ih := sumSignedWeighted_chshTerm_decomp v l
    have hTerm : chshTerm σ = corrE00 σ + corrE01 σ + corrE10 σ - corrE11 σ := rfl
    have hMul : v σ * chshTerm σ =
        v σ * corrE00 σ + v σ * corrE01 σ +
        v σ * corrE10 σ - v σ * corrE11 σ := by
      rw [hTerm, Int.mul_sub, Int.mul_add, Int.mul_add]
    simp only [sumSignedWeighted, hMul, ih]
    omega

theorem pr_box_signed_negative_mass_lower_bound (v : Assign → Int) (W : Nat)
    (hSum : sumInt v allAssigns = (W : Int))
    (h00 : sumSignedWeighted v corrE00 allAssigns = (W : Int))
    (h01 : sumSignedWeighted v corrE01 allAssigns = (W : Int))
    (h10 : sumSignedWeighted v corrE10 allAssigns = (W : Int))
    (h11 : sumSignedWeighted v corrE11 allAssigns = -(W : Int)) :
    W ≤ 2 * sumWeights (fun σ => intNegPart (v σ)) allAssigns := by
  have hBoundPos : sumWeighted (fun σ => intPosPart (v σ)) chshTerm allAssigns ≤
      2 * (sumWeights (fun σ => intPosPart (v σ)) allAssigns : Int) :=
    (finite_chsh_bound (fun σ => intPosPart (v σ)) allAssigns).2
  have hBoundNeg : -2 * (sumWeights (fun σ => intNegPart (v σ)) allAssigns : Int) ≤
      sumWeighted (fun σ => intNegPart (v σ)) chshTerm allAssigns :=
    (finite_chsh_bound (fun σ => intNegPart (v σ)) allAssigns).1
  have hNegFlip : -sumWeighted (fun σ => intNegPart (v σ)) chshTerm allAssigns ≤
      -(-2 * (sumWeights (fun σ => intNegPart (v σ)) allAssigns : Int)) :=
    Int.neg_le_neg hBoundNeg
  have hLeRaw : sumWeighted (fun σ => intPosPart (v σ)) chshTerm allAssigns +
        (-sumWeighted (fun σ => intNegPart (v σ)) chshTerm allAssigns) ≤
      2 * (sumWeights (fun σ => intPosPart (v σ)) allAssigns : Int) +
        -(-2 * (sumWeights (fun σ => intNegPart (v σ)) allAssigns : Int)) :=
    Int.add_le_add hBoundPos hNegFlip
  have hDecomp := sumSignedWeighted_chshTerm_decomp v allAssigns
  rw [h00, h01, h10, h11] at hDecomp
  have hSplit := sumSignedWeighted_eq_pos_sub_neg v chshTerm allAssigns
  have hLhsEq : sumWeighted (fun σ => intPosPart (v σ)) chshTerm allAssigns +
        (-sumWeighted (fun σ => intNegPart (v σ)) chshTerm allAssigns) =
      ((4 * W : Nat) : Int) := by
    omega
  have hRhsEq : 2 * (sumWeights (fun σ => intPosPart (v σ)) allAssigns : Int) +
        -(-2 * (sumWeights (fun σ => intNegPart (v σ)) allAssigns : Int)) =
      ((2 * sumWeights (fun σ => intPosPart (v σ)) allAssigns +
        2 * sumWeights (fun σ => intNegPart (v σ)) allAssigns : Nat) : Int) := by
    omega
  rw [hLhsEq, hRhsEq] at hLeRaw
  have hNatLe : 4 * W ≤
      2 * sumWeights (fun σ => intPosPart (v σ)) allAssigns +
      2 * sumWeights (fun σ => intNegPart (v σ)) allAssigns :=
    Int.ofNat_le.mp hLeRaw
  have hSumSplit := sumInt_eq_pos_sub_neg v allAssigns
  have hBNInt : (sumWeights (fun σ => intPosPart (v σ)) allAssigns : Int) =
      ((W + sumWeights (fun σ => intNegPart (v σ)) allAssigns : Nat) : Int) := by
    omega
  have hBN : sumWeights (fun σ => intPosPart (v σ)) allAssigns =
      W + sumWeights (fun σ => intNegPart (v σ)) allAssigns :=
    Int.ofNat.inj hBNInt
  omega

def codexSignedPR (σ : Assign) : Int :=
  1 + chshTerm σ

theorem pr_box_signed_negative_mass_tight :
    sumInt codexSignedPR allAssigns = 16 ∧
    sumWeights (fun σ => intNegPart (codexSignedPR σ)) allAssigns = 8 ∧
    sumSignedWeighted codexSignedPR corrE00 allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE01 allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE10 allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE11 allAssigns = -16 := by
  decide

/-! ## 6.3 Separation of the Five `14/5` CHSH Objects (`Table B`) -/

theorem chsh_14_5_gt_classical : (14 : Nat) > 2 * 5 := by
  decide

theorem chsh_14_5_lt_tsirelson_sq : (14 * 14 : Nat) < 8 * 25 := by
  decide

/-- Scaled correlator tuples with common denominator `10` (`28 / 10 = 14 / 5`). -/
abbrev CorrTuple10 := Int × Int × Int × Int

def q2Tuple10 : CorrTuple10 := (6, 6, 8, -8)
def isoTuple10 : CorrTuple10 := (7, 7, 7, -7)
def sec1911Tuple10 : CorrTuple10 := (8, 8, 8, -4)
def wignerTuple10 : CorrTuple10 := (6, 8, 8, -6)

def chshScore10 (t : CorrTuple10) : Int :=
  t.1 + t.2.1 + t.2.2.1 - t.2.2.2

theorem five_14_5_tuples_share_score :
    chshScore10 q2Tuple10 = 28 ∧
    chshScore10 isoTuple10 = 28 ∧
    chshScore10 sec1911Tuple10 = 28 ∧
    chshScore10 wignerTuple10 = 28 := by
  decide

theorem five_14_5_tuples_pairwise_distinct :
    q2Tuple10 ≠ isoTuple10 ∧
    q2Tuple10 ≠ sec1911Tuple10 ∧
    q2Tuple10 ≠ wignerTuple10 ∧
    isoTuple10 ≠ sec1911Tuple10 ∧
    isoTuple10 ≠ wignerTuple10 ∧
    sec1911Tuple10 ≠ wignerTuple10 := by
  decide
end Ch06

end Aleph.Models.Genesis
