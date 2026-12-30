import AnomalonV000.Core
import AnomalonV000.Acquisition

set_option autoImplicit false

/-!
# AnomalonV000.DirectedAdversarialRepair

AuthorityEffect: None.
Terms: `AnomalonV000.Core`, `AnomalonV000.Acquisition` (`Init` only).
Covers:
1. Directed protected reachability and negative certificate duality (`F313`).
2. Constrained-interval certificate lattice `[I_min, I_max]` (`F320`, `F340`)
   plus the 4-node non-forward-closed countermodel.
3. Directed protected repair capability acquisition via obstruction cuts (`F315`, `F316`).
4. Resource-bounded budget lifting (`F314`), bottleneck zero-extra-state (`F321`),
   and non-minimal lift countermodel (`F341`).
5. Adversarial two-player sure-winning games (`F322`): `cpre`, `winSure` via `lfpFin`,
   rank-certified memoryless policy, adversarial trap duality, monotone adversarial
   cut acquisition, existential-vs-sure countermodel, and partial-observation
   belief-state countermodel (`F358`).
-/

namespace AnomalonV000.DirectedAdversarialRepair

open AnomalonV000.Core
open AnomalonV000.Core.BitSet
open AnomalonV000.Acquisition

/-! ## 1. Directed protected repair & certificate lattice (`F313`, `F320`, `F340`) -/

structure DiGraph (n : Nat) where
  edge : Fin n → Fin n → Bool

def postStep {n : Nat} (G : DiGraph n) (P : BitSet n) (Z : BitSet n) : BitSet n :=
  fun y => P y && decide (∃ x : Fin n, Z x = true ∧ G.edge x y = true)

def preStep {n : Nat} (G : DiGraph n) (P : BitSet n) (Z : BitSet n) : BitSet n :=
  fun x => P x && decide (∃ y : Fin n, G.edge x y = true ∧ Z y = true)

theorem postStep_mono {n : Nat} (G : DiGraph n) (P : BitSet n) : OpMono (postStep G P) := by
  intro A B hAB y hy
  simp only [postStep, Bool.and_eq_true, decide_eq_true_eq] at hy ⊢
  obtain ⟨hPy, x, hxA, he⟩ := hy
  exact ⟨hPy, x, hAB x hxA, he⟩

theorem preStep_mono {n : Nat} (G : DiGraph n) (P : BitSet n) : OpMono (preStep G P) := by
  intro A B hAB x hx
  simp only [preStep, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
  obtain ⟨hPx, y, he, hyA⟩ := hx
  exact ⟨hPx, y, he, hAB y hyA⟩

def reachProtected {n : Nat} (G : DiGraph n) (P : BitSet n) (s : Fin n) : BitSet n :=
  lfpFin (closeOp (inter P (singleton s)) (postStep G P))

def backReachProtected {n : Nat} (G : DiGraph n) (P T : BitSet n) : BitSet n :=
  lfpFin (closeOp (inter P T) (preStep G P))

def ForwardClosedIn {n : Nat} (G : DiGraph n) (P I : BitSet n) : Prop :=
  ∀ x y : Fin n, I x = true → G.edge x y = true → P y = true → I y = true

def BackwardClosedIn {n : Nat} (G : DiGraph n) (P I : BitSet n) : Prop :=
  ∀ x y : Fin n, P x = true → G.edge x y = true → I y = true → I x = true

theorem postStep_subset_iff_forwardClosed {n : Nat} (G : DiGraph n) (P I : BitSet n) :
    subset (postStep G P I) I ↔ ForwardClosedIn G P I := by
  constructor
  · intro h x y hx he hyP
    apply h y
    simp only [postStep, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hyP, x, hx, he⟩
  · intro h y hy
    simp only [postStep, Bool.and_eq_true, decide_eq_true_eq] at hy
    obtain ⟨hyP, x, hx, he⟩ := hy
    exact h x y hx he hyP

theorem preStep_subset_iff_backwardClosed {n : Nat} (G : DiGraph n) (P I : BitSet n) :
    subset (preStep G P I) I ↔ BackwardClosedIn G P I := by
  constructor
  · intro h x y hxP he hy
    apply h x
    simp only [preStep, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hxP, y, he, hy⟩
  · intro h x hx
    simp only [preStep, Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨hxP, y, he, hy⟩ := hx
    exact h x y hxP he hy

def IsProtCert {n : Nat} (G : DiGraph n) (P T : BitSet n) (s : Fin n) (I : BitSet n) : Prop :=
  I s = true ∧ subset I P ∧ disjoint I T ∧ ForwardClosedIn G P I

theorem reachProtected_start {n : Nat} (G : DiGraph n) (P : BitSet n) (s : Fin n)
    (hs : P s = true) : reachProtected G P s s = true := by
  have hcl := lfpFin_closed (closeOp (inter P (singleton s)) (postStep G P))
    (closeOp_ext _ _)
  have ⟨hi, _⟩ := (closeOp_closed_iff _ _ _).mp hcl
  exact hi s (by dsimp only [inter, BitSet.singleton]; simp [hs])

theorem reachProtected_subset_P {n : Nat} (G : DiGraph n) (P : BitSet n) (s : Fin n) :
    subset (reachProtected G P s) P := by
  apply lfpFin_least _ (closeOp_mono _ (postStep_mono G P))
  apply (closeOp_closed_iff _ _ _).mpr
  refine ⟨inter_subset_left P (singleton s), fun y hy => ?_⟩
  simp only [postStep, Bool.and_eq_true] at hy; exact hy.1

theorem reachProtected_forwardClosed {n : Nat} (G : DiGraph n) (P : BitSet n) (s : Fin n) :
    ForwardClosedIn G P (reachProtected G P s) := by
  have hcl := lfpFin_closed (closeOp (inter P (singleton s)) (postStep G P))
    (closeOp_ext _ _)
  exact (postStep_subset_iff_forwardClosed G P _).mp ((closeOp_closed_iff _ _ _).mp hcl).2

theorem reachProtected_least {n : Nat} (G : DiGraph n) (P : BitSet n) (s : Fin n)
    {I : BitSet n} (hs : I s = true) (hfc : ForwardClosedIn G P I) :
    subset (reachProtected G P s) I := by
  apply lfpFin_least _ (closeOp_mono _ (postStep_mono G P))
  apply (closeOp_closed_iff _ _ _).mpr
  refine ⟨fun i hi => ?_, (postStep_subset_iff_forwardClosed G P I).mpr hfc⟩
  dsimp only [inter, BitSet.singleton] at hi
  rw [Bool.and_eq_true, decide_eq_true_eq] at hi
  rw [hi.2]; exact hs

/-- (`F313`) Exact duality: no protected path to `T` iff a forward-closed trap certificate exists. -/
theorem protected_reach_certificate_iff {n : Nat} (G : DiGraph n) (P T : BitSet n) (s : Fin n)
    (hs : P s = true) :
    disjoint (reachProtected G P s) T ↔ ∃ I : BitSet n, IsProtCert G P T s I := by
  constructor
  · intro hdis
    exact ⟨reachProtected G P s,
           reachProtected_start G P s hs,
           reachProtected_subset_P G P s,
           hdis,
           reachProtected_forwardClosed G P s⟩
  · rintro ⟨I, hsI, _, hdis, hfc⟩ x hxR hxT
    exact hdis x (reachProtected_least G P s hsI hfc x hxR) hxT

/-- (`F320`, `F340`) Clean proof of the upper bound `I ⊆ P \ backReachProtected`. -/
theorem protCert_subset_Imax {n : Nat} (G : DiGraph n) (P T : BitSet n) (s : Fin n)
    {I : BitSet n} (hI : IsProtCert G P T s I) :
    subset I (sdiff P (backReachProtected G P T)) := by
  have hback : subset (backReachProtected G P T) (sdiff univ I) := by
    -- Stronger invariant: `backReachProtected ⊆ P \ I`.
    have hstrong : subset (backReachProtected G P T) (sdiff P I) := by
      apply lfpFin_least _ (closeOp_mono _ (preStep_mono G P))
      apply (closeOp_closed_iff _ _ _).mpr
      refine ⟨fun y hy => ?_, (preStep_subset_iff_backwardClosed G P (sdiff P I)).mpr ?_⟩
      · simp only [inter, Bool.and_eq_true] at hy
        simp only [sdiff, Bool.and_eq_true, Bool.not_eq_true', hy.1, true_and]
        cases hIy : I y with
        | false => rfl
        | true => exact False.elim (hI.2.2.1 y hIy hy.2)
      · intro u v huP he hvPI
        simp only [sdiff, Bool.and_eq_true, Bool.not_eq_true'] at hvPI ⊢
        refine ⟨huP, ?_⟩
        cases hIu : I u with
        | false => rfl
        | true =>
          have hIv := hI.2.2.2 u v hIu he hvPI.1
          rw [hIv] at hvPI; cases hvPI.2
    intro x hx
    have := hstrong x hx
    simp only [sdiff, univ, Bool.and_eq_true, Bool.true_and] at this ⊢
    exact this.2
  intro x hxI
  simp only [sdiff, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨hI.2.1 x hxI, ?_⟩
  cases hb : backReachProtected G P T x with
  | false => rfl
  | true =>
    have := hback x hb
    simp [sdiff, univ, hxI] at this

/-- (`F320`, `F340`) Every certificate lies in the interval `[I_min, I_max]`. -/
theorem protCert_bracket {n : Nat} (G : DiGraph n) (P T : BitSet n) (s : Fin n)
    {I : BitSet n} (hI : IsProtCert G P T s I) :
    subset (reachProtected G P s) I ∧
    subset I (sdiff P (backReachProtected G P T)) :=
  ⟨reachProtected_least G P s hI.1 hI.2.2.2, protCert_subset_Imax G P T s hI⟩

theorem protCert_union_closed {n : Nat} (G : DiGraph n) (P T : BitSet n) (s : Fin n)
    {I J : BitSet n} (hI : IsProtCert G P T s I) (hJ : IsProtCert G P T s J) :
    IsProtCert G P T s (union I J) := by
  refine ⟨by simp [union, hI.1], union_subset hI.2.1 hJ.2.1, ?_, ?_⟩
  · intro x hx hT
    simp only [union, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · exact hI.2.2.1 x hx hT
    · exact hJ.2.2.1 x hx hT
  · intro x y hx he hyP
    simp only [union, Bool.or_eq_true] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (hI.2.2.2 x y hx he hyP)
    · exact Or.inr (hJ.2.2.2 x y hx he hyP)

theorem protCert_inter_closed {n : Nat} (G : DiGraph n) (P T : BitSet n) (s : Fin n)
    {I J : BitSet n} (hI : IsProtCert G P T s I) (hJ : IsProtCert G P T s J) :
    IsProtCert G P T s (inter I J) := by
  refine ⟨by simp [inter, hI.1, hJ.1], subset_trans (inter_subset_left I J) hI.2.1, ?_, ?_⟩
  · intro x hx hT
    simp only [inter, Bool.and_eq_true] at hx
    exact hI.2.2.1 x hx.1 hT
  · intro x y hx he hyP
    simp only [inter, Bool.and_eq_true] at hx ⊢
    exact ⟨hI.2.2.2 x y hx.1 he hyP, hJ.2.2.2 x y hx.2 he hyP⟩

/-- (`F340` countermodel) 4-node graph `s=0, a=1, b=2, t=3`, only edge `1 → 2`, `P = univ`:
    `I = {0, 1}` lies in `[I_min, I_max]` yet is NOT forward-closed! -/
theorem f340_interval_not_all_certs :
    let G : DiGraph 4 := ⟨fun x y => decide (x.val = 1 ∧ y.val = 2)⟩
    let T : BitSet 4 := singleton ⟨3, by omega⟩
    let s : Fin 4 := ⟨0, by omega⟩
    let I : BitSet 4 := fun x => decide (x.val = 0 ∨ x.val = 1)
    subset (reachProtected G univ s) I ∧
    subset I (sdiff univ (backReachProtected G univ T)) ∧
    ¬ ForwardClosedIn G univ I := by
  refine ⟨by decide, by decide, ?_⟩
  intro hfc
  have h2 := hfc ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide) rfl
  simp at h2

/-! ## 2. Protected repair capability acquisition (`F315`, `F316`) -/

def capGraph {n m : Nat} (base : DiGraph n) (caps : Fin m → DiGraph n) (B : BitSet m) : DiGraph n where
  edge x y := base.edge x y || decide (∃ a : Fin m, B a = true ∧ (caps a).edge x y = true)

def capReachable {n m : Nat} (base : DiGraph n) (caps : Fin m → DiGraph n)
    (P T : BitSet n) (s : Fin n) (B : BitSet m) : Prop :=
  intersects (reachProtected (capGraph base caps B) P s) T

def cutOf {n m : Nat} (caps : Fin m → DiGraph n) (P I : BitSet n) : BitSet m :=
  fun a => decide (∃ x y : Fin n, I x = true ∧ P y = true ∧ I y = false ∧ (caps a).edge x y = true)

theorem capReachable_upward {n m : Nat} (base : DiGraph n) (caps : Fin m → DiGraph n)
    (P T : BitSet n) (s : Fin n) :
    UpwardClosed (capReachable base caps P T s) := by
  intro A B hAB ⟨t, htA, htT⟩
  refine ⟨t, lfpFin_mono_op (closeOp_mono _ (postStep_mono _ P)) (closeOp_ext _ _) ?_ t htA, htT⟩
  intro Z y hy
  simp only [closeOp, postStep, union, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hy ⊢
  rcases hy with hy | hy | ⟨hPy, x, hxZ, hedge⟩
  · exact Or.inl hy
  · exact Or.inr (Or.inl hy)
  · right; right
    refine ⟨hPy, x, hxZ, ?_⟩
    simp only [capGraph, Bool.or_eq_true, decide_eq_true_eq] at hedge ⊢
    rcases hedge with hb | ⟨a, haA, hc⟩
    · exact Or.inl hb
    · exact Or.inr ⟨a, hAB a haA, hc⟩

/-- (`F315`) Exact cut characterization for directed protected capability acquisition. -/
theorem protected_acquisition_iff_hits_cuts {n m : Nat}
    (base : DiGraph n) (caps : Fin m → DiGraph n) (P T : BitSet n) (s : Fin n)
    (hs : P s = true) (B : BitSet m) :
    capReachable base caps P T s B ↔
      ∀ I : BitSet n, IsProtCert base P T s I → intersects B (cutOf caps P I) := by
  constructor
  · intro hReach I hI
    exact Classical.byContradiction fun hNo => by
      have hdis := not_intersects_iff_disjoint.mp hNo
      have hfcB : ForwardClosedIn (capGraph base caps B) P I := by
        intro x y hxI hedge hyP
        simp only [capGraph, Bool.or_eq_true, decide_eq_true_eq] at hedge
        rcases hedge with hb | ⟨a, haB, hc⟩
        · exact hI.2.2.2 x y hxI hb hyP
        · cases hIy : I y with
          | true => rfl
          | false =>
            have hcut : cutOf caps P I a = true := by
              simp only [cutOf, decide_eq_true_eq]; exact ⟨x, y, hxI, hyP, hIy, hc⟩
            exact False.elim (hdis a haB hcut)
      have hdisT := (protected_reach_certificate_iff (capGraph base caps B) P T s hs).mpr
        ⟨I, hI.1, hI.2.1, hI.2.2.1, hfcB⟩
      exact (not_intersects_iff_disjoint.mpr hdisT) hReach
  · intro hAll
    exact Classical.byContradiction fun hNoReach => by
      have hdisT := not_intersects_iff_disjoint.mp hNoReach
      let I := reachProtected (capGraph base caps B) P s
      have hIbase : IsProtCert base P T s I :=
        ⟨reachProtected_start _ P s hs,
         reachProtected_subset_P _ P s,
         hdisT,
         fun x y hx hb hyP => reachProtected_forwardClosed _ P s x y hx (by simp [capGraph, hb]) hyP⟩
      obtain ⟨a, haB, hcut⟩ := hAll I hIbase
      simp only [cutOf, decide_eq_true_eq] at hcut
      obtain ⟨x, y, hxI, hyP, hyNotI, hc⟩ := hcut
      have hIy : I y = true := reachProtected_forwardClosed (capGraph base caps B) P s x y hxI
        (by simp only [capGraph, Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr ⟨a, haB, hc⟩) hyP
      rw [hIy] at hyNotI; cases hyNotI

/-! ## 3. Resource-bounded budget lifting (`F314`), bottleneck (`F321`) & non-minimality (`F341`) -/

structure WeightedGraph (n : Nat) where
  edge : Fin n → Fin n → Bool
  cost : Fin n → Fin n → Nat

inductive BoundedPath {n : Nat} (G : WeightedGraph n) (P : BitSet n) :
    Nat → Fin n → Fin n → Prop
  | refl (b : Nat) (x : Fin n) (hx : P x = true) : BoundedPath G P b x x
  | step {b : Nat} {x y z : Fin n}
      (hx : P x = true) (he : G.edge x y = true) (hc : G.cost x y ≤ b)
      (rest : BoundedPath G P (b - G.cost x y) y z) :
      BoundedPath G P b x z

inductive LiftedPath {n B : Nat} (G : WeightedGraph n) (P : BitSet n) :
    (Fin n × Fin (B + 1)) → (Fin n × Fin (B + 1)) → Prop
  | refl (p : Fin n × Fin (B + 1)) (hx : P p.1 = true) : LiftedPath G P p p
  | step {x y z : Fin n} {b b' b'' : Fin (B + 1)}
      (hx : P x = true) (he : G.edge x y = true)
      (hc : G.cost x y ≤ b.val) (hb' : b'.val = b.val - G.cost x y)
      (rest : LiftedPath G P (y, b') (z, b'')) :
      LiftedPath G P (x, b) (z, b'')

/-- (`F314`) Exact budget-lifting equivalence on `Fin n × Fin (B + 1)`. -/
theorem boundedPath_iff_liftedPath {n B : Nat} (G : WeightedGraph n) (P : BitSet n)
    (b : Fin (B + 1)) (s t : Fin n) :
    BoundedPath G P b.val s t ↔ ∃ bEnd : Fin (B + 1), LiftedPath G P (s, b) (t, bEnd) := by
  constructor
  · intro hp
    generalize hbv : b.val = bv at hp
    induction hp generalizing b with
    | refl _ x hx => exact ⟨b, LiftedPath.refl (x, b) hx⟩
    | @step bv x y z hx he hc rest ih =>
      have hle : G.cost x y ≤ b.val := hbv ▸ hc
      let b' : Fin (B + 1) := ⟨b.val - G.cost x y, by have := b.isLt; omega⟩
      have hb'val : b'.val = bv - G.cost x y := by dsimp [b']; omega
      obtain ⟨bEnd, hrest⟩ := ih b' hb'val
      exact ⟨bEnd, LiftedPath.step hx he hle (by dsimp [b']) hrest⟩
  · rintro ⟨bEnd, hlp⟩
    generalize hp1 : (s, b) = p₁ at hlp
    generalize hp2 : (t, bEnd) = p₂ at hlp
    induction hlp generalizing s b t bEnd with
    | refl p hx =>
      subst hp1
      have hst : s = t := (congrArg Prod.fst hp2).symm
      subst hst
      exact BoundedPath.refl b.val s hx
    | @step x y z b₁ b' b'' hx he hc hb' rest ih =>
      cases hp1
      have hz : z = t := (congrArg Prod.fst hp2).symm
      have hrest := ih (s := y) (b := b') (t := t) (bEnd := bEnd) rfl hp2
      rw [hb'] at hrest
      subst hz
      exact BoundedPath.step hx he hc hrest

/-- (`F321`) Bottleneck (peak-cost) budget needs zero extra state coordinate. -/
def thresholdGraph {n : Nat} (G : WeightedGraph n) (B : Nat) : DiGraph n :=
  ⟨fun x y => G.edge x y && decide (G.cost x y ≤ B)⟩

inductive BottleneckPath {n : Nat} (G : WeightedGraph n) (P : BitSet n) (B : Nat) :
    Fin n → Fin n → Prop
  | refl (x : Fin n) (hx : P x = true) : BottleneckPath G P B x x
  | step {x y z : Fin n} (hx : P x = true) (he : G.edge x y = true) (hc : G.cost x y ≤ B)
      (rest : BottleneckPath G P B y z) : BottleneckPath G P B x z

theorem bottleneck_iff_threshold_reach {n : Nat} (G : WeightedGraph n) (P : BitSet n) (B : Nat)
    (s t : Fin n) :
    BottleneckPath G P B s t ↔
      (P s = true ∧ reachProtected (thresholdGraph G B) P s t = true) := by
  constructor
  · intro h
    induction h with
    | refl x hx => exact ⟨hx, reachProtected_start _ P x hx⟩
    | @step x y z hx he hc _ ih =>
      obtain ⟨hyP, hreach⟩ := ih
      refine ⟨hx, ?_⟩
      have hsub : subset (reachProtected (thresholdGraph G B) P y)
          (reachProtected (thresholdGraph G B) P x) := by
        apply reachProtected_least _ P y
        · exact reachProtected_forwardClosed _ P x x y (reachProtected_start _ P x hx)
            (by simp [thresholdGraph, he, hc]) hyP
        · exact reachProtected_forwardClosed _ P x
      exact hsub z hreach
  · rintro ⟨_, hreach⟩
    have append : ∀ {a b c}, BottleneckPath G P B a b →
        G.edge b c = true → G.cost b c ≤ B → P c = true → BottleneckPath G P B a c := by
      intro a b c p
      induction p with
      | refl x hx => intro hbc hcb hPc; exact BottleneckPath.step hx hbc hcb (BottleneckPath.refl c hPc)
      | step hx he' hc' _ ih' => intro hbc hcb hPc; exact BottleneckPath.step hx he' hc' (ih' hbc hcb hPc)
    have hinv : ∀ k acc,
        (∀ u, acc u = true → BottleneckPath G P B s u) →
        ∀ u, iterF (closeOp (inter P (BitSet.singleton s)) (postStep (thresholdGraph G B) P)) k acc u = true →
          BottleneckPath G P B s u := by
      intro k
      induction k with
      | zero => intro acc hacc u hu; exact hacc u hu
      | succ k ih =>
        intro acc hacc u hu
        apply ih _ _ u hu
        intro v hv
        dsimp only [closeOp, postStep, union, inter, BitSet.singleton] at hv
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
        rcases hv with ⟨hPv, rfl⟩ | hv | ⟨hPv, w, hw, he⟩
        · exact BottleneckPath.refl _ hPv
        · exact hacc v hv
        · simp only [thresholdGraph, Bool.and_eq_true, decide_eq_true_eq] at he
          exact append (hacc w hw) he.1 he.2 hPv
    exact hinv n empty (fun _ h => by cases h) t hreach

/-- (`F341` countermodel) Zero-cost graph with budget `B = 2`: states `(x, 1)` and `(x, 2)`
    have identical future reachability, so `X × Fin 3` is strictly non-minimal. -/
theorem zero_cost_lift_nonminimal :
    let G : WeightedGraph 2 := ⟨fun x y => decide (x.val = 0 ∧ y.val = 1), fun _ _ => 0⟩
    ∀ (s t : Fin 2),
      BoundedPath G univ 1 s t ↔ BoundedPath G univ 2 s t := by
  intro G s t
  have castB : ∀ {b₁ b₂ : Nat} {u v : Fin 2},
      (∀ x y, G.cost x y = 0) → BoundedPath G univ b₁ u v → BoundedPath G univ b₂ u v := by
    intro b₁ b₂ u v hc0 hp
    induction hp generalizing b₂ with
    | refl _ x hx => exact BoundedPath.refl b₂ x hx
    | step hx he _ _ ih =>
      exact BoundedPath.step hx he (by rw [hc0]; exact Nat.zero_le _) ih
  exact ⟨castB (fun _ _ => rfl), castB (fun _ _ => rfl)⟩

/-! ## 4. Adversarial two-player sure-winning repair (`F322`, `F358`) -/

structure AdvGame (n a : Nat) where
  P : BitSet n
  T : BitSet n
  enabled : Fin n → Fin a → Bool
  outcomes : Fin n → Fin a → BitSet n
  nonempty_out : ∀ x act, enabled x act = true → intersects (outcomes x act) univ

def cpre {n a : Nat} (G : AdvGame n a) (Z : BitSet n) : BitSet n :=
  fun x => G.P x && decide (∃ act : Fin a, G.enabled x act = true ∧ subset (G.outcomes x act) Z)

theorem cpre_mono {n a : Nat} (G : AdvGame n a) : OpMono (cpre G) := by
  intro A B hAB x hx
  simp only [cpre, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
  obtain ⟨hPx, act, hen, hsub⟩ := hx
  exact ⟨hPx, act, hen, subset_trans hsub hAB⟩

def winSure {n a : Nat} (G : AdvGame n a) : BitSet n :=
  lfpFin (closeOp (inter G.T G.P) (cpre G))

def IsAdvTrap {n a : Nat} (G : AdvGame n a) (I : BitSet n) : Prop :=
  subset I G.P ∧ disjoint I G.T ∧
  ∀ x : Fin n, I x = true → ∀ act : Fin a, G.enabled x act = true →
    intersects (G.outcomes x act) (union I (compl G.P))

theorem winSure_subset_P {n a : Nat} (G : AdvGame n a) : subset (winSure G) G.P := by
  apply lfpFin_least _ (closeOp_mono _ (cpre_mono G))
  apply (closeOp_closed_iff _ _ _).mpr
  refine ⟨inter_subset_right G.T G.P, fun x hx => ?_⟩
  simp only [cpre, Bool.and_eq_true] at hx; exact hx.1

/-- (`F322`) Every adversarial trap is disjoint from `winSure`. -/
theorem winSure_disjoint_trap {n a : Nat} (G : AdvGame n a) {I : BitSet n}
    (hTrap : IsAdvTrap G I) : disjoint (winSure G) I := by
  have hsub : subset (winSure G) (sdiff G.P I) := by
    apply lfpFin_least _ (closeOp_mono _ (cpre_mono G))
    apply (closeOp_closed_iff _ _ _).mpr
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simp only [inter, Bool.and_eq_true] at hx
      simp only [sdiff, Bool.and_eq_true, Bool.not_eq_true', hx.2, true_and]
      cases hIx : I x with
      | false => rfl
      | true => exact False.elim (hTrap.2.1 x hIx hx.1)
    · simp only [cpre, Bool.and_eq_true, decide_eq_true_eq] at hx
      obtain ⟨hPx, act, hen, hOut⟩ := hx
      simp only [sdiff, Bool.and_eq_true, Bool.not_eq_true', hPx, true_and]
      cases hIx : I x with
      | false => rfl
      | true =>
        obtain ⟨y, hyO, hyBad⟩ := hTrap.2.2 x hIx act hen
        have hyPI := hOut y hyO
        simp only [sdiff, union, compl, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hyPI hyBad
        rcases hyBad with hyI | hyNotP
        · rw [hyI] at hyPI; cases hyPI.2
        · rw [hyPI.1] at hyNotP; cases hyNotP
  intro x hxW hxI
  have := hsub x hxW
  simp [sdiff, hxI] at this

theorem canonical_advTrap {n a : Nat} (G : AdvGame n a) :
    IsAdvTrap G (sdiff G.P (winSure G)) := by
  refine ⟨sdiff_subset G.P _, ?_, ?_⟩
  · intro x hxS hxT
    simp only [sdiff, Bool.and_eq_true, Bool.not_eq_true'] at hxS
    have hcl := lfpFin_closed (closeOp (inter G.T G.P) (cpre G)) (closeOp_ext _ _)
    have hW : winSure G x = true := ((closeOp_closed_iff _ _ _).mp hcl).1 x (by simp [inter, hxT, hxS.1])
    rw [hW] at hxS; cases hxS.2
  · intro x hxS act hen
    simp only [sdiff, Bool.and_eq_true, Bool.not_eq_true'] at hxS
    exact Classical.byContradiction fun hNo => by
      have hdis := not_intersects_iff_disjoint.mp hNo
      have hOutW : subset (G.outcomes x act) (winSure G) := by
        intro y hyO
        cases hPy : G.P y with
        | false =>
          exact False.elim (hdis y hyO (by simp [union, compl, hPy]))
        | true =>
          cases hWy : winSure G y with
          | true => rfl
          | false =>
            exact False.elim (hdis y hyO (by simp [union, sdiff, hPy, hWy]))
      have hcl := lfpFin_closed (closeOp (inter G.T G.P) (cpre G)) (closeOp_ext _ _)
      have hWx : winSure G x = true := ((closeOp_closed_iff _ _ _).mp hcl).2 x (by
        simp only [cpre, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hxS.1, act, hen, hOutW⟩)
      rw [hWx] at hxS; cases hxS.2

/-- (`F322`) Exact duality: `s` is not sure-winning iff `s` belongs to an adversarial trap. -/
theorem not_winSure_iff_advTrap {n a : Nat} (G : AdvGame n a) (s : Fin n) (hs : G.P s = true) :
    winSure G s = false ↔ ∃ I : BitSet n, IsAdvTrap G I ∧ I s = true := by
  constructor
  · intro hf
    exact ⟨sdiff G.P (winSure G), canonical_advTrap G, by simp [sdiff, hs, hf]⟩
  · rintro ⟨I, hTrap, hsI⟩
    cases hW : winSure G s with
    | false => rfl
    | true => exact False.elim (winSure_disjoint_trap G hTrap s hW hsI)

/-- Executable rank (`k` at which `x` first enters `winSure`). -/
def winAt {n a : Nat} (G : AdvGame n a) (k : Nat) : BitSet n :=
  iterF (closeOp (inter G.T G.P) (cpre G)) k empty

def findRank {n a : Nat} (G : AdvGame n a) (x : Fin n) : Nat → Option Nat
  | 0 => if winAt G 0 x then some 0 else none
  | k + 1 => match findRank G x k with
    | some r => some r
    | none => if winAt G (k + 1) x then some (k + 1) else none

def winRank {n a : Nat} (G : AdvGame n a) (x : Fin n) : Option Nat := findRank G x n

def extractActionFrom {n a : Nat} (G : AdvGame n a) (x : Fin n) (Z : BitSet n) : Option (Fin a) :=
  (List.finRange a).find? (fun act => G.enabled x act && subsetb (G.outcomes x act) Z)

/-- (`F322` policy extraction) Every state in `winAt (k+1) \ winAt k` has a certified
    action keeping all adversary outcomes inside `winAt k`. -/
theorem winning_step_has_action {n a : Nat} (G : AdvGame n a) (k : Nat) (x : Fin n)
    (hNew : winAt G (k + 1) x = true) (hNotOld : winAt G k x = false)
    (hNotT : G.T x = false) :
    ∃ act : Fin a, G.enabled x act = true ∧ subset (G.outcomes x act) (winAt G k) := by
  have hcl : winAt G (k + 1) x = closeOp (inter G.T G.P) (cpre G) (winAt G k) x := by
    exact congrFun (iterF_comm (closeOp (inter G.T G.P) (cpre G)) k empty) x
  rw [hcl] at hNew
  simp only [closeOp, inter, cpre, union, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hNew
  rcases hNew with ⟨hT, _⟩ | hOld | ⟨_, act, hen, hsub⟩
  · rw [hT] at hNotT; cases hNotT
  · rw [hOld] at hNotOld; cases hNotOld
  · exact ⟨act, hen, hsub⟩

/-- (`F322` monotone adversarial acquisition) Optional actions added to an `AdvGame`
    are monotone for `winSure`. -/
theorem adv_cap_mono {n a₁ a₂ : Nat} (G₁ : AdvGame n a₁) (G₂ : AdvGame n a₂)
    (hP : G₁.P = G₂.P) (hT : G₁.T = G₂.T)
    (hExt : ∀ x (act₁ : Fin a₁), G₁.enabled x act₁ = true →
      ∃ act₂ : Fin a₂, G₂.enabled x act₂ = true ∧ G₂.outcomes x act₂ = G₁.outcomes x act₁) :
    subset (winSure G₁) (winSure G₂) := by
  apply lfpFin_mono_op (closeOp_mono _ (cpre_mono G₁)) (closeOp_ext _ _)
  intro Z x hx
  simp only [closeOp, inter, cpre, union, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hx ⊢
  rw [← hP, ← hT]
  rcases hx with h | h | ⟨hPx, act₁, hen₁, hsub₁⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · right; right
    obtain ⟨act₂, hen₂, hout₂⟩ := hExt x act₁ hen₁
    exact ⟨hPx, act₂, hen₂, hout₂ ▸ hsub₁⟩

/-- Existential vs sure-winning countermodel on `Fin 2`:
    action `0` from `s=0` has outcomes `{0, 1}` with target `T = {1}`.
    There exists an outcome reaching `T` in 1 step, yet `winSure G 0 = false`. -/
theorem existential_not_sure_winning :
    let G : AdvGame 2 1 := {
      P := univ
      T := singleton ⟨1, by omega⟩
      enabled := fun x _ => decide (x.val = 0)
      outcomes := fun _ _ => univ
      nonempty_out := fun _ _ _ => ⟨⟨0, by omega⟩, rfl, rfl⟩
    }
    intersects (G.outcomes ⟨0, by omega⟩ ⟨0, by omega⟩) G.T ∧
    winSure G ⟨0, by omega⟩ = false := by
  refine ⟨⟨⟨1, by omega⟩, rfl, by decide⟩, ?_⟩
  decide

/-- (`F358` countermodel) Partial-observation blind move obstruction:
    2 indistinguishable states `{0, 1}`, action `0` wins only at `0`, action `1` wins only at `1`.
    Each state has a winning action, yet no uniform blind action wins at both. -/
theorem blind_partial_obs_obstruction :
    let ok : Fin 2 → Fin 2 → Prop := fun state act => state = act
    (∀ s : Fin 2, ∃ act : Fin 2, ok s act) ∧
    (¬ ∃ act : Fin 2, ∀ s : Fin 2, ok s act) := by
  refine ⟨fun s => ⟨s, rfl⟩, ?_⟩
  rintro ⟨act, hall⟩
  have h0 := hall ⟨0, by omega⟩
  have h1 := hall ⟨1, by omega⟩
  have := h0.trans h1.symm
  cases this

end AnomalonV000.DirectedAdversarialRepair
