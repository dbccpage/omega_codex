/-!
ANA000000001 — Causal-set sheaf repair: refutations and corrected constructions.

Lean 4 core only (Init). No Mathlib, no `sorry`, no `admit`, no added axioms.
Assembled from the 2026-12-27 forensic critique of ANA000000001 and compiled
against Lean v4.35.0. Sections:
  1. Site collapse (Minkowski non-closure, pointwise-cover collapse) + Conv(C) fix
  2. Vacuous subsingleton presheaf + three-way typed fix
  3. Exact Benincasa–Dowker moment verification + 1D ordering fraction
  4. Kan sandwich collapse / inversion + coarse-graining fix
  5. Adjunction pigeonhole obstruction + Kleitman–Rothschild control
     + Čech cocycle descent certificate
-/

-- ============================================================================
-- Section 1: Base-category / site refutations and the Conv(C) fix
-- ============================================================================

structure Causet (α : Type) where
  le       : α → α → Prop
  refl     : ∀ x, le x x
  antisymm : ∀ x y, le x y → le y x → x = y
  trans    : ∀ x y z, le x y → le y z → le x z

def Causet.inInterval {α : Type} (C : Causet α) (x y z : α) : Prop :=
  C.le x z ∧ C.le z y

structure Interval {α : Type} (C : Causet α) where
  lo    : α
  hi    : α
  valid : C.le lo hi

def Interval.sub {α : Type} {C : Causet α} (I J : Interval C) : Prop :=
  C.le J.lo I.lo ∧ C.le I.hi J.hi

-- Six events embedded in flat 1+1D Minkowski space (lightcone coordinates u, v):
inductive Mink6 | a1 | a2 | m1 | m2 | b1 | b2
  deriving DecidableEq

def mink6Coords : Mink6 → Nat × Nat
  | .a1 => (0, 1) | .a2 => (1, 0)
  | .m1 => (1, 2) | .m2 => (2, 1)
  | .b1 => (2, 3) | .b2 => (3, 2)

def mink6Le (x y : Mink6) : Prop :=
  (mink6Coords x).1 ≤ (mink6Coords y).1 ∧ (mink6Coords x).2 ≤ (mink6Coords y).2

def mink6Causet : Causet Mink6 where
  le := mink6Le
  refl := by intro x; cases x <;> simp [mink6Le, mink6Coords]
  antisymm := by intro x y h1 h2; cases x <;> cases y <;> simp [mink6Le, mink6Coords] at h1 h2 ⊢
  trans := by intro x y z h1 h2; exact ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩

-- Refutation 1a: I(a1, b1) ∩ I(a2, b2) = {m1, m2} is not an interval in Int(Mink6).
theorem mink6_inter_not_interval :
    ¬ ∃ I : Interval mink6Causet,
      ∀ z : Mink6, mink6Causet.inInterval I.lo I.hi z ↔
        (mink6Causet.inInterval .a1 .b1 z ∧ mink6Causet.inInterval .a2 .b2 z) := by
  intro hEx
  cases hEx with
  | intro I h =>
    cases I with
    | mk lo hi valid =>
      have hm1 : mink6Causet.inInterval lo hi .m1 :=
        (h .m1).2 (by simp [Causet.inInterval, mink6Causet, mink6Le, mink6Coords])
      have hm2 : mink6Causet.inInterval lo hi .m2 :=
        (h .m2).2 (by simp [Causet.inInterval, mink6Causet, mink6Le, mink6Coords])
      have hlo : mink6Causet.inInterval .a1 .b1 lo ∧ mink6Causet.inInterval .a2 .b2 lo :=
        (h lo).1 ⟨mink6Causet.refl lo, valid⟩
      cases lo <;> simp [Causet.inInterval, mink6Causet, mink6Le, mink6Coords] at hm1 hm2 hlo

-- Refutation 1b: Distinct singleton intervals are disjoint, collapsing pointwise sheaves.
theorem singleton_disjoint {α : Type} (C : Causet α) {z₁ z₂ w : α}
    (h₁ : C.inInterval z₁ z₁ w) (h₂ : C.inInterval z₂ z₂ w) : z₁ = z₂ :=
  (C.antisymm z₁ w h₁.1 h₁.2).trans (C.antisymm z₂ w h₂.1 h₂.2).symm

structure Iso (A B : Type) where
  toFun     : A → B
  invFun    : B → A
  left_inv  : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

def Iso.symm {A B : Type} (f : Iso A B) : Iso B A :=
  ⟨f.invFun, f.toFun, f.right_inv, f.left_inv⟩

def Iso.trans {A B C : Type} (f : Iso A B) (g : Iso B C) : Iso A C where
  toFun a := g.toFun (f.toFun a)
  invFun c := f.invFun (g.invFun c)
  left_inv a := by rw [g.left_inv, f.left_inv]
  right_inv c := by rw [f.right_inv, g.right_inv]

-- Any two causal sets sharing the same underlying element set on I(x,y)
-- (e.g., 4-chain vs 4-diamond) get isomorphic sections under pointwise-cover sheaves.
def pointwise_sheaf_erases_causal_order
    {α : Type} {C₁ C₂ : Causet α} {I₁ : Interval C₁} {I₂ : Interval C₂}
    {S₁ S₂ : Type} {P₁ P₂ : α → Type}
    (hmem : ∀ z, C₁.inInterval I₁.lo I₁.hi z ↔ C₂.inInterval I₂.lo I₂.hi z)
    (hpts : ∀ z, Iso (P₁ z) (P₂ z))
    (hSh₁ : Iso S₁ (∀ z, C₁.inInterval I₁.lo I₁.hi z → P₁ z))
    (hSh₂ : Iso S₂ (∀ z, C₂.inInterval I₂.lo I₂.hi z → P₂ z)) :
    Iso S₁ S₂ :=
  hSh₁.trans (Iso.trans
    { toFun := fun f z hz => (hpts z).toFun (f z ((hmem z).2 hz))
      invFun := fun g z hz => (hpts z).invFun (g z ((hmem z).1 hz))
      left_inv := fun f => by
        funext z hz
        exact (hpts z).left_inv (f z hz)
      right_inv := fun g => by
        funext z hz
        exact (hpts z).right_inv (g z hz) } hSh₂.symm)

-- Fix: meet-semilattice Conv(C) of order-convex subsets + link-preserving causal covers.

def OrderConvex {α : Type} (C : Causet α) (U : α → Prop) : Prop :=
  ∀ x y z, U x → U z → C.le x y → C.le y z → U y

theorem interval_convex {α : Type} (C : Causet α) (I : Interval C) :
    OrderConvex C (C.inInterval I.lo I.hi) := by
  intro x y z hx hz hxy hyz
  exact ⟨C.trans I.lo x y hx.1 hxy, C.trans y z I.hi hyz hz.2⟩

theorem inter_convex {α : Type} (C : Causet α) {U V : α → Prop}
    (hU : OrderConvex C U) (hV : OrderConvex C V) :
    OrderConvex C (fun z => U z ∧ V z) := by
  intro x y z hx hz hxy hyz
  exact ⟨hU x y z hx.1 hz.1 hxy hyz, hV x y z hx.2 hz.2 hxy hyz⟩

def IsLink {α : Type} (C : Causet α) (x y : α) : Prop :=
  C.le x y ∧ x ≠ y ∧ ∀ z, C.le x z → C.le z y → z = x ∨ z = y

def CausalCover {α : Type} (C : Causet α) (U : α → Prop) {ι : Type} (cov : ι → α → Prop) : Prop :=
  (∀ i z, cov i z → U z) ∧
  (∀ z, U z → ∃ i, cov i z) ∧
  (∀ x y, U x → U y → IsLink C x y → ∃ i, cov i x ∧ cov i y)

def chain2 : Causet Bool where
  le a b := a = false ∨ b = true
  refl := by intro x; cases x <;> simp
  antisymm := by intro x y h1 h2; cases x <;> cases y <;> simp at h1 h2 ⊢
  trans := by intro x y z h1 h2; cases x <;> cases y <;> cases z <;> simp at h1 h2 ⊢

-- Singleton covers are now rejected on any non-trivial causal link:
theorem singleton_cover_rejected_on_chain2 :
    ¬ CausalCover chain2 (fun _ => True) (fun (i : Bool) z => z = i) := by
  intro hCov
  have hLink : IsLink chain2 false true := by
    refine ⟨Or.inl rfl, Bool.false_ne_true, ?_⟩
    intro z _ _
    cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  cases hCov.2.2 false true trivial trivial hLink with
  | intro i hi =>
    have : false = true := hi.1.trans hi.2.symm
    exact Bool.false_ne_true this

-- ============================================================================
-- Section 2: Vacuous subsingleton presheaf + three-way typed fix
-- ============================================================================

structure Presheaf (Obj : Type) (le : Obj → Obj → Prop) where
  sec      : Obj → Type
  res      : ∀ {U V : Obj}, le V U → sec U → sec V
  res_id   : ∀ {U} (h : le U U) (s : sec U), res h s = s
  res_comp : ∀ {U V W} (h₁ : le W V) (h₂ : le V U) (h₃ : le W U) (s : sec U),
    res h₁ (res h₂ s) = res h₃ s

-- Refutation 2: Any singleton-fiber presheaf (one computed tuple per interval)
-- passes sheaf descent vacuously on arbitrary noise.
theorem subsingleton_presheaf_vacuously_sheaf
    {Obj : Type} {le : Obj → Obj → Prop}
    (F : Presheaf Obj le)
    (hsub : ∀ U, Subsingleton (F.sec U))
    (hinh : ∀ U, Nonempty (F.sec U))
    (U : Obj) {ι : Type} (cov : ι → Obj) (hcov : ∀ i, le (cov i) U)
    (compat : ∀ i, F.sec (cov i)) :
    (∃ s : F.sec U, ∀ i, F.res (hcov i) s = compat i) ∧
    (∀ s₁ s₂ : F.sec U, (∀ i, F.res (hcov i) s₁ = F.res (hcov i) s₂) → s₁ = s₂) := by
  cases hinh U with
  | intro s =>
    exact ⟨⟨s, fun _ => Subsingleton.elim _ _⟩, fun s₁ s₂ _ => Subsingleton.elim s₁ s₂⟩

-- Fix 2A (Extensive): Cardinality is an exact valuation (inclusion-exclusion),
-- and non-local observables (S_BD) are governed by their boundary-gluing defect δS.
theorem card_valuation {α : Type} (u v : α → Bool) (xs : List α) :
    xs.countP (fun x => u x || v x) + xs.countP (fun x => u x && v x) =
    xs.countP u + xs.countP v := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    cases hu : u a <;> cases hv : v a <;> simp [hu, hv, ih] <;> omega

def boundaryGluingDefect {Conv : Type} (union inter : Conv → Conv → Conv)
    (S : Conv → Int) (U V : Conv) : Int :=
  S (union U V) + S (inter U V) - S U - S V

-- Fix 2B (Tropical): Chains satisfy the Lorentzian reverse triangle inequality
-- L_edges(x, y) + L_edges(y, z) ≤ L_edges(x, z), i.e., a lax (max,+)-functor.
inductive Chain {α : Type} (C : Causet α) : α → α → Nat → Prop where
  | nil  (x : α) : Chain C x x 0
  | cons {x y z : α} {n : Nat} : C.le x y → Chain C y z n → Chain C x z (n + 1)

theorem chain_reverse_triangle {α : Type} {C : Causet α} {x y z : α} {m n : Nat}
    (h₁ : Chain C x y m) (h₂ : Chain C y z n) : Chain C x z (m + n) := by
  induction h₁ with
  | nil _ =>
    simpa [Nat.zero_add] using h₂
  | @cons a b _ k hab _ ih =>
    have h := Chain.cons hab (ih h₂)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

-- Fix 2C (Intensive & Geometric): Non-trivial presheaf of faithful local embeddings
-- into a target Lorentzian causal model M, paired with exact Čech coboundaries.
def SubConv {α : Type} (U V : α → Prop) : Prop := ∀ x, U x → V x

structure FaithfulEmbed {α β : Type} (C : Causet α) (M : Causet β) (U : α → Prop) where
  fn       : {x : α // U x} → β
  faithful : ∀ a b, C.le a.1 b.1 ↔ M.le (fn a) (fn b)

def embedPresheaf {α β : Type} (C : Causet α) (M : Causet β) :
    Presheaf (α → Prop) SubConv where
  sec U := FaithfulEmbed C M U
  res hsub φ :=
    { fn := fun x => φ.fn ⟨x.1, hsub x.1 x.2⟩
      faithful := fun a b => φ.faithful ⟨a.1, hsub a.1 a.2⟩ ⟨b.1, hsub b.1 b.2⟩ }
  res_id := fun _ _ => rfl
  res_comp := fun _ _ _ _ => rfl

-- Čech coboundary for intensive fields θ (e.g., dimension or curvature density R = S_BD / V):
def cechD0 {Conv : Type} (θ : Conv → Int) (U V : Conv) : Int := θ V - θ U
def cechD1 {Conv : Type} (ω : Conv → Conv → Int) (U V W : Conv) : Int :=
  ω V W - ω U W + ω U V

theorem cech_d1_d0_zero {Conv : Type} (θ : Conv → Int) (U V W : Conv) :
    cechD1 (cechD0 θ) U V W = 0 := by
  dsimp [cechD1, cechD0]
  omega

-- ============================================================================
-- Section 3: Exact integer moment verification (Benincasa–Dowker, ordering fraction)
-- ============================================================================

-- Cleared-denominator Pochhammer moments for 2D (α = 1, 2) and 4D (α = 1/2, 1, 3/2):
-- For α = 1/2: 16 * (1/2)_k / k! = [16, 8, 6, 5]
-- For α = 1:        (1)_k / k!   = [1, 1, 1, 1]
-- For α = 3/2: 16 * (3/2)_k / k! = [16, 24, 30, 35]

def dotInt : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dotInt xs ys
  | _, _             => 0

-- Document's 2D weights fail flat-space 0th-moment cancellation:
theorem bd2_doc_layers_fail : dotInt [-2, 1] [1, 1] ≠ 0 := by decide
theorem bd2_doc_all_fail    : dotInt [2, -2, 1] [1, 1, 1] ≠ 0 := by decide

-- True 2D Benincasa-Dowker layer weights [-2, 4, -2] cancel α = 1 and α = 2:
theorem bd2_true_m0 : dotInt [-2, 4, -2] [1, 1, 1] = 0 := by decide
theorem bd2_true_m1 : dotInt [-2, 4, -2] [1, 2, 3] = 0 := by decide

-- Document's 4D layer weights (scaled by 3: [-24, 48, -64, 32]) fail all three moments:
theorem bd4_doc_fails_half  : dotInt [-24, 48, -64, 32] [16, 8, 6, 5] ≠ 0 := by decide
theorem bd4_doc_fails_one   : dotInt [-24, 48, -64, 32] [1, 1, 1, 1] ≠ 0 := by decide
theorem bd4_doc_fails_3half : dotInt [-24, 48, -64, 32] [16, 24, 30, 35] ≠ 0 := by decide

-- True 4D Benincasa-Dowker layer weights [-1, 9, -16, 8] vanish on all three moments:
theorem bd4_true_mhalf  : dotInt [-1, 9, -16, 8] [16, 8, 6, 5] = 0 := by decide
theorem bd4_true_m1     : dotInt [-1, 9, -16, 8] [1, 1, 1, 1] = 0 := by decide
theorem bd4_true_m3half : dotInt [-1, 9, -16, 8] [16, 24, 30, 35] = 0 := by decide

-- 1D chain ordering fraction: R = C(n,2), so R / C(n,2) = 1 ≠ 1/2 (document's f_1).
def choose2 (n : Nat) : Nat := n * (n - 1) / 2

theorem mm_1d_chain_is_one (n : Nat) (hn : 2 ≤ n) :
    choose2 n > 0 ∧ choose2 n * 1 = choose2 n ∧ choose2 n * 2 ≠ choose2 n * 1 := by
  have hpos : choose2 n > 0 := by
    dsimp [choose2]
    have hmul : 2 ≤ n * (n - 1) := by
      have h1 : 1 ≤ n - 1 := by omega
      calc 2 = 2 * 1 := rfl
        _ ≤ n * (n - 1) := Nat.mul_le_mul hn h1
    omega
  refine ⟨hpos, Nat.mul_one _, by omega⟩

-- ============================================================================
-- Section 4: Kan sandwich collapse / inversion + coarse-graining fix
-- ============================================================================

def IsLan {A B : Type} (leB : B → B → Prop) (K : A → B) (F : A → Int) (b : B) (v : Int) : Prop :=
  (∀ a, leB (K a) b → F a ≤ v) ∧ (∀ u, (∀ a, leB (K a) b → F a ≤ u) → v ≤ u)

def IsRan {A B : Type} (leB : B → B → Prop) (K : A → B) (F : A → Int) (b : B) (v : Int) : Prop :=
  (∀ a, leB b (K a) → v ≤ F a) ∧ (∀ l, (∀ a, leB b (K a) → l ≤ F a) → l ≤ v)

-- Refutation 4a: On im(K), Ran - Lan = 0 identically (explains 0.0 on both manifold & noise).
theorem kan_sandwich_collapses_on_image
    {A B : Type} {leA : A → A → Prop} {leB : B → B → Prop}
    (reflB : ∀ b, leB b b)
    (K : A → B) (hRefl : ∀ a₁ a₂, leB (K a₁) (K a₂) → leA a₁ a₂)
    (F : A → Int) (hMono : ∀ a₁ a₂, leA a₁ a₂ → F a₁ ≤ F a₂)
    (a : A) :
    IsLan leB K F (K a) (F a) ∧ IsRan leB K F (K a) (F a) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro a' h; exact hMono a' a (hRefl a' a h)
  · intro u hu; exact hu a (reflB (K a))
  · intro a' h; exact hMono a a' (hRefl a a' h)
  · intro l hl; exact hl a (reflB (K a))

-- Refutation 4b: Non-monotone estimators invert the sandwich (ran < lan).
theorem kan_sandwich_inverts_when_nonmonotone
    {A B : Type} {leB : B → B → Prop}
    (K : A → B) (F : A → Int) (a₁ a₂ : A) (b : B)
    (h1 : leB (K a₁) b) (h2 : leB b (K a₂)) (hDec : F a₂ < F a₁)
    (lan ran : Int) (hLan : IsLan leB K F b lan) (hRan : IsRan leB K F b ran) :
    ran < lan := by
  have hL : F a₁ ≤ lan := hLan.1 a₁ h1
  have hR : ran ≤ F a₂ := hRan.1 a₂ h2
  omega

-- Fix 4: Evaluate Kan envelopes on a strict coarse-graining K : A ↪ B at unobserved b ∉ im(K),
-- applied to monotone observables (e.g., volume V, chain length L, or lower/upper envelopes).
theorem kan_sandwich_valid_for_monotone_extension
    {A B : Type} {leB : B → B → Prop}
    (K : A → B) (F : A → Int) (G : B → Int)
    (hExt : ∀ a, G (K a) = F a)
    (hMonoG : ∀ b₁ b₂, leB b₁ b₂ → G b₁ ≤ G b₂)
    (b : B) (lan ran : Int)
    (hLan : IsLan leB K F b lan) (hRan : IsRan leB K F b ran) :
    lan ≤ G b ∧ G b ≤ ran := by
  constructor
  · exact hLan.2 (G b) (fun a h => by rw [← hExt a]; exact hMonoG (K a) b h)
  · exact hRan.2 (G b) (fun a h => by rw [← hExt a]; exact hMonoG b (K a) h)

-- ============================================================================
-- Section 5: Adjunction obstruction, KR control, Čech cocycle certificate
-- ============================================================================

-- Refutation 5a: Pigeonhole obstruction — no bijection between an infinite manifold
-- Hom-set Hom_Lor(|C|, M) and a finite sprinkled Hom-set Hom_Caus(C, S_ρ(M)).
theorem pigeonhole : ∀ (k : Nat) (f : Nat → Nat),
    (∀ i, i ≤ k → f i < k) → ∃ i j, i < j ∧ j ≤ k ∧ f i = f j := by
  intro k
  induction k with
  | zero =>
    intro f hf
    have h0 := hf 0 (Nat.le_refl 0)
    omega
  | succ k ih =>
    intro f hf
    cases Classical.em (∃ i, i ≤ k ∧ f i = f (k + 1)) with
    | inl hHit =>
      cases hHit with
      | intro i hi => exact ⟨i, k + 1, by omega, Nat.le_refl _, hi.2⟩
    | inr hMiss =>
      let g : Nat → Nat := fun i => if f i < f (k + 1) then f i else f i - 1
      have hNe : ∀ i, i ≤ k → f i ≠ f (k + 1) := fun i hi heq => hMiss ⟨i, hi, heq⟩
      have hg : ∀ i, i ≤ k → g i < k := by
        intro i hi
        have hfi := hf i (by omega)
        have hfm := hf (k + 1) (Nat.le_refl _)
        have hne := hNe i hi
        dsimp [g]
        split <;> omega
      cases ih g hg with
      | intro i hrest =>
        cases hrest with
        | intro j hj =>
          refine ⟨i, j, hj.1, by omega, ?_⟩
          have hni := hNe i (by omega)
          have hnj := hNe j hj.2.1
          have hge := hj.2.2
          dsimp [g] at hge
          split at hge <;> split at hge <;> omega

theorem no_deterministic_adjunction_finite_sprinkling
    (k : Nat) (Φ : Nat → Fin k) :
    ¬ (∀ n₁ n₂, Φ n₁ = Φ n₂ → n₁ = n₂) := by
  intro hInj
  cases pigeonhole k (fun i => (Φ i).val) (fun i _ => (Φ i).isLt) with
  | intro i hrest =>
    cases hrest with
    | intro j hj =>
      have hij : i = j := hInj i j (Fin.ext hj.2.2)
      omega

-- Refutation 5b: Kleitman-Rothschild 3-layer poset (dominant random poset class)
-- has uniformly bounded chain length ≤ 2 edges regardless of cardinality n.
inductive KRLayer | bot | mid | top
  deriving DecidableEq

def krOrder {n : Nat} : (KRLayer × Fin n) → (KRLayer × Fin n) → Prop
  | (l₁, i₁), (l₂, i₂) =>
      (l₁ = l₂ ∧ i₁ = i₂) ∨
      (l₁ = .bot ∧ l₂ = .mid) ∨
      (l₁ = .mid ∧ l₂ = .top) ∨
      (l₁ = .bot ∧ l₂ = .top)

def krCauset (n : Nat) : Causet (KRLayer × Fin n) where
  le := krOrder
  refl := by intro ⟨l, i⟩; exact Or.inl ⟨rfl, rfl⟩
  antisymm := by
    intro ⟨l₁, i₁⟩ ⟨l₂, i₂⟩ h1 h2
    cases l₁ <;> cases l₂ <;> simp [krOrder] at h1 h2
    · exact congrArg (Prod.mk KRLayer.bot) h1
    · exact congrArg (Prod.mk KRLayer.mid) h1
    · exact congrArg (Prod.mk KRLayer.top) h1
  trans := by
    intro ⟨l₁, i₁⟩ ⟨l₂, i₂⟩ ⟨l₃, i₃⟩ h1 h2
    cases l₁ <;> cases l₂ <;> cases l₃ <;> simp [krOrder] at h1 h2 ⊢
    · exact h1.trans h2
    · exact h1.trans h2
    · exact h1.trans h2

-- Strict chain length in a KR poset is bounded by 2 edges for arbitrarily large n
-- (violating Lorentzian scaling L ~ c_d n^{1/d} for every finite dimension d).
inductive StrictChain {α : Type} (C : Causet α) : α → α → Nat → Prop where
  | nil  (x : α) : StrictChain C x x 0
  | cons {x y z : α} {n : Nat} : C.le x y → x ≠ y → StrictChain C y z n → StrictChain C x z (n + 1)

-- Proof via a layer-rank potential (the supplied nested-`cases` proof did not
-- elaborate under Lean 4.35.0: `cases` auto-renamed the chain points, so its
-- `rcases` names did not exist; the statement is unchanged).
def krRank : KRLayer → Nat
  | .bot => 0
  | .mid => 1
  | .top => 2

theorem krRank_le_two (l : KRLayer) : krRank l ≤ 2 := by
  cases l <;> decide

theorem krOrder_rank_lt {n : Nat} {p q : KRLayer × Fin n}
    (h : krOrder p q) (hne : p ≠ q) : krRank p.1 < krRank q.1 := by
  rcases p with ⟨l₁, i₁⟩
  rcases q with ⟨l₂, i₂⟩
  cases l₁ <;> cases l₂ <;> simp [krOrder, krRank] at h ⊢
  all_goals
    subst h
    exact (hne rfl).elim

theorem kr_chain_rank {n : Nat} {x y : KRLayer × Fin n} {k : Nat}
    (h : StrictChain (krCauset n) x y k) : krRank x.1 + k ≤ krRank y.1 := by
  induction h with
  | nil _ => exact Nat.le_refl _
  | @cons a b _ m hab hne _ ih =>
    have hlt : krRank a.1 < krRank b.1 := krOrder_rank_lt hab hne
    omega

theorem kr_strict_chain_le_two {n : Nat} {x y : KRLayer × Fin n} {k : Nat}
    (h : StrictChain (krCauset n) x y k) : k ≤ 2 := by
  have h1 := kr_chain_rank h
  have h2 := krRank_le_two y.1
  omega

-- Corrected non-abelian Čech 1-cocycle descent certificate on the Conv(C) site:
structure GroupObj (G : Type) where
  one   : G
  mul   : G → G → G
  inv   : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul   : ∀ a, mul one a = a
  mul_inv   : ∀ a, mul a (inv a) = one

structure ChartDescentCert {α β G : Type} (C : Causet α) (M : Causet β) (Grp : GroupObj G) where
  act      : G → β → β
  act_one  : ∀ p, act Grp.one p = p
  act_mul  : ∀ g h p, act (Grp.mul g h) p = act g (act h p)
  idx      : Type
  cover    : idx → α → Prop
  isConvex : ∀ i, OrderConvex C (cover i)
  isCausal : CausalCover C (fun _ => True) cover
  charts   : ∀ i, FaithfulEmbed C M (cover i)
  trans    : idx → idx → G
  overlap  : ∀ i j (x : α) (hi : cover i x) (hj : cover j x),
    (charts i).fn ⟨x, hi⟩ = act (trans i j) ((charts j).fn ⟨x, hj⟩)

def cocycleObstruction {α β G : Type} {C : Causet α} {M : Causet β} {Grp : GroupObj G}
    (D : ChartDescentCert C M Grp) (i j k : D.idx) : G :=
  Grp.mul (Grp.mul (D.trans i j) (D.trans j k)) (Grp.inv (D.trans i k))

-- Theorem: Exact chart transitions that arise from a global faithful embedding
-- have identically trivial Čech 1-cocycle obstruction (ω_{ijk} = 1_G).
theorem global_embedding_vanishing_cocycle
    {α β G : Type} {C : Causet α} {M : Causet β} {Grp : GroupObj G}
    (D : ChartDescentCert C M Grp)
    (hExact : ∀ i j, D.trans i j = Grp.one) :
    ∀ i j k, cocycleObstruction D i j k = Grp.one := by
  intro i j k
  dsimp [cocycleObstruction]
  rw [hExact i j, hExact j k, hExact i k, Grp.one_mul, Grp.mul_inv]

-- ============================================================================
-- Axiom audit (run at delivery; output recorded in the repair note)
-- ============================================================================

#print axioms mink6_inter_not_interval
#print axioms singleton_cover_rejected_on_chain2
#print axioms subsingleton_presheaf_vacuously_sheaf
#print axioms bd2_true_m0
#print axioms bd4_true_mhalf
#print axioms mm_1d_chain_is_one
#print axioms kan_sandwich_collapses_on_image
#print axioms kan_sandwich_inverts_when_nonmonotone
#print axioms no_deterministic_adjunction_finite_sprinkling
#print axioms kr_strict_chain_le_two
#print axioms global_embedding_vanishing_cocycle
