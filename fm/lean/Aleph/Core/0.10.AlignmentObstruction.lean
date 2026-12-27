import Aleph.Core.«1.0.Core»
import Aleph.Core.«1.1.Aleph»

set_option autoImplicit false

/-!
# AlephCore.AlignmentObstruction — Finite Alignment Obstruction (AC-2 / v003, ANHYP-02)

AuthorityEffect: None.
Terms (host, priced): imports `AlephCore.«1.0.Core»` and `AlephCore.«1.1.Aleph»`
(reusing `Aleph.Capacity.fin_pigeonhole` and `Aleph.Finite.fact`). Zero `sorry`,
zero `admit`, zero custom axioms, zero Mathlib.

Constructive factorial enumeration of bijective alignments: a `decodeAlign` /
`encodeAlign` pair between `Fin (n!)` and `Bijection n` with both round-trips
proved (`encodeAlign_decodeAlign`, `decodeAlign_encodeAlign`). No `Equiv`
value is packaged. Exact binary capacity characterization `IsMinBits (n!) B`,
exact table values for `n ∈ {2, 3, 4, 5, 10}`, and the concrete two-slot
`<AB><CD>` symmetry witness.

Axiom fence: several theorems in this module compile to
`[propext, Classical.choice, Quot.sound]` through the imported owners (printed
by the `AlephCore.lean` audit); `alignment_min_bits_table` is axiom-free.
An earlier docstring claiming "zero `Classical.choice`" for
`alignment_binary_achievable` was incorrect and is corrected at the theorem.
See `../CLAIMS_AUDIT.md`.

Split 2026-12-26 from `AlephCore.«030_HostCommitmentsAndBoundary»` (former Part 4).
See `../RENAME_LEDGER.md`.
-/

namespace AlephCore.AlignmentObstruction
/-! ## Part 4 — Finite Alignment Obstruction (AC-2 / v003, ANHYP-02) -/

/-- A bijective alignment between two finite `n`-slot contexts (presented as `Fin n`). -/
structure Bijection (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

theorem Bijection.ext {n : Nat} {a b : Bijection n} (h : ∀ x, a.toFun x = b.toFun x) : a = b := by
  have hTo : a.toFun = b.toFun := funext h
  have hInv : a.invFun = b.invFun := funext fun y => by
    rw [← a.left_inv (b.invFun y), h, b.right_inv]
  cases a; cases b
  dsimp at hTo hInv
  subst hTo; subst hInv; rfl

theorem fact_pos : ∀ n : Nat, 0 < Aleph.Finite.fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

private def skipAt {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < p.val then ⟨i.val, Nat.lt_trans h p.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private def unskipAt {n : Nat} (p y : Fin (n + 1)) (hy : y ≠ p) : Fin n :=
  if h : y.val < p.val then ⟨y.val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ p.isLt)⟩
  else ⟨y.val - 1, by
    have hne : y.val ≠ p.val := fun hv => hy (Fin.ext hv)
    have hlt : y.val < n + 1 := y.isLt
    omega⟩

private theorem skipAt_ne {n : Nat} (p : Fin (n + 1)) (i : Fin n) : skipAt p i ≠ p := by
  intro h
  have hv : (skipAt p i).val = p.val := congrArg Fin.val h
  unfold skipAt at hv
  by_cases hc : i.val < p.val
  · simp [hc] at hv; omega
  · simp [hc] at hv; omega

private theorem unskipAt_skipAt {n : Nat} (p : Fin (n + 1)) (i : Fin n) :
    unskipAt p (skipAt p i) (skipAt_ne p i) = i := by
  apply Fin.ext
  unfold unskipAt skipAt
  by_cases h : i.val < p.val
  · simp [h]
  · have hge : ¬ (i.val + 1 < p.val) := by omega
    simp [h, hge]

private theorem skipAt_unskipAt {n : Nat} (p y : Fin (n + 1)) (hy : y ≠ p) :
    skipAt p (unskipAt p y hy) = y := by
  apply Fin.ext
  have hne : y.val ≠ p.val := fun hv => hy (Fin.ext hv)
  unfold skipAt unskipAt
  by_cases h : y.val < p.val
  · simp [h]
  · have hsub : ¬ (y.val - 1 < p.val) := by omega
    simp [h, hsub]; omega

private theorem skipAt_inj {n : Nat} {p : Fin (n + 1)} {i j : Fin n}
    (h : skipAt p i = skipAt p j) : i = j := by
  have := congrArg (fun y : { y : Fin (n + 1) // y ≠ p } => unskipAt p y.val y.property)
    (Subtype.ext h : (⟨skipAt p i, skipAt_ne p i⟩ : { y : Fin (n + 1) // y ≠ p }) =
      ⟨skipAt p j, skipAt_ne p j⟩)
  simpa [unskipAt_skipAt] using this

private def liftBij {n : Nat} (pos : Fin (n + 1)) (b : Bijection n) : Bijection (n + 1) where
  toFun x :=
    if h : x.val < n then skipAt pos (b.toFun ⟨x.val, h⟩) else pos
  invFun y :=
    if h : y = pos then ⟨n, Nat.lt_succ_self n⟩
    else (b.invFun (unskipAt pos y h)).castSucc
  left_inv x := by
    by_cases h : x.val < n
    · simp only [dite_eq_left h, dite_eq_right (skipAt_ne pos _), unskipAt_skipAt, b.left_inv]
      exact Fin.ext rfl
    · have hxlt : x.val < n + 1 := x.isLt
      have hxeq : x = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
      simp only [dite_eq_right h, ↓reduceDIte]
      exact hxeq.symm
  right_inv y := by
    by_cases h : y = pos
    · simp only [dite_eq_left h, dite_eq_right (Nat.lt_irrefl n)]
      exact h.symm
    · have hlt : (b.invFun (unskipAt pos y h)).val < n := (b.invFun _).isLt
      simp only [dite_eq_right h]
      rw [dite_eq_left (by simp [Fin.val_castSucc])]
      have harg : (⟨(b.invFun (unskipAt pos y h)).castSucc.val, hlt⟩ : Fin n) =
          b.invFun (unskipAt pos y h) := Fin.ext rfl
      rw [harg, b.right_inv, skipAt_unskipAt]

private def unliftBij {n : Nat} (b : Bijection (n + 1)) : Bijection n where
  toFun i :=
    let pos := b.toFun ⟨n, Nat.lt_succ_self n⟩
    have hne : b.toFun i.castSucc ≠ pos := fun h => by
      have := congrArg b.invFun h
      rw [b.left_inv, b.left_inv] at this
      have := congrArg Fin.val this
      exact Nat.ne_of_lt i.isLt this
    unskipAt pos (b.toFun i.castSucc) hne
  invFun j :=
    let pos := b.toFun ⟨n, Nat.lt_succ_self n⟩
    let y := b.invFun (skipAt pos j)
    have hlt : y.val < n := by
      have hne : y ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h => by
        have := congrArg b.toFun h
        rw [b.right_inv] at this
        exact skipAt_ne pos j this
      have hvalne : y.val ≠ n := fun hv => hne (Fin.ext hv)
      have hylt : y.val < n + 1 := y.isLt
      omega
    ⟨y.val, hlt⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    rw [skipAt_unskipAt, b.left_inv]
    rfl
  right_inv j := by
    apply Fin.ext
    dsimp only
    have hval : ((b.invFun (skipAt (b.toFun ⟨n, Nat.lt_succ_self n⟩) j)).val) < n := by
      have hne : b.invFun (skipAt (b.toFun ⟨n, Nat.lt_succ_self n⟩) j) ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h => by
        have := congrArg b.toFun h
        rw [b.right_inv] at this
        exact skipAt_ne (b.toFun ⟨n, Nat.lt_succ_self n⟩) j this
      have hvalne : (b.invFun (skipAt (b.toFun ⟨n, Nat.lt_succ_self n⟩) j)).val ≠ n :=
        fun hv => hne (Fin.ext hv)
      have hlt' := (b.invFun (skipAt (b.toFun ⟨n, Nat.lt_succ_self n⟩) j)).isLt
      omega
    have hcast : (⟨(b.invFun (skipAt (b.toFun ⟨n, Nat.lt_succ_self n⟩) j)).val, hval⟩ : Fin n).castSucc =
        b.invFun (skipAt (b.toFun ⟨n, Nat.lt_succ_self n⟩) j) := Fin.ext rfl
    have hsub : unskipAt (b.toFun ⟨n, Nat.lt_succ_self n⟩)
        (b.toFun (⟨(b.invFun (skipAt (b.toFun ⟨n, Nat.lt_succ_self n⟩) j)).val, hval⟩ : Fin n).castSucc)
        (by rw [hcast, b.right_inv]; exact skipAt_ne _ _) = j := by
      simp only [hcast, b.right_inv, unskipAt_skipAt]
    exact congrArg Fin.val hsub

private theorem unliftBij_liftBij_toFun {n : Nat} (pos : Fin (n + 1)) (b : Bijection n) (i : Fin n) :
    (unliftBij (liftBij pos b)).toFun i = b.toFun i := by
  dsimp only [unliftBij, liftBij]
  have hne : ¬ (n < n) := Nat.lt_irrefl n
  have hlt : i.castSucc.val < n := i.isLt
  have harg : (⟨i.castSucc.val, hlt⟩ : Fin n) = i := Fin.ext rfl
  simp only [dite_eq_right hne, dite_eq_left hlt, harg, unskipAt_skipAt]

private theorem unliftBij_liftBij {n : Nat} (pos : Fin (n + 1)) (b : Bijection n) :
    unliftBij (liftBij pos b) = b :=
  Bijection.ext (unliftBij_liftBij_toFun pos b)

/-- Constructive Lehmer/insertion bijection: decode `Fin (n!)` into `Bijection n`. -/
def decodeAlign : (n : Nat) → Fin (Aleph.Finite.fact n) → Bijection n
  | 0, _ => ⟨Fin.elim0, Fin.elim0, fun x => Fin.elim0 x, fun y => Fin.elim0 y⟩
  | n + 1, k =>
    let pos : Fin (n + 1) := ⟨k.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
    let rem : Fin (Aleph.Finite.fact n) := ⟨k.val / (n + 1), Nat.div_lt_of_lt_mul k.isLt⟩
    liftBij pos (decodeAlign n rem)

/-- Constructive Lehmer/insertion bijection: encode `Bijection n` into `Fin (n!)`. -/
def encodeAlign : (n : Nat) → Bijection n → Fin (Aleph.Finite.fact n)
  | 0, _ => ⟨0, Nat.zero_lt_one⟩
  | n + 1, b =>
    let pos := b.toFun ⟨n, Nat.lt_succ_self n⟩
    let rem := encodeAlign n (unliftBij b)
    ⟨pos.val + (n + 1) * rem.val, by
      have hp : pos.val < n + 1 := pos.isLt
      have hr : rem.val < Aleph.Finite.fact n := rem.isLt
      have hle : (n + 1) * (rem.val + 1) ≤ (n + 1) * Aleph.Finite.fact n :=
        Nat.mul_le_mul_left (n + 1) hr
      have hstep : pos.val + (n + 1) * rem.val < (n + 1) * (rem.val + 1) := by
        rw [Nat.mul_succ]; omega
      exact Nat.lt_of_lt_of_le hstep hle⟩

theorem decodeAlign_toFun_inj :
    ∀ (n : Nat) {k₁ k₂ : Fin (Aleph.Finite.fact n)},
      (∀ x, (decodeAlign n k₁).toFun x = (decodeAlign n k₂).toFun x) → k₁ = k₂
  | 0, k₁, k₂, _ => by
    apply Fin.ext
    have h1 := k₁.isLt; have h2 := k₂.isLt
    simp only [Aleph.Finite.fact] at h1 h2
    omega
  | n + 1, k₁, k₂, h => by
    have hlast := h ⟨n, Nat.lt_succ_self n⟩
    dsimp only [decodeAlign, liftBij] at hlast
    simp only [dite_eq_right (Nat.lt_irrefl n)] at hlast
    have hmod : k₁.val % (n + 1) = k₂.val % (n + 1) := congrArg Fin.val hlast
    have hrem_eq : ∀ i : Fin n,
        (decodeAlign n ⟨k₁.val / (n + 1), Nat.div_lt_of_lt_mul k₁.isLt⟩).toFun i =
        (decodeAlign n ⟨k₂.val / (n + 1), Nat.div_lt_of_lt_mul k₂.isLt⟩).toFun i := by
      intro i
      have hi := h i.castSucc
      dsimp only [decodeAlign, liftBij] at hi
      simp only [Fin.val_castSucc, dite_eq_left i.isLt] at hi
      have hpos_eq : (⟨k₁.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) =
          ⟨k₂.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := Fin.ext hmod
      rw [hpos_eq] at hi
      exact skipAt_inj hi
    have hdiv : k₁.val / (n + 1) = k₂.val / (n + 1) :=
      congrArg Fin.val (decodeAlign_toFun_inj n hrem_eq)
    apply Fin.ext
    rw [← Nat.div_add_mod k₁.val (n + 1), ← Nat.div_add_mod k₂.val (n + 1), hdiv, hmod]

theorem encodeAlign_decodeAlign :
    ∀ (n : Nat) (k : Fin (Aleph.Finite.fact n)), encodeAlign n (decodeAlign n k) = k
  | 0, k => by
    apply Fin.ext
    have hk := k.isLt
    simp only [Aleph.Finite.fact] at hk
    dsimp only [encodeAlign]
    omega
  | n + 1, k => by
    apply Fin.ext
    dsimp only [encodeAlign, decodeAlign]
    have hpos : (liftBij ⟨k.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
        (decodeAlign n ⟨k.val / (n + 1), Nat.div_lt_of_lt_mul k.isLt⟩)).toFun
        ⟨n, Nat.lt_succ_self n⟩ =
        ⟨k.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
      dsimp only [liftBij]; simp only [dite_eq_right (Nat.lt_irrefl n)]
    rw [hpos, unliftBij_liftBij, encodeAlign_decodeAlign n]
    exact Nat.mod_add_div k.val (n + 1)

theorem decodeAlign_encodeAlign_toFun :
    ∀ (n : Nat) (b : Bijection n) (x : Fin n), (decodeAlign n (encodeAlign n b)).toFun x = b.toFun x
  | 0, _, x => Fin.elim0 x
  | n + 1, b, x => by
    dsimp only [decodeAlign, encodeAlign, liftBij]
    have hpos_lt : (b.toFun ⟨n, Nat.lt_succ_self n⟩).val < n + 1 := (b.toFun _).isLt
    have hmod : ((b.toFun ⟨n, Nat.lt_succ_self n⟩).val +
        (n + 1) * (encodeAlign n (unliftBij b)).val) % (n + 1) =
        (b.toFun ⟨n, Nat.lt_succ_self n⟩).val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpos_lt]
    have hdiv : ((b.toFun ⟨n, Nat.lt_succ_self n⟩).val +
        (n + 1) * (encodeAlign n (unliftBij b)).val) / (n + 1) =
        (encodeAlign n (unliftBij b)).val := by
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos n), Nat.div_eq_of_lt hpos_lt, Nat.zero_add]
    by_cases hx : x.val < n
    · simp only [dite_eq_left hx]
      have hpos_eq : (⟨((b.toFun ⟨n, Nat.lt_succ_self n⟩).val +
          (n + 1) * (encodeAlign n (unliftBij b)).val) % (n + 1),
          Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) =
          b.toFun ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hmod
      have hrem_eq : (⟨((b.toFun ⟨n, Nat.lt_succ_self n⟩).val +
          (n + 1) * (encodeAlign n (unliftBij b)).val) / (n + 1),
          Nat.div_lt_of_lt_mul (encodeAlign (n + 1) b).isLt⟩ : Fin (Aleph.Finite.fact n)) =
          encodeAlign n (unliftBij b) := Fin.ext hdiv
      rw [hpos_eq, hrem_eq, decodeAlign_encodeAlign_toFun n (unliftBij b) ⟨x.val, hx⟩]
      dsimp only [unliftBij]
      rw [skipAt_unskipAt]
      exact congrArg b.toFun (Fin.ext rfl)
    · simp only [dite_eq_right hx]
      have hxeq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = x := Fin.ext (by have := x.isLt; dsimp only; omega)
      have hpos_eq : (⟨((b.toFun ⟨n, Nat.lt_succ_self n⟩).val +
          (n + 1) * (encodeAlign n (unliftBij b)).val) % (n + 1),
          Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) =
          b.toFun ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hmod
      rw [hpos_eq, hxeq]

theorem decodeAlign_encodeAlign (n : Nat) (b : Bijection n) :
    decodeAlign n (encodeAlign n b) = b :=
  Bijection.ext (decodeAlign_encodeAlign_toFun n b)

/-- General finite pigeonhole reusing `Aleph.Capacity.fin_pigeonhole`. -/
theorem fin_pigeonhole_lt {m r : Nat} (hlt : r < m) (f : Fin m → Fin r) :
    ∃ i j : Fin m, i ≠ j ∧ f i = f j := by
  have hle : r + 1 ≤ m := Nat.succ_le_of_lt hlt
  let g : Fin (r + 1) → Fin r := fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩
  rcases Aleph.Capacity.fin_pigeonhole g with ⟨i, j, hne, heq⟩
  refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩, ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩, ?_, heq⟩
  intro h
  have hv : i.val = j.val := Fin.mk.inj h
  exact hne (Fin.ext hv)

/-- Constructive binary bitstring decoding (LSB-first). -/
def bitsToNat : (B : Nat) → (Fin B → Bool) → Nat
  | 0, _ => 0
  | B + 1, bs => (if bs ⟨0, Nat.zero_lt_succ B⟩ then 1 else 0) + 2 * bitsToNat B (fun i => bs i.succ)

theorem bitsToNat_lt : ∀ (B : Nat) (bs : Fin B → Bool), bitsToNat B bs < 2 ^ B
  | 0, _ => Nat.zero_lt_one
  | B + 1, bs => by
    have ih := bitsToNat_lt B (fun i => bs i.succ)
    dsimp only [bitsToNat]
    rw [Nat.pow_succ]
    cases bs ⟨0, Nat.zero_lt_succ B⟩ <;> simp <;> omega

def bitsToFin (B : Nat) (bs : Fin B → Bool) : Fin (2 ^ B) :=
  ⟨bitsToNat B bs, bitsToNat_lt B bs⟩

theorem bitsToNat_inj :
    ∀ (B : Nat) {b₁ b₂ : Fin B → Bool}, bitsToNat B b₁ = bitsToNat B b₂ → ∀ i : Fin B, b₁ i = b₂ i
  | 0, _, _, _, i => Fin.elim0 i
  | B + 1, b₁, b₂, h, i => by
    dsimp only [bitsToNat] at h
    have h0 : b₁ ⟨0, Nat.zero_lt_succ B⟩ = b₂ ⟨0, Nat.zero_lt_succ B⟩ := by
      cases h1 : b₁ ⟨0, Nat.zero_lt_succ B⟩ <;> cases h2 : b₂ ⟨0, Nat.zero_lt_succ B⟩
      · rfl
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h; omega
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h; omega
      · rfl
    have hrest : bitsToNat B (fun j => b₁ j.succ) = bitsToNat B (fun j => b₂ j.succ) := by
      cases h1 : b₁ ⟨0, Nat.zero_lt_succ B⟩ <;> cases h2 : b₂ ⟨0, Nat.zero_lt_succ B⟩ <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h <;> omega
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨v + 1, hv⟩ =>
      exact bitsToNat_inj B hrest ⟨v, Nat.lt_of_succ_lt_succ hv⟩

/-- Constructive binary bitstring encoding (LSB-first). -/
def natToBits : (B : Nat) → Nat → (Fin B → Bool)
  | 0, _, i => Fin.elim0 i
  | _ + 1, k, ⟨0, _⟩ => k % 2 == 1
  | B + 1, k, ⟨v + 1, hv⟩ => natToBits B (k / 2) ⟨v, Nat.lt_of_succ_lt_succ hv⟩

theorem bitsToNat_natToBits :
    ∀ (B k : Nat), k < 2 ^ B → bitsToNat B (natToBits B k) = k
  | 0, k, hk => by
    simp only [Nat.pow_zero] at hk
    dsimp only [bitsToNat]
    omega
  | B + 1, k, hk => by
    have hdiv : k / 2 < 2 ^ B := by
      rw [Nat.pow_succ] at hk
      exact Nat.div_lt_of_lt_mul (by omega)
    dsimp only [bitsToNat]
    have htail : (fun i : Fin B => natToBits (B + 1) k i.succ) = natToBits B (k / 2) := rfl
    rw [htail, bitsToNat_natToBits B (k / 2) hdiv]
    have hhead : natToBits (B + 1) k ⟨0, Nat.zero_lt_succ B⟩ = (k % 2 == 1) := rfl
    rw [hhead]
    have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
    cases hm with
    | inl h0 => simp [h0]; omega
    | inr h1 => simp [h1]; omega

def finToBits (B : Nat) (k : Fin (2 ^ B)) : Fin B → Bool :=
  natToBits B k.val

/-- Exact alignment obstruction: any report into fewer than `n!` values collides
on two distinct bijective alignments and admits no total decoder recovering the alignment. -/
theorem alignment_obstruction_of_lt {n r : Nat} (hlt : r < Aleph.Finite.fact n)
    (report : Bijection n → Fin r) :
    AlephCore.Kernel.ExistsPair report id ∧ ¬ AlephCore.Kernel.Factors report id := by
  let f : Fin (Aleph.Finite.fact n) → Fin r := fun k => report (decodeAlign n k)
  rcases fin_pigeonhole_lt hlt f with ⟨k₁, k₂, hne, heq⟩
  have hbij_ne : decodeAlign n k₁ ≠ decodeAlign n k₂ := fun h =>
    hne (decodeAlign_toFun_inj n (fun x => congrArg (fun b : Bijection n => b.toFun x) h))
  exact ⟨⟨decodeAlign n k₁, decodeAlign n k₂, heq, hbij_ne⟩,
    AlephCore.Kernel.O_blocks_factors ⟨heq, hbij_ne⟩⟩

/-- Binary capacity lower bound: if `2 ^ B < n!`, no `B`-bit report recovers the exact alignment. -/
theorem alignment_binary_obstruction {n B : Nat} (hSmall : 2 ^ B < Aleph.Finite.fact n)
    (report : Bijection n → (Fin B → Bool)) :
    AlephCore.Kernel.ExistsPair report id ∧ ¬ AlephCore.Kernel.Factors report id := by
  let r' : Bijection n → Fin (2 ^ B) := fun b => bitsToFin B (report b)
  rcases alignment_obstruction_of_lt hSmall r' with ⟨⟨b₁, b₂, heq, hne⟩, _⟩
  have hnat : bitsToNat B (report b₁) = bitsToNat B (report b₂) := congrArg Fin.val heq
  have hrep : report b₁ = report b₂ := funext (bitsToNat_inj B hnat)
  exact ⟨⟨b₁, b₂, hrep, hne⟩, AlephCore.Kernel.O_blocks_factors ⟨hrep, hne⟩⟩

/-- Binary capacity achievability: if `n! ≤ 2 ^ B`, enumerating alignments gives a `B`-bit
report that factors `id` via the explicit `decodeAlign`/`encodeAlign` pair.
Axiom fence (corrected 2026-12-26): the compiled axiom set of this theorem is
`[propext, Classical.choice, Quot.sound]` (printed by the `AlephCore.lean` audit) —
the choice/quotient axioms enter through the imported `Aleph` capacity/kernel
owners, so an earlier "zero `Classical.choice`" claim here was incorrect.
See `../CLAIMS_AUDIT.md`. -/
theorem alignment_binary_achievable {n B : Nat} (hBig : Aleph.Finite.fact n ≤ 2 ^ B) :
    ∃ report : Bijection n → (Fin B → Bool), AlephCore.Kernel.Factors report id := by
  let report : Bijection n → (Fin B → Bool) := fun b => natToBits B (encodeAlign n b).val
  let dec : (Fin B → Bool) → Bijection n := fun bs =>
    let k := bitsToNat B bs
    if h : k < Aleph.Finite.fact n then decodeAlign n ⟨k, h⟩
    else decodeAlign n ⟨0, fact_pos n⟩
  refine ⟨report, dec, ?_⟩
  intro b
  dsimp only [dec, report]
  have hlt : (encodeAlign n b).val < 2 ^ B := Nat.lt_of_lt_of_le (encodeAlign n b).isLt hBig
  rw [bitsToNat_natToBits B (encodeAlign n b).val hlt, dite_eq_left (encodeAlign n b).isLt]
  exact decodeAlign_encodeAlign n b

/-- Float-free integer characterization of `B = ⌈log₂(m)⌉`. -/
def IsMinBits (m B : Nat) : Prop :=
  (B = 0 → m ≤ 1) ∧ (0 < B → 2 ^ (B - 1) < m) ∧ m ≤ 2 ^ B

instance (m B : Nat) : Decidable (IsMinBits m B) := by
  unfold IsMinBits
  infer_instance

/-- Tight binary encoding capacity theorem: at `B = ⌈log₂(n!)⌉ > 0`, `B - 1` bits always
suffer an obstruction pair while `B` bits achieve exact recovery. -/
theorem alignment_min_bits_exact {n B : Nat} (hMin : IsMinBits (Aleph.Finite.fact n) B)
    (hPos : 0 < B) :
    (∀ report : Bijection n → (Fin (B - 1) → Bool),
      AlephCore.Kernel.ExistsPair report id ∧ ¬ AlephCore.Kernel.Factors report id) ∧
    (∃ report : Bijection n → (Fin B → Bool), AlephCore.Kernel.Factors report id) :=
  ⟨alignment_binary_obstruction (hMin.2.1 hPos), alignment_binary_achievable hMin.2.2⟩

/-- Exact capacity table for `n ∈ {2, 3, 4, 5, 10}` checked directly in the Lean kernel. -/
theorem alignment_min_bits_table :
    IsMinBits (Aleph.Finite.fact 2) 1 ∧
    IsMinBits (Aleph.Finite.fact 3) 3 ∧
    IsMinBits (Aleph.Finite.fact 4) 5 ∧
    IsMinBits (Aleph.Finite.fact 5) 7 ∧
    IsMinBits (Aleph.Finite.fact 10) 22 := by
  decide

/-- Concrete `<AB><CD>` (`n = 2`) alignments: identity and slot-swapping. -/
def idAlign2 : Bijection 2 where
  toFun x := x
  invFun y := y
  left_inv _ := rfl
  right_inv _ := rfl

def swapFun2 : Fin 2 → Fin 2
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩

def swapAlign2 : Bijection 2 where
  toFun := swapFun2
  invFun := swapFun2
  left_inv x := by match x with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  right_inv y := by match y with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- Any report invariant between the two contrast-preserving two-slot alignments
exhibits `AlephCore.Kernel.O` and blocks exact alignment decoding. -/
theorem two_slot_symmetry_obstruction {R : Type} (report : Bijection 2 → R)
    (hInv : report idAlign2 = report swapAlign2) :
    idAlign2 ≠ swapAlign2 ∧
    (∀ x y : Fin 2, x ≠ y ↔ idAlign2.toFun x ≠ idAlign2.toFun y) ∧
    (∀ x y : Fin 2, x ≠ y ↔ swapAlign2.toFun x ≠ swapAlign2.toFun y) ∧
    AlephCore.Kernel.O report id idAlign2 swapAlign2 ∧
    ¬ AlephCore.Kernel.Factors report id := by
  have hne : idAlign2 ≠ swapAlign2 := by
    intro h
    have h0 := congrArg (fun b : Bijection 2 => (b.toFun ⟨0, by omega⟩).val) h
    cases h0
  refine ⟨hne, fun _ _ => Iff.rfl, ?_, ⟨hInv, hne⟩, AlephCore.Kernel.O_blocks_factors ⟨hInv, hne⟩⟩
  intro x y
  constructor
  · intro hxy heq
    exact hxy (by rw [← swapAlign2.left_inv x, ← swapAlign2.left_inv y, heq])
  · intro hne' heq
    exact hne' (congrArg swapAlign2.toFun heq)

end AlephCore.AlignmentObstruction
