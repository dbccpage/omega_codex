import WitnessedDifference.ConstructiveRationalHost

/-!
# Gaussian-Integer Pair Readouts under Mixing, Swap, Parallelogram, and Axis Separability

Lean 4.33.0 core formalization (`zero placeholders`, `zero Classical.choice`, axioms strictly
within `propext` and `Quot.sound`) establishing all 24 theorems of the `ℤ[i]^2` readout slice (`DER-12306`):

1. Exact `M`-image filtration, computable fuel-bounded ray decomposition `s = M^n p` (`p ∈ P`),
   exact 2-adic valuation `v_2(s)`, closed-form depth law `n(s) = v_2(s) + v_2(M s)`, and
   `D_4` signed-permutation root-class cardinalities (`4` on axes, `8` off axes).
2. Complete constructive classification of `(Mix)` and `(Mix) + (Swap)` readouts over
   constructive rationals `Rat` (`Q`), free root-orbit extension, and admissible positive scales.
3. Lattice polarization of `(Par)` on `ℤ^4`, rational PSD characterization, 4-slot rational
   Lagrange square decomposition, and complete classification of `(Mix) + (Swap) + (Par)` and
   `(Mix) + (Add)` (all separable binary PSD axis sums `q(a) + q(b)` at `c = 2`, plus `0`).
4. Computable bounded decidable search on `n ≤ |a_1| + |a_2| + |b_1| + |b_2|` replacing
   `Classical.propDecidable` in `cutNorm`, certifying both weakened-axis counterexamples
   (`exReIm` and `exReal`) constructively.

Scope fence: algebraic and lattice readout classification only; no physical probability claim.
AuthorityEffect: None.
-/

namespace WitnessedDifference.GaussianReadout

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ConstructiveRationalHost

set_option linter.unusedSimpArgs false

abbrev G := Int × Int
abbrev L := G × G
abbrev Readout := L → Rat
abbrev Scale := Option Rat

def zg : G := (0, 0)
def zl : L := (zg, zg)
def ga (a b : G) : G := (a.1 + b.1, a.2 + b.2)
def gs (a b : G) : G := (a.1 - b.1, a.2 - b.2)
def la (s t : L) : L := (ga s.1 t.1, ga s.2 t.2)
def ls (s t : L) : L := (gs s.1 t.1, gs s.2 t.2)
def m (s : L) : L := (ga s.1 s.2, gs s.1 s.2)
def sw (s : L) : L := (s.2, s.1)
def negG (a : G) : G := (-a.1, -a.2)
def negB (s : L) : L := (s.1, negG s.2)

def iterM : Nat → L → L
  | 0, s => s
  | Nat.succ n, s => m (iterM n s)

def dblPow : Nat → L → L
  | 0, s => s
  | Nat.succ n, s =>
    let t := dblPow n s
    la t t

def eqMod2 (a b : G) : Prop :=
  a.1 % 2 = b.1 % 2 ∧ a.2 % 2 = b.2 % 2

instance instDecidableEqMod2 (a b : G) : Decidable (eqMod2 a b) :=
  inferInstanceAs (Decidable (a.1 % 2 = b.1 % 2 ∧ a.2 % 2 = b.2 % 2))

def isRoot (p : L) : Prop := ¬ eqMod2 p.1 p.2

instance instDecidableIsRoot (p : L) : Decidable (isRoot p) :=
  inferInstanceAs (Decidable (¬ eqMod2 p.1 p.2))

abbrev Root := {p : L // isRoot p}

def vTwoIs (s : L) (k : Nat) : Prop :=
  ∃ u : L, s = dblPow k u ∧ ¬ (eqMod2 u.1 zg ∧ eqMod2 u.2 zg)

def pm (a b : G) : Prop := b = a ∨ b = (-(a.1), -(a.2))
def signedPerm (p q : L) : Prop :=
  (pm p.1 q.1 ∧ pm p.2 q.2) ∨ (pm p.1 q.2 ∧ pm p.2 q.1)

def classSize (p : L) (n : Nat) : Prop :=
  ∃ e : Fin n → L, (∀ i j : Fin n, e i = e j → i = j) ∧
    (∀ q : L, signedPerm p q ↔ ∃ i : Fin n, e i = q)

/-! ## Section 1: Orbit Decomposition, 2-adic Valuation, and Root Class Sizes -/

def unmix (s : L) : L :=
  (((s.1.1 + s.2.1) / 2, (s.1.2 + s.2.2) / 2),
   ((s.1.1 - s.2.1) / 2, (s.1.2 - s.2.2) / 2))

def div2L (s : L) : L :=
  ((s.1.1 / 2, s.1.2 / 2), (s.2.1 / 2, s.2.2 / 2))

def norm4 (s : L) : Nat :=
  s.1.1.natAbs * s.1.1.natAbs + s.1.2.natAbs * s.1.2.natAbs +
  s.2.1.natAbs * s.2.1.natAbs + s.2.2.natAbs * s.2.2.natAbs

theorem unmix_m (t : L) : unmix (m t) = t := by
  rcases t with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  dsimp [unmix, m, ga, gs]
  ext <;> dsimp
  · omega
  · omega
  · omega
  · omega

theorem m_injective {s t : L} (h : m s = m t) : s = t := by
  have h1 := congrArg unmix h
  rw [unmix_m, unmix_m] at h1
  exact h1

theorem iterM_injective (n : Nat) {s t : L} (h : iterM n s = iterM n t) : s = t := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (m_injective h)

theorem m_unmix {s : L} (h : eqMod2 s.1 s.2) : m (unmix s) = s := by
  rcases s with ⟨⟨u1, u2⟩, ⟨v1, v2⟩⟩
  rcases h with ⟨h1, h2⟩
  dsimp [eqMod2] at h1 h2
  dsimp [m, unmix, ga, gs]
  ext <;> dsimp
  · omega
  · omega
  · omega
  · omega

theorem image_m (s : L) :
    (∃ t : L, m t = s) ↔ eqMod2 s.1 s.2 := by
  rcases s with ⟨⟨u1, u2⟩, ⟨v1, v2⟩⟩
  constructor
  · rintro ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, h⟩
    simp only [m, ga, gs, Prod.mk.injEq] at h
    rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    dsimp [eqMod2]
    exact ⟨by omega, by omega⟩
  · intro h
    exact ⟨unmix ((u1, u2), (v1, v2)), m_unmix h⟩

theorem m_sq (s : L) : m (m s) = la s s := by
  rcases s with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  dsimp [m, ga, gs, la]
  ext <;> dsimp
  · omega
  · omega
  · omega
  · omega

theorem m_la (s t : L) : m (la s t) = la (m s) (m t) := by
  rcases s with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  rcases t with ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩
  dsimp [m, ga, gs, la]
  ext <;> dsimp
  · omega
  · omega
  · omega
  · omega

theorem m_dblPow (k : Nat) (s : L) : m (dblPow k s) = dblPow k (m s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [dblPow]
    rw [m_la, ih]

theorem even_odd_levels (k : Nat) (s : L) :
    iterM (2*k) s = dblPow k s ∧
    iterM (2*k+1) s = dblPow k (m s) := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨he, ho⟩
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have h2 : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := by omega
    have he2 : iterM (2 * (k + 1)) s = dblPow (k + 1) s := by
      rw [h1, iterM, ho, ← m_dblPow, m_sq]
      rfl
    refine ⟨he2, ?_⟩
    rw [h2, iterM, he2, m_dblPow]

theorem int_natAbs_sq (x : Int) : (x.natAbs * x.natAbs : Int) = x * x := by
  have h := Int.natAbs_mul_self' x
  exact h

theorem norm4_pos_of_ne_zl {s : L} (hs : s ≠ zl) : 0 < norm4 s := by
  rcases s with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  dsimp [norm4]
  if ha1 : a1 = 0 then
    if ha2 : a2 = 0 then
      if hb1 : b1 = 0 then
        if hb2 : b2 = 0 then
          exfalso
          apply hs
          subst ha1 ha2 hb1 hb2
          rfl
        else
          have hp : 0 < b2.natAbs := Int.natAbs_pos.mpr hb2
          have hm : 1 * 1 ≤ b2.natAbs * b2.natAbs := Nat.mul_le_mul hp hp
          omega
      else
        have hp : 0 < b1.natAbs := Int.natAbs_pos.mpr hb1
        have hm : 1 * 1 ≤ b1.natAbs * b1.natAbs := Nat.mul_le_mul hp hp
        omega
    else
      have hp : 0 < a2.natAbs := Int.natAbs_pos.mpr ha2
      have hm : 1 * 1 ≤ a2.natAbs * a2.natAbs := Nat.mul_le_mul hp hp
      omega
  else
    have hp : 0 < a1.natAbs := Int.natAbs_pos.mpr ha1
    have hm : 1 * 1 ≤ a1.natAbs * a1.natAbs := Nat.mul_le_mul hp hp
    omega

theorem int_parseval_pair (a b : Int) :
    (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
  have h1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by int_ring
  have h2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by int_ring
  omega

theorem norm4_m (t : L) : norm4 (m t) = 2 * norm4 t := by
  rcases t with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  have hcast : (norm4 (m ((a1, a2), (b1, b2))) : Int) = (2 * norm4 ((a1, a2), (b1, b2)) : Nat) := by
    dsimp [norm4, m, ga, gs]
    push_cast
    rw [Int.natAbs_mul_self', Int.natAbs_mul_self', Int.natAbs_mul_self', Int.natAbs_mul_self',
        Int.natAbs_mul_self', Int.natAbs_mul_self', Int.natAbs_mul_self', Int.natAbs_mul_self']
    have hp1 := int_parseval_pair a1 b1
    have hp2 := int_parseval_pair a2 b2
    omega
  exact Int.ofNat.inj hcast

theorem norm4_la_self (t : L) : norm4 (la t t) = 4 * norm4 t := by
  rw [← m_sq, norm4_m, norm4_m]
  omega

def decompAux : Nat → L → Nat × L
  | 0, s => (0, s)
  | fuel + 1, s =>
    if eqMod2 s.1 s.2 then
      let np := decompAux fuel (unmix s)
      (np.1 + 1, np.2)
    else
      (0, s)

def decomp (s : L) : Nat × L := decompAux (norm4 s) s

theorem decompAux_spec :
    ∀ (fuel : Nat) (s : L), s ≠ zl → norm4 s ≤ fuel →
      isRoot (decompAux fuel s).2 ∧ iterM (decompAux fuel s).1 (decompAux fuel s).2 = s
  | 0, s, hs, hle => by
    have hp := norm4_pos_of_ne_zl hs
    omega
  | fuel + 1, s, hs, hle => by
    dsimp [decompAux]
    if hmod : eqMod2 s.1 s.2 then
      rw [if_pos hmod]
      have hmu : m (unmix s) = s := m_unmix hmod
      have hu_ne : unmix s ≠ zl := by
        intro hz
        rw [hz] at hmu
        exact hs hmu.symm
      have hnorm : norm4 s = 2 * norm4 (unmix s) := by
        have hm := congrArg norm4 hmu
        rw [norm4_m] at hm
        exact hm.symm
      have hupos : 0 < norm4 (unmix s) := norm4_pos_of_ne_zl hu_ne
      have hule : norm4 (unmix s) ≤ fuel := by omega
      rcases decompAux_spec fuel (unmix s) hu_ne hule with ⟨hroot, hiter⟩
      refine ⟨hroot, ?_⟩
      dsimp [iterM]
      rw [hiter, hmu]
    else
      rw [if_neg hmod]
      exact ⟨hmod, rfl⟩

theorem decomp_isRoot (s : L) (hs : s ≠ zl) : isRoot (decomp s).2 :=
  (decompAux_spec (norm4 s) s hs (Nat.le_refl _)).1

theorem decomp_iterM (s : L) (hs : s ≠ zl) : iterM (decomp s).1 (decomp s).2 = s :=
  (decompAux_spec (norm4 s) s hs (Nat.le_refl _)).2

theorem iterM_unique :
    ∀ (j n : Nat) (q p : L), isRoot q → isRoot p → iterM j q = iterM n p → j = n ∧ q = p
  | 0, 0, q, p, _, _, h => ⟨rfl, h⟩
  | 0, n + 1, q, p, hq, _, h => by
    exfalso
    apply hq
    exact (image_m q).mp ⟨iterM n p, h.symm⟩
  | j + 1, 0, q, p, _, hp, h => by
    exfalso
    apply hp
    exact (image_m p).mp ⟨iterM j q, h⟩
  | j + 1, n + 1, q, p, hq, hp, h => by
    have hinj := m_injective h
    rcases iterM_unique j n q p hq hp hinj with ⟨hj, hqp⟩
    exact ⟨by omega, hqp⟩

theorem ray_decomposition (s : L) (hs : s ≠ zl) :
    ∃ (n : Nat) (p : L), isRoot p ∧ iterM n p = s ∧
      (∀ (j : Nat) (q : L), isRoot q → iterM j q = s →
        j = n ∧ q = p) := by
  refine ⟨(decomp s).1, (decomp s).2, decomp_isRoot s hs, decomp_iterM s hs, ?_⟩
  intro j q hq hj
  exact iterM_unique j (decomp s).1 q (decomp s).2 hq (decomp_isRoot s hs)
    (hj.trans (decomp_iterM s hs).symm)

theorem la_div2L {s : L} (h : eqMod2 s.1 zg ∧ eqMod2 s.2 zg) :
    la (div2L s) (div2L s) = s := by
  rcases s with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  rcases h with ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
  dsimp [eqMod2, zg] at ha1 ha2 hb1 hb2
  dsimp [la, ga, div2L]
  ext <;> dsimp
  · omega
  · omega
  · omega
  · omega

theorem dblPow_la_comm (k : Nat) (x : L) : dblPow k (la x x) = la (dblPow k x) (dblPow k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [dblPow]
    rw [ih]

theorem dblPow_succ_right (k : Nat) (x : L) : dblPow (k + 1) x = dblPow k (la x x) := by
  rw [dblPow_la_comm]
  rfl

theorem depth_and_root (k n : Nat) (u p : L)
    (hu : ¬ (eqMod2 u.1 zg ∧ eqMod2 u.2 zg))
    (hp : isRoot p) (h : iterM n p = dblPow k u) :
    (isRoot u → n = 2*k ∧ p = u) ∧
    (eqMod2 u.1 u.2 → n = 2*k+1 ∧ m p = u) := by
  constructor
  · intro hru
    have hev : iterM (2 * k) u = dblPow k u := (even_odd_levels k u).1
    exact iterM_unique n (2 * k) p u hp hru (h.trans hev.symm)
  · intro hmod
    have hmu : m (unmix u) = u := m_unmix hmod
    have hru : isRoot (unmix u) := by
      intro hmod2
      apply hu
      have h2 := m_unmix hmod2
      have hsq : la (unmix (unmix u)) (unmix (unmix u)) = u := by
        rw [← m_sq, h2, hmu]
      rcases unmix (unmix u) with ⟨⟨w1, w2⟩, ⟨z1, z2⟩⟩
      rcases u with ⟨⟨u1, u2⟩, ⟨v1, v2⟩⟩
      simp only [la, ga, Prod.mk.injEq] at hsq
      rcases hsq with ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩
      dsimp [eqMod2, zg]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have hod : iterM (2 * k + 1) (unmix u) = dblPow k u := by
      rw [(even_odd_levels k (unmix u)).2, hmu]
    rcases iterM_unique n (2 * k + 1) p (unmix u) hp hru (h.trans hod.symm) with ⟨hn, hpu⟩
    refine ⟨hn, ?_⟩
    rw [hpu, hmu]

def vTwoAux : Nat → L → Nat × L
  | 0, s => (0, s)
  | fuel + 1, s =>
    if eqMod2 s.1 zg ∧ eqMod2 s.2 zg then
      let ku := vTwoAux fuel (div2L s)
      (ku.1 + 1, ku.2)
    else
      (0, s)

theorem vTwoAux_spec :
    ∀ (fuel : Nat) (s : L), s ≠ zl → norm4 s ≤ fuel →
      s = dblPow (vTwoAux fuel s).1 (vTwoAux fuel s).2 ∧
      ¬ (eqMod2 (vTwoAux fuel s).2.1 zg ∧ eqMod2 (vTwoAux fuel s).2.2 zg)
  | 0, s, hs, hle => by
    have hp := norm4_pos_of_ne_zl hs
    omega
  | fuel + 1, s, hs, hle => by
    dsimp [vTwoAux]
    if h2 : eqMod2 s.1 zg ∧ eqMod2 s.2 zg then
      rw [if_pos h2]
      have hd : la (div2L s) (div2L s) = s := la_div2L h2
      have hne : div2L s ≠ zl := by
        intro hz
        rw [hz] at hd
        exact hs hd.symm
      have hnorm : norm4 s = 4 * norm4 (div2L s) := by
        have hm := congrArg norm4 hd
        rw [norm4_la_self] at hm
        exact hm.symm
      have hpos : 0 < norm4 (div2L s) := norm4_pos_of_ne_zl hne
      have hle' : norm4 (div2L s) ≤ fuel := by omega
      rcases vTwoAux_spec fuel (div2L s) hne hle' with ⟨heq, hnot⟩
      refine ⟨?_, hnot⟩
      dsimp [dblPow]
      rw [← heq, hd]
    else
      rw [if_neg h2]
      exact ⟨rfl, h2⟩

theorem la_injective {s t : L} (h : la s s = la t t) : s = t := by
  rw [← m_sq, ← m_sq] at h
  exact m_injective (m_injective h)

theorem dblPow_injective (k : Nat) {s t : L} (h : dblPow k s = dblPow k t) : s = t := by
  induction k with
  | zero => exact h
  | succ k ih =>
    dsimp [dblPow] at h
    exact ih (la_injective h)

theorem dblPow_succ_in_twoL (d : Nat) (v : L) :
    eqMod2 (dblPow (d + 1) v).1 zg ∧ eqMod2 (dblPow (d + 1) v).2 zg := by
  dsimp [dblPow]
  rcases dblPow d v with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  dsimp [la, ga, eqMod2, zg]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem vTwoIs_unique :
    ∀ (k j : Nat) (u v : L),
      ¬ (eqMod2 u.1 zg ∧ eqMod2 u.2 zg) →
      ¬ (eqMod2 v.1 zg ∧ eqMod2 v.2 zg) →
      dblPow k u = dblPow j v → k = j
  | 0, 0, _, _, _, _, _ => rfl
  | 0, j + 1, u, v, hu, _, h => by
    exfalso
    dsimp [dblPow] at h
    rw [h] at hu
    exact hu (dblPow_succ_in_twoL j v)
  | k + 1, 0, u, v, _, hv, h => by
    exfalso
    have hsym := h.symm
    dsimp [dblPow] at hsym
    rw [hsym] at hv
    exact hv (dblPow_succ_in_twoL k u)
  | k + 1, j + 1, u, v, hu, hv, h => by
    dsimp [dblPow] at h
    exact congrArg Nat.succ (vTwoIs_unique k j u v hu hv (la_injective h))

theorem unique_vTwo (s : L) (hs : s ≠ zl) :
    ∃ k : Nat, vTwoIs s k ∧
      (∀ j : Nat, vTwoIs s j → j = k) := by
  rcases vTwoAux_spec (norm4 s) s hs (Nat.le_refl _) with ⟨heq, hnot⟩
  refine ⟨(vTwoAux (norm4 s) s).1, ⟨(vTwoAux (norm4 s) s).2, heq, hnot⟩, ?_⟩
  rintro j ⟨v, hv, hnotv⟩
  exact vTwoIs_unique j (vTwoAux (norm4 s) s).1 v (vTwoAux (norm4 s) s).2 hnotv hnot (hv.symm.trans heq)

theorem depth_sum (s : L) (p : Root) (n k j : Nat)
    (h : iterM n p.val = s) (hk : vTwoIs s k) (hj : vTwoIs (m s) j) :
    n = k + j := by
  rcases hk with ⟨u, hsu, hu⟩
  have hiter : iterM n p.val = dblPow k u := h.trans hsu
  rcases depth_and_root k n u p.val hu p.property hiter with ⟨hcase1, hcase2⟩
  if hmod : eqMod2 u.1 u.2 then
    rcases hcase2 hmod with ⟨hn, hmpu⟩
    have hms : m s = dblPow (k + 1) p.val := by
      rw [hsu, m_dblPow, ← hmpu, m_sq, ← dblPow_succ_right]
    have hpnot : ¬ (eqMod2 p.val.1 zg ∧ eqMod2 p.val.2 zg) := by
      rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      apply p.property
      dsimp [eqMod2, zg] at h1 h2 h3 h4 ⊢
      exact ⟨by omega, by omega⟩
    rcases hj with ⟨v, hmsv, hv⟩
    have hkj : j = k + 1 := vTwoIs_unique j (k + 1) v p.val hv hpnot (hmsv.symm.trans hms)
    omega
  else
    rcases hcase1 hmod with ⟨hn, _⟩
    have hms : m s = dblPow k (m u) := by
      rw [hsu, m_dblPow]
    have hmunot : ¬ (eqMod2 (m u).1 zg ∧ eqMod2 (m u).2 zg) := by
      rintro ⟨⟨h1, h2⟩, _⟩
      apply hmod
      rcases u with ⟨⟨u1, u2⟩, ⟨v1, v2⟩⟩
      dsimp [m, ga, eqMod2, zg] at h1 h2 ⊢
      exact ⟨by omega, by omega⟩
    rcases hj with ⟨v, hmsv, hv⟩
    have hkj : j = k := vTwoIs_unique j k v (m u) hv hmunot (hmsv.symm.trans hms)
    omega

theorem negG_involutive (a : G) : negG (negG a) = a := by
  rcases a with ⟨x, y⟩
  dsimp [negG]
  ext <;> dsimp <;> omega

theorem negG_ne_self {a : G} (ha : a ≠ zg) : negG a ≠ a := by
  rcases a with ⟨x, y⟩
  intro h
  simp only [negG, Prod.mk.injEq] at h
  rcases h with ⟨h1, h2⟩
  apply ha
  dsimp [zg]
  ext <;> dsimp <;> omega

theorem pm_iff_eq_or_negG (a q : G) : pm a q ↔ q = a ∨ q = negG a := Iff.rfl

theorem pm_zg_iff (q : G) : pm zg q ↔ q = zg := by
  dsimp [pm, zg]
  constructor
  · rintro (h | h) <;> exact h
  · intro h; exact Or.inl h

theorem not_eqMod2_ne_pm {a b : G} (h : ¬ eqMod2 a b) : a ≠ b ∧ a ≠ negG b := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  refine ⟨?_, ?_⟩
  · intro heq
    apply h
    rw [heq]
    exact ⟨rfl, rfl⟩
  · intro heq
    apply h
    simp only [negG, Prod.mk.injEq] at heq
    rcases heq with ⟨e1, e2⟩
    dsimp [eqMod2]
    exact ⟨by omega, by omega⟩

def enumAxis (a : G) : Fin 4 → L
  | ⟨0, _⟩ => (a, zg)
  | ⟨1, _⟩ => (negG a, zg)
  | ⟨2, _⟩ => (zg, a)
  | ⟨3, _⟩ => (zg, negG a)

theorem enumAxis_inj {a : G} (ha : a ≠ zg) :
    ∀ i j : Fin 4, enumAxis a i = enumAxis a j → i = j := by
  have hna : negG a ≠ a := negG_ne_self ha
  have hnz : negG a ≠ zg := by
    intro h
    have := congrArg negG h
    rw [negG_involutive] at this
    exact ha this
  rintro ⟨i, hi⟩ ⟨j, hj⟩ heq
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
  | 0, 1 => exfalso; exact hna (congrArg Prod.fst heq).symm
  | 1, 0 => exfalso; exact hna (congrArg Prod.fst heq)
  | 0, 2 | 0, 3 => exfalso; exact ha (congrArg Prod.fst heq)
  | 2, 0 | 3, 0 => exfalso; exact ha (congrArg Prod.fst heq).symm
  | 1, 2 | 1, 3 => exfalso; exact hnz (congrArg Prod.fst heq)
  | 2, 1 | 3, 1 => exfalso; exact hnz (congrArg Prod.fst heq).symm
  | 2, 3 => exfalso; exact hna (congrArg Prod.snd heq).symm
  | 3, 2 => exfalso; exact hna (congrArg Prod.snd heq)
  | k + 4, _ => omega
  | _, k + 4 => omega

theorem enumAxis_iff (a : G) (q : L) :
    signedPerm (a, zg) q ↔ ∃ i : Fin 4, enumAxis a i = q := by
  rcases q with ⟨q1, q2⟩
  dsimp [signedPerm]
  rw [pm_zg_iff, pm_zg_iff, pm_iff_eq_or_negG, pm_iff_eq_or_negG]
  constructor
  · rintro ((⟨rfl | rfl, rfl⟩) | (⟨rfl | rfl, rfl⟩))
    · exact ⟨⟨0, by decide⟩, rfl⟩
    · exact ⟨⟨1, by decide⟩, rfl⟩
    · exact ⟨⟨2, by decide⟩, rfl⟩
    · exact ⟨⟨3, by decide⟩, rfl⟩
  · rintro ⟨⟨i, hi⟩, heq⟩
    match i with
    | 0 => simp only [enumAxis, Prod.mk.injEq] at heq; exact Or.inl ⟨Or.inl heq.1.symm, heq.2.symm⟩
    | 1 => simp only [enumAxis, Prod.mk.injEq] at heq; exact Or.inl ⟨Or.inr heq.1.symm, heq.2.symm⟩
    | 2 => simp only [enumAxis, Prod.mk.injEq] at heq; exact Or.inr ⟨Or.inl heq.2.symm, heq.1.symm⟩
    | 3 => simp only [enumAxis, Prod.mk.injEq] at heq; exact Or.inr ⟨Or.inr heq.2.symm, heq.1.symm⟩
    | k + 4 => omega

def enumOffAxis (a b : G) : Fin 8 → L
  | ⟨0, _⟩ => (a, b)
  | ⟨1, _⟩ => (a, negG b)
  | ⟨2, _⟩ => (negG a, b)
  | ⟨3, _⟩ => (negG a, negG b)
  | ⟨4, _⟩ => (b, a)
  | ⟨5, _⟩ => (b, negG a)
  | ⟨6, _⟩ => (negG b, a)
  | ⟨7, _⟩ => (negG b, negG a)

theorem enumOffAxis_inj {a b : G} (ha : a ≠ zg) (hb : b ≠ zg) (hmod : ¬ eqMod2 a b) :
    ∀ i j : Fin 8, enumOffAxis a b i = enumOffAxis a b j → i = j := by
  have hna : negG a ≠ a := negG_ne_self ha
  have hnb : negG b ≠ b := negG_ne_self hb
  rcases not_eqMod2_ne_pm hmod with ⟨hab, hanb⟩
  have hnab : negG a ≠ b := by
    intro h
    have := congrArg negG h
    rw [negG_involutive] at this
    exact hanb this
  have hnanb : negG a ≠ negG b := by
    intro h
    have := congrArg negG h
    rw [negG_involutive, negG_involutive] at this
    exact hab this
  rintro ⟨i, hi⟩ ⟨j, hj⟩ heq
  have hf := congrArg Prod.fst heq
  have hs := congrArg Prod.snd heq
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 => rfl
  | 0, 1 | 2, 3 => exfalso; exact hnb hs.symm
  | 1, 0 | 3, 2 => exfalso; exact hnb hs
  | 0, 2 | 0, 3 | 1, 2 | 1, 3 => exfalso; exact hna hf.symm
  | 2, 0 | 3, 0 | 2, 1 | 3, 1 => exfalso; exact hna hf
  | 4, 5 | 6, 7 => exfalso; exact hna hs.symm
  | 5, 4 | 7, 6 => exfalso; exact hna hs
  | 4, 6 | 4, 7 | 5, 6 | 5, 7 => exfalso; exact hnb hf.symm
  | 6, 4 | 7, 4 | 6, 5 | 7, 5 => exfalso; exact hnb hf
  | 0, 4 | 0, 5 | 1, 4 | 1, 5 => exfalso; exact hab hf
  | 4, 0 | 5, 0 | 4, 1 | 5, 1 => exfalso; exact hab hf.symm
  | 0, 6 | 0, 7 | 1, 6 | 1, 7 => exfalso; exact hanb hf
  | 6, 0 | 7, 0 | 6, 1 | 7, 1 => exfalso; exact hanb hf.symm
  | 2, 4 | 2, 5 | 3, 4 | 3, 5 => exfalso; exact hnab hf
  | 4, 2 | 5, 2 | 4, 3 | 5, 3 => exfalso; exact hnab hf.symm
  | 2, 6 | 2, 7 | 3, 6 | 3, 7 => exfalso; exact hnanb hf
  | 6, 2 | 7, 2 | 6, 3 | 7, 3 => exfalso; exact hnanb hf.symm
  | k + 8, _ => omega
  | _, k + 8 => omega

theorem enumOffAxis_iff (a b : G) (q : L) :
    signedPerm (a, b) q ↔ ∃ i : Fin 8, enumOffAxis a b i = q := by
  rcases q with ⟨q1, q2⟩
  dsimp [signedPerm]
  rw [pm_iff_eq_or_negG, pm_iff_eq_or_negG, pm_iff_eq_or_negG, pm_iff_eq_or_negG]
  constructor
  · rintro ((⟨rfl | rfl, rfl | rfl⟩) | (⟨rfl | rfl, rfl | rfl⟩))
    · exact ⟨⟨0, by decide⟩, rfl⟩
    · exact ⟨⟨1, by decide⟩, rfl⟩
    · exact ⟨⟨2, by decide⟩, rfl⟩
    · exact ⟨⟨3, by decide⟩, rfl⟩
    · exact ⟨⟨4, by decide⟩, rfl⟩
    · exact ⟨⟨6, by decide⟩, rfl⟩
    · exact ⟨⟨5, by decide⟩, rfl⟩
    · exact ⟨⟨7, by decide⟩, rfl⟩
  · rintro ⟨⟨i, hi⟩, heq⟩
    match i with
    | 0 => simp only [enumOffAxis, Prod.mk.injEq] at heq; exact Or.inl ⟨Or.inl heq.1.symm, Or.inl heq.2.symm⟩
    | 1 => simp only [enumOffAxis, Prod.mk.injEq] at heq; exact Or.inl ⟨Or.inl heq.1.symm, Or.inr heq.2.symm⟩
    | 2 => simp only [enumOffAxis, Prod.mk.injEq] at heq; exact Or.inl ⟨Or.inr heq.1.symm, Or.inl heq.2.symm⟩
    | 3 => simp only [enumOffAxis, Prod.mk.injEq] at heq; exact Or.inl ⟨Or.inr heq.1.symm, Or.inr heq.2.symm⟩
    | 4 => simp only [enumOffAxis, Prod.mk.injEq] at heq; exact Or.inr ⟨Or.inl heq.2.symm, Or.inl heq.1.symm⟩
    | 5 => simp only [enumOffAxis, Prod.mk.injEq] at heq; exact Or.inr ⟨Or.inr heq.2.symm, Or.inl heq.1.symm⟩
    | 6 => simp only [enumOffAxis, Prod.mk.injEq] at heq; exact Or.inr ⟨Or.inl heq.2.symm, Or.inr heq.1.symm⟩
    | 7 => simp only [enumOffAxis, Prod.mk.injEq] at heq; exact Or.inr ⟨Or.inr heq.2.symm, Or.inr heq.1.symm⟩
    | k + 8 => omega

theorem signedPerm_swap_left (a b : G) (q : L) :
    signedPerm (a, b) q ↔ signedPerm (b, a) q := by
  dsimp [signedPerm]
  exact ⟨fun h => h.elim (fun h1 => Or.inr ⟨h1.2, h1.1⟩) (fun h2 => Or.inl ⟨h2.2, h2.1⟩),
         fun h => h.elim (fun h1 => Or.inr ⟨h1.2, h1.1⟩) (fun h2 => Or.inl ⟨h2.2, h2.1⟩)⟩

theorem root_class_sizes (p : Root) :
    ((p.val.1 = zg ∨ p.val.2 = zg) → classSize p.val 4) ∧
    ((p.val.1 ≠ zg ∧ p.val.2 ≠ zg) → classSize p.val 8) := by
  rcases p with ⟨⟨a, b⟩, hp⟩
  dsimp [isRoot] at hp
  constructor
  · rintro (rfl | rfl)
    · have hb : b ≠ zg := fun h => hp (by rw [h]; exact ⟨rfl, rfl⟩)
      refine ⟨enumAxis b, enumAxis_inj hb, ?_⟩
      intro q
      rw [signedPerm_swap_left zg b q]
      exact enumAxis_iff b q
    · have ha : a ≠ zg := fun h => hp (by rw [h]; exact ⟨rfl, rfl⟩)
      exact ⟨enumAxis a, enumAxis_inj ha, enumAxis_iff a⟩
  · rintro ⟨ha, hb⟩
    exact ⟨enumOffAxis a b, enumOffAxis_inj ha hb hp, enumOffAxis_iff a b⟩

/-! ## Section 2: General `(Mix)` and `(Mix) + (Swap)` Classifications -/

def posScale : Scale → Prop
  | none => True
  | some r => 0 < r

def scales : Scale → Rat → Rat → Prop
  | none, x, y => x = 0 ∧ y = 0
  | some r, x, y => y = r * x

def OK (R : Readout) : Prop := R zl = 0 ∧ ∀ s : L, 0 ≤ R s
def vanishes (R : Readout) : Prop := ∀ s : L, R s = 0
def Mix (R : Readout) (c : Scale) : Prop :=
  ∀ s : L, scales c (R s) (R (m s))
def Swap (R : Readout) : Prop := ∀ s : L, R (sw s) = R s
def Par (R : Readout) : Prop :=
  ∀ s t : L, R (la s t) + R (ls s t) = 2 * R s + 2 * R t
def AddAxes (R : Readout) : Prop :=
  ∀ a b : G, R (la (a, zg) (zg, b)) = R (a, zg) + R (zg, b)
def Sep (R : Readout) : Prop :=
  ∃ u v : G → Rat, ∀ a b : G, R (a, b) = u a + v b

def powQ (r : Rat) : Nat → Rat
  | 0 => 1
  | Nat.succ n => r * powQ r n

def nonnegData (f : Root → Rat) : Prop := ∀ p : Root, 0 ≤ f p
def dataOK (f : Root → Rat) : Prop :=
  nonnegData f ∧ (∀ p q : Root, signedPerm p.val q.val → f p = f q)

def levels (r : Rat) (f : Root → Rat) (R : Readout) : Prop :=
  R zl = 0 ∧
  ∀ (n : Nat) (p : Root), R (iterM n p.val) = powQ r n * f p

theorem powQ_nonneg {r : Rat} (hr : 0 ≤ r) (n : Nat) : 0 ≤ powQ r n := by
  induction n with
  | zero =>
    dsimp [powQ]
    decide
  | succ n ih =>
    dsimp [powQ]
    exact Q.mul_nonneg hr ih

theorem iterM_zl (n : Nat) : iterM n zl = zl := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp [iterM]; rw [ih]; rfl

theorem iterM_root_ne_zl (n : Nat) (p : Root) : iterM n p.val ≠ zl := by
  intro hz
  have hpz : p.val = zl := iterM_injective n (hz.trans (iterM_zl n).symm)
  exact p.property (by rw [hpz]; exact ⟨rfl, rfl⟩)

def buildReadout (r : Rat) (f : Root → Rat) (s : L) : Rat :=
  if hs : s = zl then 0
  else powQ r (decomp s).1 * f ⟨(decomp s).2, decomp_isRoot s hs⟩

theorem buildReadout_levels (r : Rat) (f : Root → Rat) :
    levels r f (buildReadout r f) := by
  refine ⟨dif_pos rfl, ?_⟩
  intro n p
  have hne : iterM n p.val ≠ zl := iterM_root_ne_zl n p
  dsimp [buildReadout]
  rw [dif_neg hne]
  have huniq := iterM_unique (decomp (iterM n p.val)).1 n (decomp (iterM n p.val)).2 p.val
    (decomp_isRoot _ hne) p.property (decomp_iterM _ hne)
  rcases huniq with ⟨hn, hp⟩
  have hroot : (⟨(decomp (iterM n p.val)).2, decomp_isRoot (iterM n p.val) hne⟩ : Root) = p :=
    Subtype.ext hp
  rw [hn, hroot]

theorem levels_unique {r : Rat} {f : Root → Rat} {T R : Readout}
    (hT : levels r f T) (hR : levels r f R) : T = R := by
  funext s
  if hs : s = zl then
    rw [hs, hT.1, hR.1]
  else
    let q : Root := ⟨(decomp s).2, decomp_isRoot s hs⟩
    have heq : s = iterM (decomp s).1 q.val := (decomp_iterM s hs).symm
    rw [heq, hT.2 (decomp s).1 q, hR.2 (decomp s).1 q]

theorem levels_gives_ok_mix {r : Rat} (hr : 0 < r) {f : Root → Rat}
    (hf : nonnegData f) {R : Readout} (hlev : levels r f R) :
    OK R ∧ Mix R (some r) := by
  have hr0 : 0 ≤ r := ((ConstructiveRationalHost.lawfulLT.lt_iff 0 r).mp hr).1
  refine ⟨⟨hlev.1, ?_⟩, ?_⟩
  · intro s
    if hs : s = zl then
      rw [hs, hlev.1]
      exact ConstructiveRationalHost.le_refl 0
    else
      let q : Root := ⟨(decomp s).2, decomp_isRoot s hs⟩
      let n := (decomp s).1
      have heq : s = iterM n q.val := (decomp_iterM s hs).symm
      rw [heq, hlev.2 n q]
      exact Q.mul_nonneg (powQ_nonneg hr0 _) (hf q)
  · intro s
    dsimp [scales]
    if hs : s = zl then
      have hmz : m zl = zl := rfl
      rw [hs, hmz, hlev.1, Q.mul_zero]
    else
      let q : Root := ⟨(decomp s).2, decomp_isRoot s hs⟩
      let n := (decomp s).1
      have heq : s = iterM n q.val := (decomp_iterM s hs).symm
      have hmeq : m s = iterM (n + 1) q.val := by
        dsimp [iterM]
        rw [← heq]
      rw [hmeq, heq, hlev.2 (n + 1) q, hlev.2 n q]
      dsimp [powQ]
      rw [Q.mul_assoc]

theorem mix_gives_levels {r : Rat} {R : Readout} (h0 : R zl = 0) (hm : Mix R (some r)) :
    levels r (fun p => R p.val) R := by
  refine ⟨h0, ?_⟩
  intro n p
  induction n with
  | zero =>
    dsimp [iterM, powQ]
    rw [Q.one_mul]
  | succ n ih =>
    dsimp [iterM, powQ]
    have hstep : R (m (iterM n p.val)) = r * R (iterM n p.val) := hm (iterM n p.val)
    rw [hstep, ih, Q.mul_assoc]

theorem vanishes_ok_mix_swap {R : Readout} (hv : vanishes R) (c : Scale) :
    OK R ∧ Mix R c ∧ Swap R := by
  refine ⟨⟨hv zl, fun s => by rw [hv s]; exact ConstructiveRationalHost.le_refl 0⟩, ?_, ?_⟩
  · intro s
    cases c with
    | none => exact ⟨hv s, hv (m s)⟩
    | some r => dsimp [scales]; rw [hv (m s), hv s, Q.mul_zero]
  · intro s
    rw [hv (sw s), hv s]

theorem mix_alone_class (R : Readout) (c : Scale) (hc : posScale c) :
    (OK R ∧ Mix R c) ↔
    (vanishes R ∨ ∃ (r : Rat) (f : Root → Rat),
      c = some r ∧ nonnegData f ∧ levels r f R) := by
  constructor
  · rintro ⟨hok, hm⟩
    cases c with
    | none =>
      exact Or.inl (fun s => (hm s).1)
    | some r =>
      exact Or.inr ⟨r, fun p => R p.val, rfl, fun p => hok.2 p.val, mix_gives_levels hok.1 hm⟩
  · rintro (hv | ⟨r, f, rfl, hf, hlev⟩)
    · exact ⟨(vanishes_ok_mix_swap hv c).1, (vanishes_ok_mix_swap hv c).2.1⟩
    · exact levels_gives_ok_mix hc hf hlev

theorem free_mix_data (r : Rat) (hr : 0 < r)
    (f : Root → Rat) (hf : nonnegData f) :
    ∃ R : Readout, (OK R ∧ Mix R (some r) ∧ levels r f R) ∧
      (∀ T : Readout, levels r f T → T = R) := by
  let R := buildReadout r f
  have hlev := buildReadout_levels r f
  rcases levels_gives_ok_mix hr hf hlev with ⟨hok, hm⟩
  exact ⟨R, ⟨hok, hm, hlev⟩, fun T hT => levels_unique hT hlev⟩

theorem sw_m (s : L) : sw (m s) = m (negB s) := by
  rcases s with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  dsimp [sw, m, negB, negG, ga, gs]
  ext <;> dsimp
  · omega
  · omega
  · omega
  · omega

theorem sw_la (s t : L) : sw (la s t) = la (sw s) (sw t) := rfl

theorem sw_dblPow (k : Nat) (s : L) : sw (dblPow k s) = dblPow k (sw s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [dblPow]
    rw [sw_la, ih]

theorem sw_iterM_even (k : Nat) (s : L) : sw (iterM (2 * k) s) = iterM (2 * k) (sw s) := by
  rw [(even_odd_levels k s).1, (even_odd_levels k (sw s)).1, sw_dblPow]

theorem sw_iterM_odd (k : Nat) (s : L) : sw (iterM (2 * k + 1) s) = iterM (2 * k + 1) (negB s) := by
  rw [(even_odd_levels k s).2, (even_odd_levels k (negB s)).2, sw_dblPow, sw_m]

theorem isRoot_sw {p : L} (hp : isRoot p) : isRoot (sw p) := by
  intro h
  exact hp ⟨h.1.symm, h.2.symm⟩

theorem isRoot_negB {p : L} (hp : isRoot p) : isRoot (negB p) := by
  rcases p with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  intro h
  apply hp
  dsimp [negB, negG, eqMod2] at h ⊢
  rcases h with ⟨h1, h2⟩
  exact ⟨by omega, by omega⟩

theorem signedPerm_sw (p : L) : signedPerm p (sw p) :=
  Or.inr ⟨Or.inl rfl, Or.inl rfl⟩

theorem signedPerm_negB (p : L) : signedPerm p (negB p) :=
  Or.inl ⟨Or.inl rfl, Or.inr rfl⟩

theorem levels_swap_of_dataOK {r : Rat} {f : Root → Rat} (hf : dataOK f)
    {R : Readout} (hlev : levels r f R) : Swap R := by
  intro s
  if hs : s = zl then
    have hsw0 : sw zl = zl := rfl
    rw [hs, hsw0]
  else
    let q : Root := ⟨(decomp s).2, decomp_isRoot s hs⟩
    let n := (decomp s).1
    have heq : s = iterM n q.val := (decomp_iterM s hs).symm
    have hpar : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by
      if hmod : n % 2 = 0 then exact Or.inl (by omega)
      else exact Or.inr (by omega)
    rcases hpar with hev | hod
    · rw [heq, hev, sw_iterM_even]
      let qsw : Root := ⟨sw q.val, isRoot_sw q.property⟩
      change R (iterM (2 * (n / 2)) qsw.val) = R (iterM (2 * (n / 2)) q.val)
      rw [hlev.2 _ qsw, hlev.2 _ q, (hf.2 q qsw (signedPerm_sw q.val)).symm]
    · rw [heq, hod, sw_iterM_odd]
      let qnb : Root := ⟨negB q.val, isRoot_negB q.property⟩
      change R (iterM (2 * (n / 2) + 1) qnb.val) = R (iterM (2 * (n / 2) + 1) q.val)
      rw [hlev.2 _ qnb, hlev.2 _ q, (hf.2 q qnb (signedPerm_negB q.val)).symm]

theorem rat_mul_left_cancel {r x y : Rat} (hr : 0 < r) (h : r * x = r * y) : x = y := by
  apply ConstructiveRationalHost.le_antisymm
  · exact Q.le_of_mul_le_mul_left (by rw [h]; exact ConstructiveRationalHost.le_refl _) hr
  · exact Q.le_of_mul_le_mul_left (by rw [h]; exact ConstructiveRationalHost.le_refl _) hr

theorem mix_swap_negB {r : Rat} (hr : 0 < r) {R : Readout}
    (hm : Mix R (some r)) (hs : Swap R) (s : L) :
    R (negB s) = R s := by
  apply rat_mul_left_cancel hr
  have h1 : R (m (negB s)) = r * R (negB s) := hm (negB s)
  have h2 : R (m s) = r * R s := hm s
  rw [← h1, ← sw_m, hs (m s), h2]

theorem mix_swap_signedPerm {r : Rat} (hr : 0 < r) {R : Readout}
    (hm : Mix R (some r)) (hs : Swap R) {p q : L} (hpq : signedPerm p q) :
    R p = R q := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨q1, q2⟩
  have hnegA : ∀ x y : G, R (negG x, y) = R (x, y) := by
    intro x y
    calc R (negG x, y)
      _ = R (sw (negG x, y)) := (hs _).symm
      _ = R (negB (y, x)) := rfl
      _ = R (y, x) := mix_swap_negB hr hm hs (y, x)
      _ = R (x, y) := hs (x, y)
  have hnegB : ∀ x y : G, R (x, negG y) = R (x, y) := fun x y => mix_swap_negB hr hm hs (x, y)
  dsimp [signedPerm] at hpq
  rw [pm_iff_eq_or_negG, pm_iff_eq_or_negG, pm_iff_eq_or_negG, pm_iff_eq_or_negG] at hpq
  rcases hpq with (⟨rfl | rfl, rfl | rfl⟩) | (⟨rfl | rfl, rfl | rfl⟩)
  · rfl
  · exact (hnegB q1 b).symm
  · exact (hnegA a q2).symm
  · rw [hnegA, hnegB]
  · exact (hs (q2, q1)).symm
  · rw [hnegA]; exact hs (b, q2)
  · rw [hnegB]; exact hs (q1, a)
  · rw [hnegA, hnegB]; exact hs (b, a)

theorem orbit_class (R : Readout) (c : Scale) (hc : posScale c) :
    (OK R ∧ Mix R c ∧ Swap R) ↔
    (vanishes R ∨ ∃ (r : Rat) (f : Root → Rat),
      c = some r ∧ dataOK f ∧ levels r f R) := by
  constructor
  · rintro ⟨hok, hm, hsw⟩
    cases c with
    | none =>
      exact Or.inl (fun s => (hm s).1)
    | some r =>
      refine Or.inr ⟨r, fun p => R p.val, rfl, ⟨fun p => hok.2 p.val, ?_⟩, mix_gives_levels hok.1 hm⟩
      intro p q hpq
      exact mix_swap_signedPerm hc hm hsw hpq
  · rintro (hv | ⟨r, f, rfl, hf, hlev⟩)
    · exact vanishes_ok_mix_swap hv c
    · rcases levels_gives_ok_mix hc hf.1 hlev with ⟨hok, hm⟩
      exact ⟨hok, hm, levels_swap_of_dataOK hf hlev⟩

theorem free_data (r : Rat) (hr : 0 < r)
    (f : Root → Rat) (hf : dataOK f) :
    ∃ R : Readout, (OK R ∧ Mix R (some r) ∧ Swap R ∧ levels r f R) ∧
      (∀ T : Readout, levels r f T → T = R) := by
  let R := buildReadout r f
  have hlev := buildReadout_levels r f
  rcases levels_gives_ok_mix hr hf.1 hlev with ⟨hok, hm⟩
  have hsw := levels_swap_of_dataOK hf hlev
  exact ⟨R, ⟨hok, hm, hsw, hlev⟩, fun T hT => levels_unique hT hlev⟩

theorem possible_scales (c : Scale) (hc : posScale c) :
    (∃ R : Readout, OK R ∧ Mix R c ∧ Swap R ∧ ¬ vanishes R) ↔
    (∃ r : Rat, 0 < r ∧ c = some r) := by
  constructor
  · rintro ⟨R, _, hm, _, hnv⟩
    cases c with
    | none =>
      exfalso
      exact hnv (fun s => (hm s).1)
    | some r =>
      exact ⟨r, hc, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    let f : Root → Rat := fun _ => 1
    have hf : dataOK f := ⟨fun _ => by decide, fun _ _ _ => rfl⟩
    rcases free_data r hr f hf with ⟨R, ⟨hok, hm, hsw, hlev⟩, _⟩
    refine ⟨R, hok, hm, hsw, ?_⟩
    intro hv
    let p0 : Root := ⟨((1, 0), (0, 0)), by dsimp [isRoot, eqMod2]; intro h; have := h.1; omega⟩
    have h1 := hlev.2 0 p0
    dsimp [iterM, powQ, f] at h1
    rw [hv p0.val, Q.one_mul] at h1
    exact ConstructiveRationalHost.zero_ne_one h1

/-! ## Section 3: Lattice Polarization, Rational PSD & Squares, `(Par)` and `(Add)` -/

def nRat : Nat → Rat
  | 0 => 0
  | Nat.succ n => nRat n + 1

def zRat : Int → Rat
  | Int.ofNat n => nRat n
  | Int.negSucc n => -(nRat n + 1)

theorem nRat_eq_ofInt (n : Nat) : nRat n = Q.ofInt (Int.ofNat n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [nRat]
    rw [ih]
    exact (ConstructiveRationalHost.ofInt_add (Int.ofNat n) 1).symm

theorem zRat_eq_ofInt (z : Int) : zRat z = Q.ofInt z := by
  cases z with
  | ofNat n => exact nRat_eq_ofInt n
  | negSucc n =>
    dsimp [zRat]
    rw [nRat_eq_ofInt]
    have he : Int.negSucc n = -(Int.ofNat n + 1) := rfl
    rw [he, ConstructiveRationalHost.ofInt_neg, ConstructiveRationalHost.ofInt_add]
    rfl

theorem ofInt_sub (a b : Int) : Q.ofInt (a - b) = Q.ofInt a - Q.ofInt b := by
  apply Quotient.sound
  change RawRat.equiv _ _
  dsimp [RawRat.equiv, RawRat.sub, RawRat.ofInt]
  int_ring

theorem ofInt_mul (a b : Int) : Q.ofInt (a * b) = Q.ofInt a * Q.ofInt b := by
  apply Quotient.sound
  change RawRat.equiv _ _
  dsimp [RawRat.equiv, RawRat.mul, RawRat.ofInt]

theorem zRat_zero : zRat 0 = 0 := rfl
theorem zRat_one : zRat 1 = 1 := rfl
theorem zRat_add (a b : Int) : zRat (a + b) = zRat a + zRat b := by
  rw [zRat_eq_ofInt, zRat_eq_ofInt, zRat_eq_ofInt, ConstructiveRationalHost.ofInt_add]
theorem zRat_sub (a b : Int) : zRat (a - b) = zRat a - zRat b := by
  rw [zRat_eq_ofInt, zRat_eq_ofInt, zRat_eq_ofInt, ofInt_sub]
theorem zRat_neg (a : Int) : zRat (-a) = -zRat a := by
  rw [zRat_eq_ofInt, zRat_eq_ofInt, ConstructiveRationalHost.ofInt_neg]
theorem zRat_mul (a b : Int) : zRat (a * b) = zRat a * zRat b := by
  rw [zRat_eq_ofInt, zRat_eq_ofInt, zRat_eq_ofInt, ofInt_mul]

abbrev Vec4 := Fin 4 → Rat
abbrev Mat4 := Fin 4 → Fin 4 → Rat

def coords (s : L) (i : Fin 4) : Rat :=
  match i.val with
  | 0 => zRat s.1.1
  | 1 => zRat s.1.2
  | 2 => zRat s.2.1
  | _ => zRat s.2.2

def sum4 (v : Vec4) : Rat := v 0 + v 1 + v 2 + v 3
def lin4 (b v : Vec4) : Rat := sum4 (fun j => b j * v j)
def eval4 (A : Mat4) (v : Vec4) : Rat :=
  sum4 (fun i => sum4 (fun j => v i * A i j * v j))
def form4 (A : Mat4) (s : L) : Rat := eval4 A (coords s)
def sym4 (A : Mat4) : Prop := ∀ i j : Fin 4, A i j = A j i
def matOK (A : Mat4) : Prop := sym4 A ∧ ∀ v : Vec4, 0 ≤ eval4 A v

theorem coords_la (s t : L) (i : Fin 4) : coords (la s t) i = coords s i + coords t i := by
  rcases i with ⟨k, hk⟩
  match k with
  | 0 => dsimp [coords, la, ga]; exact zRat_add _ _
  | 1 => dsimp [coords, la, ga]; exact zRat_add _ _
  | 2 => dsimp [coords, la, ga]; exact zRat_add _ _
  | 3 => dsimp [coords, la, ga]; exact zRat_add _ _
  | n + 4 => omega

theorem coords_ls (s t : L) (i : Fin 4) : coords (ls s t) i = coords s i - coords t i := by
  rcases i with ⟨k, hk⟩
  match k with
  | 0 => dsimp [coords, ls, gs]; exact zRat_sub _ _
  | 1 => dsimp [coords, ls, gs]; exact zRat_sub _ _
  | 2 => dsimp [coords, ls, gs]; exact zRat_sub _ _
  | 3 => dsimp [coords, ls, gs]; exact zRat_sub _ _
  | n + 4 => omega

theorem sum4_add (u v : Vec4) : sum4 (fun i => u i + v i) = sum4 u + sum4 v := by
  dsimp [sum4]; rat_ring

theorem sum4_sub (u v : Vec4) : sum4 (fun i => u i - v i) = sum4 u - sum4 v := by
  dsimp [sum4]; rat_ring

theorem sum4_mul_const (c : Rat) (u : Vec4) : sum4 (fun i => c * u i) = c * sum4 u := by
  dsimp [sum4]; rat_ring

theorem sum4_const_mul (u : Vec4) (c : Rat) : sum4 (fun i => u i * c) = sum4 u * c := by
  dsimp [sum4]; rat_ring

theorem term_par (a u v x y : Rat) :
    (u + v) * a * (x + y) + (u - v) * a * (x - y) = 2 * (u * a * x) + 2 * (v * a * y) := by
  rat_ring

theorem form4_par (A : Mat4) : Par (form4 A) := by
  intro s t
  dsimp [form4, eval4]
  rw [← sum4_add]
  have hinner : ∀ i : Fin 4,
      sum4 (fun j => coords (la s t) i * A i j * coords (la s t) j) +
      sum4 (fun j => coords (ls s t) i * A i j * coords (ls s t) j) =
      2 * sum4 (fun j => coords s i * A i j * coords s j) +
      2 * sum4 (fun j => coords t i * A i j * coords t j) := by
    intro i
    rw [← sum4_add]
    have hpt : ∀ j : Fin 4,
        coords (la s t) i * A i j * coords (la s t) j +
        coords (ls s t) i * A i j * coords (ls s t) j =
        2 * (coords s i * A i j * coords s j) + 2 * (coords t i * A i j * coords t j) := by
      intro j
      rw [coords_la, coords_la, coords_ls, coords_ls]
      exact term_par (A i j) (coords s i) (coords t i) (coords s j) (coords t j)
    have hfun : (fun j => coords (la s t) i * A i j * coords (la s t) j +
        coords (ls s t) i * A i j * coords (ls s t) j) =
        (fun j => 2 * (coords s i * A i j * coords s j) + 2 * (coords t i * A i j * coords t j)) :=
      funext hpt
    rw [hfun, sum4_add, sum4_mul_const, sum4_mul_const]
  have hfun2 : (fun i =>
      sum4 (fun j => coords (la s t) i * A i j * coords (la s t) j) +
      sum4 (fun j => coords (ls s t) i * A i j * coords (ls s t) j)) =
      (fun i => 2 * sum4 (fun j => coords s i * A i j * coords s j) +
        2 * sum4 (fun j => coords t i * A i j * coords t j)) := funext hinner
  rw [hfun2, sum4_add, sum4_mul_const, sum4_mul_const]

def polarB (R : Readout) (x y : L) : Rat :=
  (R (la x y) - R (ls x y)) / 4

theorem two_pos_rat : (0 : Rat) < 2 := by decide
theorem four_pos_rat : (0 : Rat) < 4 := by decide
theorem two_ne_zero_rat : (2 : Rat) ≠ 0 := by decide
theorem four_ne_zero_rat : (4 : Rat) ≠ 0 := by decide

theorem par_zero {R : Readout} (hP : Par R) : R zl = 0 := by
  have h := hP zl zl
  have h1 : la zl zl = zl := rfl
  have h2 : ls zl zl = zl := rfl
  rw [h1, h2] at h
  apply Q.eq_of_sub_eq_zero
  apply rat_mul_left_cancel two_pos_rat
  have hlin : 2 * (R zl - 0) = (2 * R zl + 2 * R zl) - (R zl + R zl) := by rat_ring
  rw [hlin, ← h, Q.sub_self, Q.mul_zero]

theorem par_even {R : Readout} (hP : Par R) (t : L) : R (ls zl t) = R t := by
  have h := hP zl t
  have h1 : la zl t = t := by
    rcases t with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    dsimp [la, ga, zl, zg]; ext <;> dsimp <;> omega
  rw [h1, par_zero hP] at h
  apply Q.eq_of_sub_eq_zero
  have hlin : R (ls zl t) - R t = (R t + R (ls zl t)) - (2 * 0 + 2 * R t) := by rat_ring
  rw [hlin, h, Q.sub_self]

theorem ls_zl_ls (x y : L) : ls zl (ls x y) = ls y x := by
  rcases x with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  rcases y with ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩
  dsimp [ls, gs, zl, zg]; ext <;> dsimp
  · omega
  · omega
  · omega
  · omega

theorem par_ls_comm {R : Readout} (hP : Par R) (x y : L) : R (ls y x) = R (ls x y) := by
  rw [← ls_zl_ls x y, par_even hP]

theorem par_double {R : Readout} (hP : Par R) (x : L) : R (la x x) = 4 * R x := by
  have h := hP x x
  have h0 : ls x x = zl := by
    rcases x with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    dsimp [ls, gs, zl, zg]; ext <;> dsimp
    · omega
    · omega
    · omega
    · omega
  rw [h0, par_zero hP, Q.add_zero] at h
  have h4 : (2 : Rat) * R x + 2 * R x = 4 * R x := by
    have c4 : (4 : Rat) = 2 + 2 := rfl
    rw [c4, Q.add_mul]
  rw [h, h4]

theorem polarB_diag {R : Readout} (hP : Par R) (x : L) : polarB R x x = R x := by
  dsimp [polarB]
  have h0 : ls x x = zl := by
    rcases x with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    dsimp [ls, gs, zl, zg]; ext <;> dsimp
    · omega
    · omega
    · omega
    · omega
  rw [par_double hP x, h0, par_zero hP, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
  exact (Q.div_eq_iff four_ne_zero_rat).mpr (Q.mul_comm _ _)

theorem la_comm (x y : L) : la x y = la y x := by
  rcases x with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  rcases y with ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩
  dsimp [la, ga]; ext <;> dsimp
  · omega
  · omega
  · omega
  · omega

theorem polarB_symm {R : Readout} (hP : Par R) (x y : L) : polarB R x y = polarB R y x := by
  dsimp [polarB]
  rw [la_comm x y, par_ls_comm hP x y]

theorem polarB_zl_left {R : Readout} (hP : Par R) (y : L) : polarB R zl y = 0 := by
  dsimp [polarB]
  have h1 : la zl y = y := by
    rcases y with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    dsimp [la, ga, zl, zg]; ext <;> dsimp <;> omega
  rw [h1, par_even hP y, Q.sub_self, Q.zero_div]

theorem polarB_neg_left {R : Readout} (hP : Par R) (x y : L) :
    polarB R (ls zl x) y = - polarB R x y := by
  dsimp [polarB]
  have h1 : la (ls zl x) y = ls y x := by
    rcases x with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    rcases y with ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩
    dsimp [la, ls, ga, gs, zl, zg]; ext <;> dsimp
    · omega
    · omega
    · omega
    · omega
  have h2 : ls (ls zl x) y = ls zl (la x y) := by
    rcases x with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    rcases y with ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩
    dsimp [la, ls, ga, gs, zl, zg]; ext <;> dsimp
    · omega
    · omega
    · omega
    · omega
  rw [h1, h2, par_even hP (la x y), par_ls_comm hP x y, ← Q.neg_div]
  have hnum : R (ls x y) - R (la x y) = -(R (la x y) - R (ls x y)) := by rat_ring
  rw [hnum]

theorem polarB_mid {R : Readout} (hP : Par R) (x z y : L) :
    polarB R (la x z) y + polarB R (ls x z) y = 2 * polarB R x y := by
  have hp1 := hP (la x y) z
  have hp2 := hP (ls x y) z
  have e1 : la (la x y) z = la (la x z) y := by
    rcases x with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩; rcases y with ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩; rcases z with ⟨⟨e1, e2⟩, ⟨f1, f2⟩⟩
    dsimp [la, ga]; ext <;> dsimp <;> omega
  have e2 : ls (la x y) z = la (ls x z) y := by
    rcases x with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩; rcases y with ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩; rcases z with ⟨⟨e1, e2⟩, ⟨f1, f2⟩⟩
    dsimp [la, ls, ga, gs]; ext <;> dsimp <;> omega
  have e3 : la (ls x y) z = ls (la x z) y := by
    rcases x with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩; rcases y with ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩; rcases z with ⟨⟨e1, e2⟩, ⟨f1, f2⟩⟩
    dsimp [la, ls, ga, gs]; ext <;> dsimp <;> omega
  have e4 : ls (ls x y) z = ls (ls x z) y := by
    rcases x with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩; rcases y with ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩; rcases z with ⟨⟨e1, e2⟩, ⟨f1, f2⟩⟩
    dsimp [ls, gs]; ext <;> dsimp <;> omega
  rw [e1, e2] at hp1
  rw [e3, e4] at hp2
  dsimp [polarB]
  rw [Q.add_div]
  apply (Q.div_eq_iff four_ne_zero_rat).mpr
  have hrhs : 2 * ((R (la x y) - R (ls x y)) / 4) * 4 = 2 * (R (la x y) - R (ls x y)) := by
    calc 2 * ((R (la x y) - R (ls x y)) / 4) * 4
      _ = 2 * (((R (la x y) - R (ls x y)) / 4) * 4) := Q.mul_assoc _ _ _
      _ = 2 * (R (la x y) - R (ls x y)) := by rw [Q.div_mul_cancel four_ne_zero_rat]
  rw [hrhs]
  apply Q.eq_of_sub_eq_zero
  have hlin :
      ((R (la (la x z) y) - R (ls (la x z) y)) + (R (la (ls x z) y) - R (ls (ls x z) y))) -
      2 * (R (la x y) - R (ls x y)) =
      ((R (la (la x z) y) + R (la (ls x z) y)) - (2 * R (la x y) + 2 * R z)) -
      ((R (ls (la x z) y) + R (ls (ls x z) y)) - (2 * R (ls x y) + 2 * R z)) := by rat_ring
  rw [hlin, hp1, hp2]
  rat_ring

theorem polarB_add_left {R : Readout} (hP : Par R) (x z y : L) :
    polarB R (la x z) y = polarB R x y + polarB R z y := by
  have hm1 := polarB_mid hP x z y
  have hm2 := polarB_mid hP z x y
  rw [la_comm z x, ← ls_zl_ls x z, polarB_neg_left hP (ls x z) y] at hm2
  apply rat_mul_left_cancel two_pos_rat
  apply Q.eq_of_sub_eq_zero
  have hlin :
      2 * polarB R (la x z) y - 2 * (polarB R x y + polarB R z y) =
      ((polarB R (la x z) y + polarB R (ls x z) y) - 2 * polarB R x y) +
      ((polarB R (la x z) y + -polarB R (ls x z) y) - 2 * polarB R z y) := by rat_ring
  rw [hlin, hm1, hm2]
  rat_ring

def nScale : Nat → L → L
  | 0, _ => zl
  | n + 1, x => la (nScale n x) x

def zScale : Int → L → L
  | Int.ofNat n, x => nScale n x
  | Int.negSucc n, x => ls zl (nScale (n + 1) x)

theorem polarB_nScale_left {R : Readout} (hP : Par R) (n : Nat) (x y : L) :
    polarB R (nScale n x) y = nRat n * polarB R x y := by
  induction n with
  | zero =>
    dsimp [nScale, nRat]
    rw [polarB_zl_left hP, Q.zero_mul]
  | succ n ih =>
    dsimp [nScale, nRat]
    rw [polarB_add_left hP, ih]
    rat_ring

theorem polarB_zScale_left {R : Readout} (hP : Par R) (c : Int) (x y : L) :
    polarB R (zScale c x) y = zRat c * polarB R x y := by
  cases c with
  | ofNat n => exact polarB_nScale_left hP n x y
  | negSucc n =>
    dsimp [zScale, zRat]
    rw [polarB_neg_left hP, polarB_nScale_left hP (n + 1) x y]
    dsimp [nRat]
    rat_ring

theorem polarB_add_right {R : Readout} (hP : Par R) (x y z : L) :
    polarB R x (la y z) = polarB R x y + polarB R x z := by
  rw [polarB_symm hP x (la y z), polarB_add_left hP y z x, polarB_symm hP y x, polarB_symm hP z x]

theorem polarB_zScale_right {R : Readout} (hP : Par R) (c : Int) (x y : L) :
    polarB R x (zScale c y) = polarB R x y * zRat c := by
  rw [polarB_symm hP x (zScale c y), polarB_zScale_left hP c y x, polarB_symm hP y x, Q.mul_comm]

def basisL : Fin 4 → L
  | ⟨0, _⟩ => ((1, 0), (0, 0))
  | ⟨1, _⟩ => ((0, 1), (0, 0))
  | ⟨2, _⟩ => ((0, 0), (1, 0))
  | ⟨3, _⟩ => ((0, 0), (0, 1))

theorem nScale_basis0 (n : Nat) : nScale n (basisL 0) = ((Int.ofNat n, 0), (0, 0)) := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp [nScale]; rw [ih]; dsimp [la, ga, basisL]

theorem zScale_basis0 (c : Int) : zScale c (basisL 0) = ((c, 0), (0, 0)) := by
  cases c with
  | ofNat n => exact nScale_basis0 n
  | negSucc n =>
    dsimp [zScale]; rw [nScale_basis0 (n + 1)]; dsimp [ls, gs, zl, zg]
    ext <;> dsimp <;> omega

theorem nScale_basis1 (n : Nat) : nScale n (basisL 1) = ((0, Int.ofNat n), (0, 0)) := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp [nScale]; rw [ih]; dsimp [la, ga, basisL]

theorem zScale_basis1 (c : Int) : zScale c (basisL 1) = ((0, c), (0, 0)) := by
  cases c with
  | ofNat n => exact nScale_basis1 n
  | negSucc n =>
    dsimp [zScale]; rw [nScale_basis1 (n + 1)]; dsimp [ls, gs, zl, zg]
    ext <;> dsimp <;> omega

theorem nScale_basis2 (n : Nat) : nScale n (basisL 2) = ((0, 0), (Int.ofNat n, 0)) := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp [nScale]; rw [ih]; dsimp [la, ga, basisL]

theorem zScale_basis2 (c : Int) : zScale c (basisL 2) = ((0, 0), (c, 0)) := by
  cases c with
  | ofNat n => exact nScale_basis2 n
  | negSucc n =>
    dsimp [zScale]; rw [nScale_basis2 (n + 1)]; dsimp [ls, gs, zl, zg]
    ext <;> dsimp <;> omega

theorem nScale_basis3 (n : Nat) : nScale n (basisL 3) = ((0, 0), (0, Int.ofNat n)) := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp [nScale]; rw [ih]; dsimp [la, ga, basisL]

theorem zScale_basis3 (c : Int) : zScale c (basisL 3) = ((0, 0), (0, c)) := by
  cases c with
  | ofNat n => exact nScale_basis3 n
  | negSucc n =>
    dsimp [zScale]; rw [nScale_basis3 (n + 1)]; dsimp [ls, gs, zl, zg]
    ext <;> dsimp <;> omega

theorem state_basis_decomp (s : L) :
    s = la (la (la (zScale s.1.1 (basisL 0)) (zScale s.1.2 (basisL 1)))
               (zScale s.2.1 (basisL 2)))
           (zScale s.2.2 (basisL 3)) := by
  rw [zScale_basis0, zScale_basis1, zScale_basis2, zScale_basis3]
  rcases s with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  dsimp [la, ga]; ext <;> dsimp
  · omega
  · omega
  · omega
  · omega

theorem par_alone (R : Readout) :
    Par R ↔ ∃ A : Mat4, sym4 A ∧ R = form4 A := by
  constructor
  · intro hP
    let A : Mat4 := fun i j => polarB R (basisL i) (basisL j)
    have hsym : sym4 A := fun i j => polarB_symm hP (basisL i) (basisL j)
    refine ⟨A, hsym, ?_⟩
    funext s
    rw [← polarB_diag hP s]
    conv => lhs; rw [state_basis_decomp s]
    simp only [polarB_add_left hP, polarB_add_right hP, polarB_zScale_left hP, polarB_zScale_right hP]
    have c0 : coords s 0 = zRat s.1.1 := rfl
    have c1 : coords s 1 = zRat s.1.2 := rfl
    have c2 : coords s 2 = zRat s.2.1 := rfl
    have c3 : coords s 3 = zRat s.2.2 := rfl
    dsimp [form4, eval4, sum4, A]
    rw [c0, c1, c2, c3]
    simp only [Q.mul_assoc]
  · rintro ⟨A, _, rfl⟩
    exact form4_par A

theorem eval4_scale (A : Mat4) (d : Rat) (v : Vec4) :
    eval4 A (fun i => v i * d) = (d * d) * eval4 A v := by
  dsimp [eval4]
  have hrow : ∀ i : Fin 4,
      sum4 (fun j => (v i * d) * A i j * (v j * d)) =
      (d * d) * sum4 (fun j => v i * A i j * v j) := by
    intro i
    rw [← sum4_mul_const]
    apply congrArg sum4
    funext j
    rat_ring
  rw [funext hrow, sum4_mul_const]

theorem fin4_cases (P : Fin 4 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨n + 4, h⟩ => False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right h))

theorem mul_four_rat (y : Rat) : y * 4 = 2 * (2 * y) := by
  have c4 : (4 : Rat) = 2 * 2 := rfl
  rw [c4]
  rat_ring

theorem polarB_form4 (A : Mat4) (hsym : sym4 A) (i j : Fin 4) :
    polarB (form4 A) (basisL i) (basisL j) = A i j := by
  revert j
  refine fin4_cases (fun i => ∀ j : Fin 4, polarB (form4 A) (basisL i) (basisL j) = A i j) ?_ ?_ ?_ ?_ i <;>
    exact fin4_cases _
      (by dsimp [polarB, form4]; apply (Q.div_eq_iff four_ne_zero_rat).mpr;
          rw [funext (coords_la _ _), funext (coords_ls _ _)];
          dsimp [eval4, sum4, coords, basisL, zRat, nRat];
          rw [mul_four_rat]; try rw [hsym 1 0]; try rw [hsym 2 0]; try rw [hsym 3 0]; rat_ring)
      (by dsimp [polarB, form4]; apply (Q.div_eq_iff four_ne_zero_rat).mpr;
          rw [funext (coords_la _ _), funext (coords_ls _ _)];
          dsimp [eval4, sum4, coords, basisL, zRat, nRat];
          rw [mul_four_rat]; try rw [hsym 1 0]; try rw [hsym 2 1]; try rw [hsym 3 1]; rat_ring)
      (by dsimp [polarB, form4]; apply (Q.div_eq_iff four_ne_zero_rat).mpr;
          rw [funext (coords_la _ _), funext (coords_ls _ _)];
          dsimp [eval4, sum4, coords, basisL, zRat, nRat];
          rw [mul_four_rat]; try rw [hsym 2 0]; try rw [hsym 2 1]; try rw [hsym 3 2]; rat_ring)
      (by dsimp [polarB, form4]; apply (Q.div_eq_iff four_ne_zero_rat).mpr;
          rw [funext (coords_la _ _), funext (coords_ls _ _)];
          dsimp [eval4, sum4, coords, basisL, zRat, nRat];
          rw [mul_four_rat]; try rw [hsym 3 0]; try rw [hsym 3 1]; try rw [hsym 3 2]; rat_ring)

theorem mk_mul_ofInt_den (r : RawRat) : Q.mk r * zRat r.den = zRat r.num := by
  rw [zRat_eq_ofInt, zRat_eq_ofInt]
  apply Quotient.sound
  change RawRat.equiv _ _
  dsimp [RawRat.equiv, RawRat.mul, RawRat.ofInt]
  simp only [Int.mul_one, Int.one_mul]

theorem zRat_pos_of_pos {d : Int} (hd : 0 < d) : 0 < zRat d := by
  rw [zRat_eq_ofInt]
  change 0 * 1 < d * 1
  omega

theorem par_readout (R : Readout) :
    (OK R ∧ Par R) ↔
    ∃ A : Mat4, matOK A ∧ R = form4 A ∧
      (∀ B : Mat4, matOK B → R = form4 B → B = A) := by
  constructor
  · rintro ⟨hok, hP⟩
    rcases (par_alone R).mp hP with ⟨A, hsym, hrfl⟩
    have hpsd : ∀ v : Vec4, 0 ≤ eval4 A v := by
      intro v
      let q0 := v 0
      let q1 := v 1
      let q2 := v 2
      let q3 := v 3
      have hv : v = fun i => match i.val with | 0 => q0 | 1 => q1 | 2 => q2 | _ => q3 := by
        funext ⟨k, hk⟩
        match k with
        | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | n + 4 => omega
      rw [hv]
      induction q0 using Quotient.ind with
      | _ r0 =>
        induction q1 using Quotient.ind with
        | _ r1 =>
          induction q2 using Quotient.ind with
          | _ r2 =>
            induction q3 using Quotient.ind with
            | _ r3 =>
              let D : Int := r0.den * r1.den * r2.den * r3.den
              have hDpos : 0 < D :=
                Int.mul_pos (Int.mul_pos (Int.mul_pos r0.den_pos r1.den_pos) r2.den_pos) r3.den_pos
              let x0 : Int := r0.num * r1.den * r2.den * r3.den
              let x1 : Int := r1.num * r0.den * r2.den * r3.den
              let x2 : Int := r2.num * r0.den * r1.den * r3.den
              let x3 : Int := r3.num * r0.den * r1.den * r2.den
              let s : L := ((x0, x1), (x2, x3))
              let w : Vec4 := fun i => match i.val with
                | 0 => Q.mk r0 | 1 => Q.mk r1 | 2 => Q.mk r2 | _ => Q.mk r3
              have hcoords : coords s = fun i => w i * zRat D := by
                funext i
                refine fin4_cases (fun i => coords s i = w i * zRat D) ?_ ?_ ?_ ?_ i
                · change zRat x0 = Q.mk r0 * zRat D
                  dsimp only [x0, D]
                  rw [zRat_mul, zRat_mul, zRat_mul, zRat_mul, zRat_mul, zRat_mul, ← mk_mul_ofInt_den r0]
                  rat_ring
                · change zRat x1 = Q.mk r1 * zRat D
                  dsimp only [x1, D]
                  rw [zRat_mul, zRat_mul, zRat_mul, zRat_mul, zRat_mul, zRat_mul, ← mk_mul_ofInt_den r1]
                  rat_ring
                · change zRat x2 = Q.mk r2 * zRat D
                  dsimp only [x2, D]
                  rw [zRat_mul, zRat_mul, zRat_mul, zRat_mul, zRat_mul, zRat_mul, ← mk_mul_ofInt_den r2]
                  rat_ring
                · change zRat x3 = Q.mk r3 * zRat D
                  dsimp only [x3, D]
                  rw [zRat_mul, zRat_mul, zRat_mul, zRat_mul, zRat_mul, zRat_mul, ← mk_mul_ofInt_den r3]
                  rat_ring
              have hRs : 0 ≤ form4 A s := by rw [← hrfl]; exact hok.2 s
              dsimp [form4] at hRs
              rw [hcoords, eval4_scale A (zRat D) w] at hRs
              have hD2pos : 0 < zRat D * zRat D :=
                Q.mul_pos (zRat_pos_of_pos hDpos) (zRat_pos_of_pos hDpos)
              apply Q.le_of_mul_le_mul_left _ hD2pos
              rw [Q.mul_zero]
              exact hRs
    refine ⟨A, ⟨hsym, hpsd⟩, hrfl, ?_⟩
    intro B hB hRB
    funext i j
    rw [← polarB_form4 B hB.1 i j, ← polarB_form4 A hsym i j, ← hRB, ← hrfl]
  · rintro ⟨A, ⟨hsym, hpsd⟩, rfl, _⟩
    refine ⟨⟨?_, fun s => hpsd (coords s)⟩, form4_par A⟩
    dsimp [form4, eval4, sum4, coords, zl, zg, zRat, nRat]
    rat_ring

def unitVec (k : Fin 4) : Vec4 := fun m => if m = k then 1 else 0

theorem eval4_unitVec (A : Mat4) (k : Fin 4) : eval4 A (unitVec k) = A k k := by
  refine fin4_cases (fun k => eval4 A (unitVec k) = A k k) ?_ ?_ ?_ ?_ k <;>
    (dsimp [eval4, sum4, unitVec]; rat_ring)

def vec2 (k j : Fin 4) (t : Rat) : Vec4 :=
  fun m => if m = k then t else if m = j then 1 else 0

theorem eval4_vec2 (A : Mat4) (hsym : sym4 A) (k j : Fin 4) (hjk : j ≠ k) (t : Rat) :
    eval4 A (vec2 k j t) = t * A k k * t + 2 * t * A k j + A j j := by
  revert j hjk
  refine fin4_cases (fun k => ∀ j : Fin 4, j ≠ k →
      eval4 A (vec2 k j t) = t * A k k * t + 2 * t * A k j + A j j) ?_ ?_ ?_ ?_ k
  · intro j
    refine fin4_cases (fun j => j ≠ 0 → eval4 A (vec2 0 j t) = t * A 0 0 * t + 2 * t * A 0 j + A j j) ?_ ?_ ?_ ?_ j
    · intro hjk; exfalso; exact hjk rfl
    · intro _; dsimp [eval4, sum4, vec2]; rw [hsym 1 0]; rat_ring
    · intro _; dsimp [eval4, sum4, vec2]; rw [hsym 2 0]; rat_ring
    · intro _; dsimp [eval4, sum4, vec2]; rw [hsym 3 0]; rat_ring
  · intro j
    refine fin4_cases (fun j => j ≠ 1 → eval4 A (vec2 1 j t) = t * A 1 1 * t + 2 * t * A 1 j + A j j) ?_ ?_ ?_ ?_ j
    · intro _; dsimp [eval4, sum4, vec2]; rw [hsym 0 1]; rat_ring
    · intro hjk; exfalso; exact hjk rfl
    · intro _; dsimp [eval4, sum4, vec2]; rw [hsym 2 1]; rat_ring
    · intro _; dsimp [eval4, sum4, vec2]; rw [hsym 3 1]; rat_ring
  · intro j
    refine fin4_cases (fun j => j ≠ 2 → eval4 A (vec2 2 j t) = t * A 2 2 * t + 2 * t * A 2 j + A j j) ?_ ?_ ?_ ?_ j
    · intro _; dsimp [eval4, sum4, vec2]; rw [hsym 0 2]; rat_ring
    · intro _; dsimp [eval4, sum4, vec2]; rw [hsym 1 2]; rat_ring
    · intro hjk; exfalso; exact hjk rfl
    · intro _; dsimp [eval4, sum4, vec2]; rw [hsym 3 2]; rat_ring
  · intro j
    refine fin4_cases (fun j => j ≠ 3 → eval4 A (vec2 3 j t) = t * A 3 3 * t + 2 * t * A 3 j + A j j) ?_ ?_ ?_ ?_ j
    · intro _; dsimp [eval4, sum4, vec2]; rw [hsym 0 3]; rat_ring
    · intro _; dsimp [eval4, sum4, vec2]; rw [hsym 1 3]; rat_ring
    · intro _; dsimp [eval4, sum4, vec2]; rw [hsym 2 3]; rat_ring
    · intro hjk; exfalso; exact hjk rfl

theorem matOK_zero_diag_kills_row {A : Mat4} (hA : matOK A) {k : Fin 4}
    (hk0 : A k k = 0) (j : Fin 4) : A k j = 0 := by
  if hjk : j = k then
    rw [hjk, hk0]
  else
    if hkj : A k j = 0 then
      exact hkj
    else
      exfalso
      have h2nz : 2 * A k j ≠ 0 := Q.mul_ne_zero two_ne_zero_rat hkj
      let t : Rat := -(A j j + 1) / (2 * A k j)
      have hge := hA.2 (vec2 k j t)
      rw [eval4_vec2 A hA.1 k j hjk t, hk0] at hge
      have hsimp : t * 0 * t + 2 * t * A k j + A j j = -1 := by
        have hmul : 2 * t * A k j = -(A j j + 1) := by
          calc 2 * t * A k j
            _ = t * (2 * A k j) := by rat_ring
            _ = -(A j j + 1) := Q.div_mul_cancel h2nz
        have hz : t * 0 * t = 0 := by rat_ring
        rw [hz, hmul]
        rat_ring
      rw [hsimp] at hge
      have hnot : ¬ ((0 : Rat) ≤ -1) := by decide
      exact hnot hge

def peelWeight (k : Fin 4) (A : Mat4) : Rat := A k k

def peelRow (k : Fin 4) (A : Mat4) : Vec4 :=
  if A k k = 0 then fun _ => 0 else fun j => A k j / A k k

def peelMat (k : Fin 4) (A : Mat4) : Mat4 :=
  if A k k = 0 then A else fun i j => A i j - A i k * A k j / A k k

theorem eval4_peel (k : Fin 4) {A : Mat4} (hsym : sym4 A) (v : Vec4) :
    eval4 A v = peelWeight k A * lin4 (peelRow k A) v * lin4 (peelRow k A) v +
      eval4 (peelMat k A) v := by
  dsimp [peelWeight, peelRow, peelMat]
  if hk0 : A k k = 0 then
    rw [if_pos hk0, if_pos hk0, hk0]
    rat_ring
  else
    rw [if_neg hk0, if_neg hk0]
    let d := A k k
    let S := sum4 (fun j => A k j * v j)
    have hd : d * d⁻¹ = 1 := Q.mul_inv_cancel d hk0
    have hL : lin4 (fun j => A k j / d) v = S * d⁻¹ := by
      dsimp [lin4, S]
      rw [← sum4_const_mul]
      apply congrArg sum4
      funext j
      rw [Q.div_def]
      rat_ring
    have hdL : d * lin4 (fun j => A k j / d) v * lin4 (fun j => A k j / d) v =
        sum4 (fun i => sum4 (fun j => v i * (A i k * A k j / d) * v j)) := by
      rw [hL]
      have hc : d * (S * d⁻¹) = S := by
        calc d * (S * d⁻¹)
          _ = (d * d⁻¹) * S := by rat_ring
          _ = 1 * S := by rw [hd]
          _ = S := Q.one_mul _
      rw [hc]
      have hrow : ∀ i : Fin 4,
          (A k i * v i) * (S * d⁻¹) =
          sum4 (fun j => v i * (A i k * A k j / d) * v j) := by
        intro i
        dsimp [S]
        rw [← sum4_const_mul, ← sum4_mul_const]
        apply congrArg sum4
        funext j
        rw [hsym i k, Q.div_def]
        rat_ring
      have houter : S * (S * d⁻¹) = sum4 (fun i => (A k i * v i) * (S * d⁻¹)) :=
        (sum4_const_mul (fun i => A k i * v i) (S * d⁻¹)).symm
      rw [houter, funext hrow]
    have hmat : eval4 (fun i j => A i j - A i k * A k j / d) v =
        eval4 A v - sum4 (fun i => sum4 (fun j => v i * (A i k * A k j / d) * v j)) := by
      dsimp [eval4]
      rw [← sum4_sub]
      apply congrArg sum4
      funext i
      rw [← sum4_sub]
      apply congrArg sum4
      funext j
      rat_ring
    change eval4 A v = d * lin4 (fun j => A k j / d) v * lin4 (fun j => A k j / d) v +
      eval4 (fun i j => A i j - A i k * A k j / d) v
    rw [hdL, hmat]
    rat_ring

theorem peelMat_sym (k : Fin 4) {A : Mat4} (hsym : sym4 A) : sym4 (peelMat k A) := by
  intro i j
  dsimp [peelMat]
  if hk0 : A k k = 0 then
    rw [if_pos hk0]
    exact hsym i j
  else
    rw [if_neg hk0]
    rw [hsym i j, hsym i k, hsym k j, Q.div_def, Q.div_def]
    rat_ring

theorem peelMat_zero_at (k : Fin 4) {A : Mat4} (hA : matOK A) (j : Fin 4) :
    peelMat k A k j = 0 ∧ peelMat k A j k = 0 := by
  have h1 : peelMat k A k j = 0 := by
    dsimp [peelMat]
    if hk0 : A k k = 0 then
      rw [if_pos hk0]
      exact matOK_zero_diag_kills_row hA hk0 j
    else
      rw [if_neg hk0]
      have hc : A k k * A k j / A k k = A k j :=
        (Q.div_eq_iff hk0).mpr (Q.mul_comm (A k k) (A k j))
      rw [hc, Q.sub_self]
  refine ⟨h1, ?_⟩
  rw [peelMat_sym k hA.1 j k]
  exact h1

theorem peelMat_preserves_zero (k m : Fin 4) {A : Mat4}
    (hm : ∀ j : Fin 4, A m j = 0 ∧ A j m = 0) (j : Fin 4) :
    peelMat k A m j = 0 ∧ peelMat k A j m = 0 := by
  dsimp [peelMat]
  if hk0 : A k k = 0 then
    rw [if_pos hk0]
    exact hm j
  else
    rw [if_neg hk0]
    refine ⟨?_, ?_⟩
    · rw [(hm j).1, (hm k).1, Q.div_def]
      rat_ring
    · rw [(hm j).2, (hm k).2, Q.div_def]
      rat_ring

theorem eval4_update_zero_row {B : Mat4} {k : Fin 4}
    (hk : ∀ j : Fin 4, B k j = 0 ∧ B j k = 0) (v : Vec4) (val : Rat) :
    eval4 B (fun m => if m = k then val else v m) = eval4 B v := by
  dsimp [eval4]
  apply congrArg sum4
  funext i
  apply congrArg sum4
  funext j
  if hik : i = k then
    rw [hik, if_pos rfl, (hk j).1]
    rat_ring
  else
    rw [if_neg hik]
    if hjk : j = k then
      rw [hjk, if_pos rfl, (hk i).2]
      rat_ring
    else
      rw [if_neg hjk]

theorem lin4_cancel_at (k : Fin 4) {r : Vec4} (hrk : r k = 1) (v : Vec4) :
    lin4 r (fun m => if m = k then v k - lin4 r v else v m) = 0 := by
  revert hrk
  refine fin4_cases (fun k => r k = 1 →
      lin4 r (fun m => if m = k then v k - lin4 r v else v m) = 0) ?_ ?_ ?_ ?_ k <;>
    (intro hrk; dsimp [lin4, sum4]; rw [hrk]; rat_ring)

theorem peelMat_matOK (k : Fin 4) {A : Mat4} (hA : matOK A) : matOK (peelMat k A) := by
  refine ⟨peelMat_sym k hA.1, ?_⟩
  intro v
  if hk0 : A k k = 0 then
    dsimp [peelMat]
    rw [if_pos hk0]
    exact hA.2 v
  else
    let r := peelRow k A
    have hrk : r k = 1 := by
      dsimp [r, peelRow]
      rw [if_neg hk0]
      exact Q.div_self hk0
    let v' : Vec4 := fun m => if m = k then v k - lin4 r v else v m
    have hL0 : lin4 r v' = 0 := lin4_cancel_at k hrk v
    have hev : eval4 (peelMat k A) v' = eval4 (peelMat k A) v :=
      eval4_update_zero_row (peelMat_zero_at k hA) v (v k - lin4 r v)
    have hp := eval4_peel k hA.1 v'
    change eval4 A v' = peelWeight k A * lin4 r v' * lin4 r v' + eval4 (peelMat k A) v' at hp
    rw [hL0, hev] at hp
    have hsimp : peelWeight k A * 0 * 0 + eval4 (peelMat k A) v = eval4 (peelMat k A) v := by rat_ring
    rw [hsimp] at hp
    rw [← hp]
    exact hA.2 v'

theorem rational_squares (A : Mat4) (hA : matOK A) :
    ∃ (d : Vec4) (B : Mat4), (∀ i : Fin 4, 0 ≤ d i) ∧
      (∀ v : Vec4, eval4 A v =
        sum4 (fun i => d i * lin4 (B i) v * lin4 (B i) v)) := by
  let A0 := A
  let A1 := peelMat 0 A0
  let A2 := peelMat 1 A1
  let A3 := peelMat 2 A2
  let A4 := peelMat 3 A3
  have hA1 : matOK A1 := peelMat_matOK 0 hA
  have hA2 : matOK A2 := peelMat_matOK 1 hA1
  have hA3 : matOK A3 := peelMat_matOK 2 hA2
  have hz0_1 := peelMat_zero_at 0 hA
  have hz0_2 := peelMat_preserves_zero 1 0 hz0_1
  have hz0_3 := peelMat_preserves_zero 2 0 hz0_2
  have hz0_4 := peelMat_preserves_zero 3 0 hz0_3
  have hz1_2 := peelMat_zero_at 1 hA1
  have hz1_3 := peelMat_preserves_zero 2 1 hz1_2
  have hz1_4 := peelMat_preserves_zero 3 1 hz1_3
  have hz2_3 := peelMat_zero_at 2 hA2
  have hz2_4 := peelMat_preserves_zero 3 2 hz2_3
  have hz3_4 := peelMat_zero_at 3 hA3
  have hA4_zero : ∀ i j : Fin 4, A4 i j = 0 := by
    intro i j
    refine fin4_cases (fun i => A4 i j = 0) ?_ ?_ ?_ ?_ i
    · exact (hz0_4 j).1
    · exact (hz1_4 j).1
    · exact (hz2_4 j).1
    · exact (hz3_4 j).1
  let d : Vec4 := fun i => match i.val with
    | 0 => peelWeight 0 A0
    | 1 => peelWeight 1 A1
    | 2 => peelWeight 2 A2
    | _ => peelWeight 3 A3
  let B : Mat4 := fun i => match i.val with
    | 0 => peelRow 0 A0
    | 1 => peelRow 1 A1
    | 2 => peelRow 2 A2
    | _ => peelRow 3 A3
  refine ⟨d, B, ?_, ?_⟩
  · intro i
    refine fin4_cases (fun i => 0 ≤ d i) ?_ ?_ ?_ ?_ i
    · dsimp [d, peelWeight]; rw [← eval4_unitVec A0 0]; exact hA.2 _
    · dsimp [d, peelWeight]; rw [← eval4_unitVec A1 1]; exact hA1.2 _
    · dsimp [d, peelWeight]; rw [← eval4_unitVec A2 2]; exact hA2.2 _
    · dsimp [d, peelWeight]; rw [← eval4_unitVec A3 3]; exact hA3.2 _
  · intro v
    have p0 := eval4_peel 0 hA.1 v
    have p1 := eval4_peel 1 hA1.1 v
    have p2 := eval4_peel 2 hA2.1 v
    have p3 := eval4_peel 3 hA3.1 v
    have p4 : eval4 A4 v = 0 := by
      dsimp [eval4, sum4]
      simp only [hA4_zero]
      rat_ring
    change eval4 A0 v = _ at p0
    change eval4 A1 v = _ at p1
    change eval4 A2 v = _ at p2
    change eval4 A3 v = _ at p3
    rw [p0, p1, p2, p3, p4]
    dsimp [sum4, d, B, A0]
    rat_ring

def psd2 (d e f : Rat) : Prop := 0 ≤ d ∧ 0 ≤ f ∧ e * e ≤ d * f
def binQ (d e f : Rat) (a : G) : Rat :=
  let x := zRat a.1
  let y := zRat a.2
  d * x * x + 2 * e * x * y + f * y * y

def axisSum (d e f : Rat) (s : L) : Rat :=
  binQ d e f s.1 + binQ d e f s.2

def listed (R : Readout) (c : Scale) : Prop :=
  vanishes R ∨ (c = some (2 : Rat) ∧
    ∃ d e f : Rat, psd2 d e f ∧ R = axisSum d e f)

theorem sq_nonneg_rat (x : Rat) : 0 ≤ x * x := by
  rcases ConstructiveRationalHost.le_total 0 x with hx | hx
  · exact Q.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by
      rw [Q.le_iff_sub_nonneg] at hx
      have h0 : 0 - x = -x := by rat_ring
      rw [h0] at hx
      exact hx
    have hp := Q.mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := by rat_ring
    rw [heq] at hp
    exact hp

theorem binQ_nonneg {d e f : Rat} (h : psd2 d e f) (a : G) : 0 ≤ binQ d e f a := by
  rcases h with ⟨hd, hf, hef⟩
  dsimp [binQ]
  let x := zRat a.1
  let y := zRat a.2
  if hd0 : d = 0 then
    have he2 : e * e ≤ 0 := by rw [hd0, Q.zero_mul] at hef; exact hef
    have he0 : e = 0 := by
      have hsq := ConstructiveRationalHost.le_antisymm he2 (sq_nonneg_rat e)
      rcases Q.mul_eq_zero.mp hsq with h1 | h1 <;> exact h1
    rw [hd0, he0]
    have hsimp : 0 * x * x + 2 * 0 * x * y + f * y * y = f * (y * y) := by rat_ring
    rw [hsimp]
    exact Q.mul_nonneg hf (sq_nonneg_rat y)
  else
    have hdpos : 0 < d := Q.pos_of_nonneg_of_ne_zero hd hd0
    apply Q.le_of_mul_le_mul_left _ hdpos
    rw [Q.mul_zero]
    have hid : d * (d * x * x + 2 * e * x * y + f * y * y) =
        (d * x + e * y) * (d * x + e * y) + (d * f - e * e) * (y * y) := by rat_ring
    rw [hid]
    have hdf : 0 ≤ d * f - e * e := (Q.le_iff_sub_nonneg (e * e) (d * f)).mp hef
    exact Q.add_nonneg (sq_nonneg_rat _) (Q.mul_nonneg hdf (sq_nonneg_rat y))

theorem rat_parseval_pair (x u : Rat) :
    (x + u) * (x + u) + (x - u) * (x - u) = 2 * (x * x + u * u) := by
  rat_ring

theorem rat_parseval_cross (x y u v : Rat) :
    2 * (x + u) * (y + v) + 2 * (x - u) * (y - v) = 2 * (2 * x * y + 2 * u * v) := by
  rat_ring

theorem add3_rearrange (a1 b1 c1 a2 b2 c2 : Rat) :
    (a1 + b1 + c1) + (a2 + b2 + c2) = (a1 + a2) + (b1 + b2) + (c1 + c2) := by
  rat_ring

theorem binQ_diag_par (d x1 x2 : Rat) :
    d * (x1 + x2) * (x1 + x2) + d * (x1 - x2) * (x1 - x2) =
    2 * (d * x1 * x1) + 2 * (d * x2 * x2) := by
  have h1 : d * (x1 + x2) * (x1 + x2) + d * (x1 - x2) * (x1 - x2) =
      d * ((x1 + x2) * (x1 + x2) + (x1 - x2) * (x1 - x2)) := by rat_ring
  rw [h1, rat_parseval_pair]
  rat_ring

theorem binQ_cross_par (e x1 y1 x2 y2 : Rat) :
    2 * e * (x1 + x2) * (y1 + y2) + 2 * e * (x1 - x2) * (y1 - y2) =
    2 * (2 * e * x1 * y1) + 2 * (2 * e * x2 * y2) := by
  have h1 : 2 * e * (x1 + x2) * (y1 + y2) + 2 * e * (x1 - x2) * (y1 - y2) =
      e * (2 * (x1 + x2) * (y1 + y2) + 2 * (x1 - x2) * (y1 - y2)) := by rat_ring
  rw [h1, rat_parseval_cross]
  rat_ring

theorem binQ_par (d e f : Rat) (a b : G) :
    binQ d e f (ga a b) + binQ d e f (gs a b) = 2 * binQ d e f a + 2 * binQ d e f b := by
  dsimp [binQ, ga, gs]
  simp only [zRat_add, zRat_sub]
  rw [add3_rearrange, binQ_diag_par, binQ_cross_par, binQ_diag_par]
  have h2 (u1 v1 w1 u2 v2 w2 : Rat) :
      (2 * u1 + 2 * u2) + (2 * v1 + 2 * v2) + (2 * w1 + 2 * w2) =
      2 * (u1 + v1 + w1) + 2 * (u2 + v2 + w2) := by rat_ring
  exact h2 _ _ _ _ _ _

theorem binQ_zg (d e f : Rat) : binQ d e f zg = 0 := by
  dsimp [binQ, zg, zRat, nRat]
  rat_ring

theorem axisSum_laws {d e f : Rat} (h : psd2 d e f) :
    OK (axisSum d e f) ∧ Mix (axisSum d e f) (some 2) ∧
    Swap (axisSum d e f) ∧ Par (axisSum d e f) ∧ AddAxes (axisSum d e f) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · dsimp [axisSum, zl]; rw [binQ_zg, Q.add_zero]
  · intro s; exact Q.add_nonneg (binQ_nonneg h s.1) (binQ_nonneg h s.2)
  · intro s
    dsimp [scales, axisSum, m]
    rw [binQ_par d e f s.1 s.2]
    rat_ring
  · intro s
    dsimp [axisSum, sw]
    exact Q.add_comm _ _
  · intro s t
    dsimp [axisSum, la, ls]
    have h1 := binQ_par d e f s.1 t.1
    have h2 := binQ_par d e f s.2 t.2
    calc (binQ d e f (ga s.1 t.1) + binQ d e f (ga s.2 t.2)) +
         (binQ d e f (gs s.1 t.1) + binQ d e f (gs s.2 t.2))
      _ = (binQ d e f (ga s.1 t.1) + binQ d e f (gs s.1 t.1)) +
          (binQ d e f (ga s.2 t.2) + binQ d e f (gs s.2 t.2)) := by rat_ring
      _ = (2 * binQ d e f s.1 + 2 * binQ d e f t.1) +
          (2 * binQ d e f s.2 + 2 * binQ d e f t.2) := by rw [h1, h2]
      _ = 2 * (binQ d e f s.1 + binQ d e f s.2) +
          2 * (binQ d e f t.1 + binQ d e f t.2) := by rat_ring
  · intro a b
    have hla : la (a, zg) (zg, b) = (a, b) := by
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      dsimp [la, ga, zg]; ext <;> dsimp <;> omega
    rw [hla]
    dsimp [axisSum]
    rw [binQ_zg]
    rat_ring

theorem psd2_of_matOK {A : Mat4} (hA : matOK A) : psd2 (A 0 0) (A 0 1) (A 1 1) := by
  have hd : 0 ≤ A 0 0 := by rw [← eval4_unitVec A 0]; exact hA.2 _
  have hf : 0 ≤ A 1 1 := by rw [← eval4_unitVec A 1]; exact hA.2 _
  refine ⟨hd, hf, ?_⟩
  if hd0 : A 0 0 = 0 then
    have he0 : A 0 1 = 0 := matOK_zero_diag_kills_row hA hd0 1
    rw [hd0, he0, Q.zero_mul, Q.zero_mul]
    exact ConstructiveRationalHost.le_refl 0
  else
    have hdpos : 0 < A 0 0 := Q.pos_of_nonneg_of_ne_zero hd hd0
    let v : Vec4 := fun m => match m.val with
      | 0 => -(A 0 1)
      | 1 => A 0 0
      | _ => 0
    have hv : 0 ≤ eval4 A v := hA.2 v
    have hev : eval4 A v = A 0 0 * (A 0 0 * A 1 1 - A 0 1 * A 0 1) := by
      dsimp [eval4, sum4, v]
      rw [hA.1 1 0]
      rat_ring
    rw [hev] at hv
    have hsub : 0 ≤ A 0 0 * A 1 1 - A 0 1 * A 0 1 :=
      Q.le_of_mul_le_mul_left (by rw [Q.mul_zero]; exact hv) hdpos
    exact (Q.le_iff_sub_nonneg _ _).mpr hsub

theorem mix_swap_par (R : Readout) (c : Scale) (hc : posScale c) :
    (OK R ∧ Mix R c ∧ Swap R ∧ Par R) ↔ listed R c := by
  constructor
  · rintro ⟨hok, hm, hsw, hP⟩
    cases c with
    | none =>
      exact Or.inl (fun s => (hm s).1)
    | some r =>
      if hr2 : r = 2 then
        subst hr2
        rcases (par_readout R).mp ⟨hok, hP⟩ with ⟨A, hA, hrfl⟩
        rcases hrfl with ⟨hRA, _⟩
        have hnegB : ∀ a b : G, R (a, negG b) = R (a, b) := fun a b =>
          mix_swap_negB hc hm hsw (a, b)
        have hadd : ∀ a b : G, R (a, b) = R (a, zg) + R (b, zg) := by
          intro a b
          have hp := hP (a, zg) (zg, b)
          have hla : la (a, zg) (zg, b) = (a, b) := by
            rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
            dsimp [la, ga, zg]; ext <;> dsimp <;> omega
          have hls : ls (a, zg) (zg, b) = (a, negG b) := by
            rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
            dsimp [ls, gs, negG, zg]; ext <;> dsimp <;> omega
          rw [hla, hls, hnegB a b, ← hsw (zg, b)] at hp
          apply rat_mul_left_cancel two_pos_rat
          have h2L : R (a, b) + R (a, b) = 2 * R (a, b) := (Q.two_mul _).symm
          have h2R : 2 * R (a, zg) + 2 * R (b, zg) = 2 * (R (a, zg) + R (b, zg)) := by rat_ring
          rw [← h2L, ← h2R]
          exact hp
        have hax : ∀ a : G, R (a, zg) = binQ (A 0 0) (A 0 1) (A 1 1) a := by
          intro a
          rw [hRA]
          have c0 : coords (a, zg) 0 = zRat a.1 := rfl
          have c1 : coords (a, zg) 1 = zRat a.2 := rfl
          have c2 : coords (a, zg) 2 = 0 := rfl
          have c3 : coords (a, zg) 3 = 0 := rfl
          dsimp [form4, eval4, sum4, binQ]
          rw [c0, c1, c2, c3, hA.1 1 0]
          rat_ring
        refine Or.inr ⟨rfl, A 0 0, A 0 1, A 1 1, psd2_of_matOK hA, ?_⟩
        funext ⟨a, b⟩
        rw [hadd a b, hax a, hax b]
        rfl
      else
        apply Or.inl
        intro s
        have hm1 : R (m s) = r * R s := hm s
        have hm2 : R (m (m s)) = r * R (m s) := hm (m s)
        rw [m_sq, par_double hP s, hm1] at hm2
        have hzero : (r - 2) * (r + 2) * R s = 0 := by
          apply Q.eq_of_sub_eq_zero
          have hlin : (r - 2) * (r + 2) * R s - 0 = r * (r * R s) - 4 * R s := by
            have c4 : (4 : Rat) = 2 * 2 := rfl
            rw [c4]; rat_ring
          rw [hlin, ← hm2, Q.sub_self]
        have hrsub : r - 2 ≠ 0 := fun h => hr2 (Q.eq_of_sub_eq_zero h)
        have hradd_pos : 0 < r + 2 := by
          have h1 : 0 < r := hc
          induction r using Quotient.ind with
          | _ rr =>
            change 0 * rr.den < rr.num * 1 at h1
            change 0 * (rr.den * 1) < (rr.num * 1 + 2 * rr.den) * 1
            have hd := rr.den_pos
            omega
        have hradd : r + 2 ≠ 0 := Q.ne_of_gt hradd_pos
        have hprod : (r - 2) * (r + 2) ≠ 0 := Q.mul_ne_zero hrsub hradd
        rcases Q.mul_eq_zero.mp hzero with hbad | hRs
        · exfalso; exact hprod hbad
        · exact hRs
  · rintro (hv | ⟨rfl, d, e, f, hpsd, rfl⟩)
    · rcases vanishes_ok_mix_swap hv c with ⟨hok, hm, hsw⟩
      refine ⟨hok, hm, hsw, ?_⟩
      intro s t
      rw [hv (la s t), hv (ls s t), hv s, hv t]
      rat_ring
    · rcases axisSum_laws hpsd with ⟨hok, hm, hsw, hP, _⟩
      exact ⟨hok, hm, hsw, hP⟩

theorem listed_separable {R : Readout} {c : Scale} (hl : listed R c) : Sep R := by
  rcases hl with hv | ⟨_, d, e, f, _, rfl⟩
  · exact ⟨fun _ => 0, fun _ => 0, fun a b => by rw [hv (a, b), Q.add_zero]⟩
  · exact ⟨binQ d e f, binQ d e f, fun _ _ => rfl⟩

theorem mix_swap_par_separable (R : Readout) (c : Scale) (hc : posScale c)
    (hR : OK R) (hm : Mix R c) (hs : Swap R) (hp : Par R) :
    Sep R :=
  listed_separable ((mix_swap_par R c hc).mp ⟨hR, hm, hs, hp⟩)

theorem la_axes (a b : G) : la (a, zg) (zg, b) = (a, b) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  dsimp [la, ga, zg]; ext <;> dsimp <;> omega

theorem add_iff_separable (R : Readout) (h0 : R zl = 0) :
    AddAxes R ↔ Sep R := by
  constructor
  · intro h
    refine ⟨fun a => R (a, zg), fun b => R (zg, b), ?_⟩
    intro a b
    have ha := h a b
    rw [la_axes] at ha
    exact ha
  · rintro ⟨u, v, huv⟩
    intro a b
    rw [la_axes, huv a b, huv a zg, huv zg b]
    have hz : u zg + v zg = 0 := by
      have h := huv zg zg
      change R zl = u zg + v zg at h
      rw [h0] at h
      exact h.symm
    apply Q.eq_of_sub_eq_zero
    have hlin : u a + v b - ((u a + v zg) + (u zg + v b)) = -(u zg + v zg) := by rat_ring
    rw [hlin, hz, Q.neg_zero]

theorem nonneg_sum_eq_zero {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) :
    x = 0 ∧ y = 0 := by
  have hx0 : x ≤ 0 := by
    rw [Q.le_iff_sub_nonneg]
    have heq : 0 - x = y := by
      apply Q.eq_of_sub_eq_zero
      have hlin : (0 - x) - y = -(x + y) := by rat_ring
      rw [hlin, h, Q.neg_zero]
    rw [heq]
    exact hy
  have hxeq : x = 0 := ConstructiveRationalHost.le_antisymm hx0 hx
  refine ⟨hxeq, ?_⟩
  rw [hxeq, Q.zero_add] at h
  exact h

theorem mix_add (R : Readout) (c : Scale) (hc : posScale c) :
    (OK R ∧ Mix R c ∧ AddAxes R) ↔ listed R c := by
  constructor
  · rintro ⟨hok, hm, ha⟩
    have hsep : ∀ a b : G, R (a, b) = R (a, zg) + R (zg, b) := by
      intro a b
      have h := ha a b
      rw [la_axes] at h
      exact h
    cases c with
    | none =>
      exact Or.inl (fun s => (hm s).1)
    | some r =>
      if hr2 : r = 2 then
        subst hr2
        have hUV : ∀ x : G, R (zg, x) = R (x, zg) := by
          intro x
          have hm0 : R (m (x, zg)) = 2 * R (x, zg) := hm (x, zg)
          have hmx : m (x, zg) = (x, x) := by
            rcases x with ⟨x1, x2⟩; dsimp [m, ga, gs, zg]; ext <;> dsimp <;> omega
          rw [hmx, hsep x x] at hm0
          apply Q.eq_of_sub_eq_zero
          have hlin : R (zg, x) - R (x, zg) = (R (x, zg) + R (zg, x)) - 2 * R (x, zg) := by rat_ring
          rw [hlin, hm0, Q.sub_self]
        have hsw : Swap R := by
          rintro ⟨a, b⟩
          dsimp [sw]
          rw [hsep b a, hsep a b, hUV a, hUV b, Q.add_comm]
        have hparG : ∀ a b : G, R (ga a b, zg) + R (gs a b, zg) = 2 * R (a, zg) + 2 * R (b, zg) := by
          intro a b
          have hmab : R (m (a, b)) = 2 * R (a, b) := hm (a, b)
          dsimp [m] at hmab
          rw [hsep (ga a b) (gs a b), hsep a b, hUV (gs a b), hUV b] at hmab
          rw [hmab]
          rat_ring
        have hP : Par R := by
          rintro ⟨a1, b1⟩ ⟨a2, b2⟩
          dsimp [la, ls]
          rw [hsep (ga a1 a2) (ga b1 b2), hsep (gs a1 a2) (gs b1 b2),
              hsep a1 b1, hsep a2 b2, hUV (ga b1 b2), hUV (gs b1 b2), hUV b1, hUV b2]
          have hp1 := hparG a1 a2
          have hp2 := hparG b1 b2
          apply Q.eq_of_sub_eq_zero
          have hlin :
              ((R (ga a1 a2, zg) + R (ga b1 b2, zg)) + (R (gs a1 a2, zg) + R (gs b1 b2, zg))) -
              (2 * (R (a1, zg) + R (b1, zg)) + 2 * (R (a2, zg) + R (b2, zg))) =
              ((R (ga a1 a2, zg) + R (gs a1 a2, zg)) - (2 * R (a1, zg) + 2 * R (a2, zg))) +
              ((R (ga b1 b2, zg) + R (gs b1 b2, zg)) - (2 * R (b1, zg) + 2 * R (b2, zg))) := by rat_ring
          rw [hlin, hp1, hp2]
          rat_ring
        exact (mix_swap_par R (some 2) two_pos_rat).mp ⟨hok, hm, hsw, hP⟩
      else
        apply Or.inl
        have hV : ∀ x : G, R (zg, x) = (r - 1) * R (x, zg) := by
          intro x
          have hm0 : R (m (x, zg)) = r * R (x, zg) := hm (x, zg)
          have hmx : m (x, zg) = (x, x) := by
            rcases x with ⟨x1, x2⟩; dsimp [m, ga, gs, zg]; ext <;> dsimp <;> omega
          rw [hmx, hsep x x] at hm0
          apply Q.eq_of_sub_eq_zero
          have hlin : R (zg, x) - (r - 1) * R (x, zg) = (R (x, zg) + R (zg, x)) - r * R (x, zg) := by rat_ring
          rw [hlin, hm0, Q.sub_self]
        have hU0 : ∀ x : G, R (x, zg) = 0 := by
          intro x
          have hm1 : R (m (zg, x)) = r * R (zg, x) := hm (zg, x)
          have hm2 : R (m (zg, negG x)) = r * R (zg, negG x) := hm (zg, negG x)
          have hmx1 : m (zg, x) = (x, negG x) := by
            rcases x with ⟨x1, x2⟩; dsimp [m, ga, gs, negG, zg]; ext <;> dsimp <;> omega
          have hmx2 : m (zg, negG x) = (negG x, x) := by
            rcases x with ⟨x1, x2⟩; dsimp [m, ga, gs, negG, zg]; ext <;> dsimp <;> omega
          rw [hmx1, hsep x (negG x), hV x, hV (negG x)] at hm1
          rw [hmx2, hsep (negG x) x, hV x, hV (negG x)] at hm2
          let xval := R (x, zg)
          let yval := R (negG x, zg)
          change xval + (r - 1) * yval = r * ((r - 1) * xval) at hm1
          change yval + (r - 1) * xval = r * ((r - 1) * yval) at hm2
          let Ue := xval + yval
          have hsum_xy : (xval + (r - 1) * yval) + (yval + (r - 1) * xval) = r * Ue := by
            dsimp [Ue]; rat_ring
          have hrhs_xy : r * ((r - 1) * xval) + r * ((r - 1) * yval) = r * (r - 1) * Ue := by
            dsimp [Ue]; rat_ring
          have heq_Ue : r * Ue = r * (r - 1) * Ue := by
            rw [← hsum_xy, hm1, hm2, hrhs_xy]
          have hprod_eq : r * (r - 2) * Ue = 0 := by
            apply Q.eq_of_sub_eq_zero
            have hlin : r * (r - 2) * Ue - 0 = r * (r - 1) * Ue - r * Ue := by rat_ring
            rw [hlin, ← heq_Ue, Q.sub_self]
          have hr_ne : r ≠ 0 := Q.ne_of_gt hc
          have hr2_ne : r - 2 ≠ 0 := fun h => hr2 (Q.eq_of_sub_eq_zero h)
          have hUe0 : Ue = 0 := by
            rcases Q.mul_eq_zero.mp hprod_eq with hbad | hokU
            · exfalso; exact Q.mul_ne_zero hr_ne hr2_ne hbad
            · exact hokU
          exact (nonneg_sum_eq_zero (hok.2 (x, zg)) (hok.2 (negG x, zg)) hUe0).1
        rintro ⟨a, b⟩
        rw [hsep a b, hV b, hU0 a, hU0 b]
        rat_ring
  · rintro (hv | ⟨rfl, d, e, f, hpsd, rfl⟩)
    · rcases vanishes_ok_mix_swap hv c with ⟨hok, hm, _⟩
      refine ⟨hok, hm, ?_⟩
      intro a b
      rw [hv _, hv _, hv _, Q.add_zero]
    · rcases axisSum_laws hpsd with ⟨hok, hm, _, _, ha⟩
      exact ⟨hok, hm, ha⟩

theorem mix_add_separable (R : Readout) (c : Scale) (hc : posScale c)
    (hR : OK R) (hm : Mix R c) (ha : AddAxes R) :
    Sep R :=
  listed_separable ((mix_add R c hc).mp ⟨hR, hm, ha⟩)

/-! ## Section 4: Bounded Decidable Search on `n ≤ |a_1| + |a_2| + |b_1| + |b_2|` and Weakened-Axis Counterexamples -/

def realG (x : Int) : G := (x, 0)
def imagG (y : Int) : G := (0, y)
def testPair : L := (realG 1, imagG 1)
def testComponent (s : L) : Prop :=
  ∃ (n : Nat) (p : L), signedPerm testPair p ∧ iterM n p = s
def realState (s : L) : Prop := s.1.2 = 0 ∧ s.2.2 = 0

instance instDecidableRealState (s : L) : Decidable (realState s) :=
  inferInstanceAs (Decidable (s.1.2 = 0 ∧ s.2.2 = 0))

/-- Exact `L1` coordinate bound `|a_1| + |a_2| + |b_1| + |b_2|` bounding search depth `n`. -/
def l1Bound (s : L) : Nat :=
  s.1.1.natAbs + s.1.2.natAbs + s.2.1.natAbs + s.2.2.natAbs

def pow2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2 k

theorem natAbs_double (x : Int) : (x + x).natAbs = 2 * x.natAbs := by
  have hx : x + x = 2 * x := by omega
  rw [hx, Int.natAbs_mul]
  rfl

theorem l1Bound_la_self (s : L) : l1Bound (la s s) = 2 * l1Bound s := by
  rcases s with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  dsimp [l1Bound, la, ga]
  rw [natAbs_double, natAbs_double, natAbs_double, natAbs_double]
  omega

theorem l1Bound_dblPow (k : Nat) (s : L) : l1Bound (dblPow k s) = pow2 k * l1Bound s := by
  induction k with
  | zero => dsimp [dblPow, pow2]; omega
  | succ k ih =>
    dsimp [dblPow, pow2]
    rw [l1Bound_la_self, ih]
    exact (Nat.mul_assoc 2 (pow2 k) (l1Bound s)).symm

theorem pow2_pos (k : Nat) : 1 ≤ pow2 k := by
  induction k with
  | zero => decide
  | succ k ih => dsimp [pow2]; omega

theorem two_mul_le_two_pow2 (k : Nat) : 2 * k ≤ pow2 k * 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    dsimp [pow2]
    have hp := pow2_pos k
    omega

theorem odd_le_four_pow2 (k : Nat) : 2 * k + 1 ≤ pow2 k * 4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    dsimp [pow2]
    have hp := pow2_pos k
    omega

theorem fin8_cases (P : Fin 8 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) :
    ∀ i : Fin 8, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5
  | ⟨6, _⟩ => h6
  | ⟨7, _⟩ => h7
  | ⟨n + 8, h⟩ => False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right h))

def testOrbit (i : Fin 8) : L := enumOffAxis (realG 1) (imagG 1) i

theorem l1Bound_testOrbit (i : Fin 8) :
    l1Bound (testOrbit i) = 2 ∧ l1Bound (m (testOrbit i)) = 4 :=
  fin8_cases (fun j => l1Bound (testOrbit j) = 2 ∧ l1Bound (m (testOrbit j)) = 4)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ i

/-- Key search-bound lemma: every `s = M^n p` in `testComponent` satisfies `n ≤ l1Bound s`. -/
theorem testComponent_depth_le_l1Bound {n : Nat} {p : L}
    (hp : signedPerm testPair p) : n ≤ l1Bound (iterM n p) := by
  rcases (enumOffAxis_iff (realG 1) (imagG 1) p).mp hp with ⟨i, rfl⟩
  change n ≤ l1Bound (iterM n (testOrbit i))
  rcases l1Bound_testOrbit i with ⟨hb0, hb1⟩
  have hpar : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by
    if hmod : n % 2 = 0 then exact Or.inl (by omega)
    else exact Or.inr (by omega)
  rcases hpar with hev | hod
  · rw [hev, (even_odd_levels (n / 2) (testOrbit i)).1, l1Bound_dblPow, hb0]
    exact two_mul_le_two_pow2 (n / 2)
  · rw [hod, (even_odd_levels (n / 2) (testOrbit i)).2, l1Bound_dblPow, hb1]
    exact odd_le_four_pow2 (n / 2)

def hasOrbitHitAt (n : Nat) (s : L) : Bool :=
  decide (iterM n (testOrbit 0) = s) ||
  decide (iterM n (testOrbit 1) = s) ||
  decide (iterM n (testOrbit 2) = s) ||
  decide (iterM n (testOrbit 3) = s) ||
  decide (iterM n (testOrbit 4) = s) ||
  decide (iterM n (testOrbit 5) = s) ||
  decide (iterM n (testOrbit 6) = s) ||
  decide (iterM n (testOrbit 7) = s)

theorem hasOrbitHitAt_iff (n : Nat) (s : L) :
    hasOrbitHitAt n s = true ↔ ∃ p : L, signedPerm testPair p ∧ iterM n p = s := by
  dsimp [hasOrbitHitAt]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (((((((h | h) | h) | h) | h) | h) | h) | h)
    · exact ⟨testOrbit 0, (enumOffAxis_iff _ _ _).mpr ⟨0, rfl⟩, h⟩
    · exact ⟨testOrbit 1, (enumOffAxis_iff _ _ _).mpr ⟨1, rfl⟩, h⟩
    · exact ⟨testOrbit 2, (enumOffAxis_iff _ _ _).mpr ⟨2, rfl⟩, h⟩
    · exact ⟨testOrbit 3, (enumOffAxis_iff _ _ _).mpr ⟨3, rfl⟩, h⟩
    · exact ⟨testOrbit 4, (enumOffAxis_iff _ _ _).mpr ⟨4, rfl⟩, h⟩
    · exact ⟨testOrbit 5, (enumOffAxis_iff _ _ _).mpr ⟨5, rfl⟩, h⟩
    · exact ⟨testOrbit 6, (enumOffAxis_iff _ _ _).mpr ⟨6, rfl⟩, h⟩
    · exact ⟨testOrbit 7, (enumOffAxis_iff _ _ _).mpr ⟨7, rfl⟩, h⟩
  · rintro ⟨p, hp, hiter⟩
    rcases (enumOffAxis_iff (realG 1) (imagG 1) p).mp hp with ⟨⟨k, hk⟩, rfl⟩
    match k with
    | 0 => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hiter))))))
    | 1 => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hiter))))))
    | 2 => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hiter)))))
    | 3 => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hiter))))
    | 4 => exact Or.inl (Or.inl (Or.inl (Or.inr hiter)))
    | 5 => exact Or.inl (Or.inl (Or.inr hiter))
    | 6 => exact Or.inl (Or.inr hiter)
    | 7 => exact Or.inr hiter
    | m + 8 => omega

def anyUpTo : Nat → (Nat → Bool) → Bool
  | 0, P => P 0
  | k + 1, P => P (k + 1) || anyUpTo k P

theorem anyUpTo_iff (bound : Nat) (P : Nat → Bool) :
    anyUpTo bound P = true ↔ ∃ n : Nat, n ≤ bound ∧ P n = true := by
  induction bound with
  | zero =>
    dsimp [anyUpTo]
    constructor
    · intro h; exact ⟨0, Nat.le_refl 0, h⟩
    · rintro ⟨n, hn, hp⟩
      have h0 : n = 0 := by omega
      rw [h0] at hp
      exact hp
  | succ k ih =>
    dsimp [anyUpTo]
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨n, hn, hp⟩)
      · exact ⟨k + 1, Nat.le_refl _, h⟩
      · exact ⟨n, by omega, hp⟩
    · rintro ⟨n, hn, hp⟩
      if hnk : n = k + 1 then
        rw [hnk] at hp
        exact Or.inl hp
      else
        exact Or.inr ⟨n, by omega, hp⟩

def testComponentBool (s : L) : Bool :=
  anyUpTo (l1Bound s) (fun n => hasOrbitHitAt n s)

theorem testComponentBool_iff (s : L) :
    testComponentBool s = true ↔ testComponent s := by
  dsimp [testComponentBool, testComponent]
  rw [anyUpTo_iff]
  constructor
  · rintro ⟨n, _, hh⟩
    rcases (hasOrbitHitAt_iff n s).mp hh with ⟨p, hp, hiter⟩
    exact ⟨n, p, hp, hiter⟩
  · rintro ⟨n, p, hp, hiter⟩
    have hle : n ≤ l1Bound s := by
      rw [← hiter]
      exact testComponent_depth_le_l1Bound hp
    exact ⟨n, hle, (hasOrbitHitAt_iff n s).mpr ⟨p, hp, hiter⟩⟩

instance instDecidableTestComponent (s : L) : Decidable (testComponent s) :=
  if h : testComponentBool s = true then
    isTrue ((testComponentBool_iff s).mp h)
  else
    isFalse (fun hc => h ((testComponentBool_iff s).mpr hc))

def WeakReIm (R : Readout) : Prop :=
  ∀ x y : Int,
    R ((x, y), zg) = R (realG x, zg) + R (imagG y, zg) ∧
    R (zg, (x, y)) = R (zg, realG x) + R (zg, imagG y)

def WeakReal (R : Readout) : Prop :=
  ∀ a b : Int, R (la (realG a, zg) (zg, realG b)) =
    R (realG a, zg) + R (zg, realG b)

/-- Computable `cutNorm` using bounded decidable predicates (`zero Classical.choice`). -/
def cutNorm (keep : L → Prop) [∀ s, Decidable (keep s)] (s : L) : Rat :=
  if keep s then axisSum 1 0 1 s else 0

def exReIm : Readout := cutNorm (fun s => ¬ testComponent s)
def exReal : Readout := cutNorm realState

theorem psd2_one_zero_one : psd2 1 0 1 := ⟨by decide, by decide, by decide⟩

theorem dblPow_eq_zg_iff (k : Nat) (x : L) :
    (dblPow k x).1 = zg ↔ x.1 = zg := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    change (la (dblPow k x) (dblPow k x)).1 = zg ↔ x.1 = zg
    rw [← ih]
    rcases dblPow k x with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    dsimp [la, ga, zg]
    constructor
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨by omega, by omega⟩
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨by omega, by omega⟩

theorem dblPow_snd_eq_zg_iff (k : Nat) (x : L) :
    (dblPow k x).2 = zg ↔ x.2 = zg := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    change (la (dblPow k x) (dblPow k x)).2 = zg ↔ x.2 = zg
    rw [← ih]
    rcases dblPow k x with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    dsimp [la, ga, zg]
    constructor
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨by omega, by omega⟩
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨by omega, by omega⟩

theorem testOrbit_entries_nonzero (i : Fin 8) :
    (testOrbit i).1 ≠ zg ∧ (testOrbit i).2 ≠ zg ∧
    (m (testOrbit i)).1 ≠ zg ∧ (m (testOrbit i)).2 ≠ zg :=
  fin8_cases
    (fun j => (testOrbit j).1 ≠ zg ∧ (testOrbit j).2 ≠ zg ∧
      (m (testOrbit j)).1 ≠ zg ∧ (m (testOrbit j)).2 ≠ zg)
    ⟨by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide⟩ i

theorem testComponent_not_on_axes {s : L} (hc : testComponent s) :
    s.1 ≠ zg ∧ s.2 ≠ zg := by
  rcases hc with ⟨n, p, hp, rfl⟩
  rcases (enumOffAxis_iff (realG 1) (imagG 1) p).mp hp with ⟨i, rfl⟩
  change (iterM n (testOrbit i)).1 ≠ zg ∧ (iterM n (testOrbit i)).2 ≠ zg
  rcases testOrbit_entries_nonzero i with ⟨h1, h2, hm1, hm2⟩
  have hpar : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by
    if hmod : n % 2 = 0 then exact Or.inl (by omega)
    else exact Or.inr (by omega)
  rcases hpar with hev | hod
  · rw [hev, (even_odd_levels (n / 2) (testOrbit i)).1]
    exact ⟨fun h => h1 ((dblPow_eq_zg_iff _ _).mp h),
           fun h => h2 ((dblPow_snd_eq_zg_iff _ _).mp h)⟩
  · rw [hod, (even_odd_levels (n / 2) (testOrbit i)).2]
    exact ⟨fun h => hm1 ((dblPow_eq_zg_iff _ _).mp h),
           fun h => hm2 ((dblPow_snd_eq_zg_iff _ _).mp h)⟩

theorem signedPerm_symm {p q : L} (h : signedPerm p q) : signedPerm q p := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨q1, q2⟩
  have hpm : ∀ x y : G, pm x y → pm y x := by
    intro x y hxy
    rcases hxy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (negG_involutive x).symm
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hpm _ _ h1, hpm _ _ h2⟩
  · exact Or.inr ⟨hpm _ _ h2, hpm _ _ h1⟩

theorem signedPerm_trans {p q r : L} (hpq : signedPerm p q) (hqr : signedPerm q r) :
    signedPerm p r := by
  have hpm : ∀ x y z : G, pm x y → pm y z → pm x z := by
    intro x y z h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (negG_involutive x)
  rcases hpq with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hqr with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact Or.inl ⟨hpm _ _ _ a1 b1, hpm _ _ _ a2 b2⟩
  · exact Or.inr ⟨hpm _ _ _ a1 b1, hpm _ _ _ a2 b2⟩
  · exact Or.inr ⟨hpm _ _ _ a1 b2, hpm _ _ _ a2 b1⟩
  · exact Or.inl ⟨hpm _ _ _ a1 b2, hpm _ _ _ a2 b1⟩

theorem isRoot_testOrbit (i : Fin 8) : isRoot (testOrbit i) := by
  rcases i with ⟨k, hk⟩
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    dsimp [isRoot, eqMod2, testOrbit, enumOffAxis, realG, imagG, negG]
    intro h; have h1 := h.1; have h2 := h.2; omega
  | n + 8 => omega

theorem testComponent_m_iff (s : L) : testComponent (m s) ↔ testComponent s := by
  constructor
  · rintro ⟨n, p, hp, hiter⟩
    rcases (enumOffAxis_iff (realG 1) (imagG 1) p).mp hp with ⟨i, rfl⟩
    cases n with
    | zero =>
      exfalso
      exact isRoot_testOrbit i ((image_m (testOrbit i)).mp ⟨s, hiter.symm⟩)
    | succ k =>
      dsimp [iterM] at hiter
      exact ⟨k, testOrbit i, hp, m_injective hiter⟩
  · rintro ⟨n, p, hp, rfl⟩
    exact ⟨n + 1, p, hp, rfl⟩

theorem testComponent_sw {s : L} (hc : testComponent s) : testComponent (sw s) := by
  rcases hc with ⟨n, p, hp, rfl⟩
  have hpar : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by
    if hmod : n % 2 = 0 then exact Or.inl (by omega)
    else exact Or.inr (by omega)
  rcases hpar with hev | hod
  · rw [hev, sw_iterM_even]
    exact ⟨2 * (n / 2), sw p, signedPerm_trans hp (signedPerm_sw p), rfl⟩
  · rw [hod, sw_iterM_odd]
    exact ⟨2 * (n / 2) + 1, negB p, signedPerm_trans hp (signedPerm_negB p), rfl⟩

theorem testComponent_sw_iff (s : L) : testComponent (sw s) ↔ testComponent s := by
  have hinv : sw (sw s) = s := by rcases s with ⟨a, b⟩; rfl
  exact ⟨fun h => by rw [← hinv]; exact testComponent_sw h, testComponent_sw⟩

theorem weak_axis_re_im_counterexample :
    OK exReIm ∧ Mix exReIm (some 2) ∧ Swap exReIm ∧ WeakReIm exReIm ∧
    exReIm testPair = 0 ∧ exReIm (realG 1, zg) + exReIm (zg, imagG 1) = 2 ∧
    ¬ AddAxes exReIm ∧ ¬ Sep exReIm := by
  rcases axisSum_laws psd2_one_zero_one with ⟨hokN, hmN, hswN, _, _⟩
  have hzl_not : ¬ testComponent zl := fun hc => (testComponent_not_on_axes hc).1 rfl
  have hok : OK exReIm := by
    refine ⟨?_, ?_⟩
    · dsimp [exReIm, cutNorm]
      rw [if_pos hzl_not]
      exact hokN.1
    · intro s
      dsimp [exReIm, cutNorm]
      if hc : ¬ testComponent s then
        rw [if_pos hc]; exact hokN.2 s
      else
        rw [if_neg hc]; exact ConstructiveRationalHost.le_refl 0
  have hmix : Mix exReIm (some 2) := by
    intro s
    dsimp [scales, exReIm, cutNorm]
    if hc : testComponent s then
      have hmc : testComponent (m s) := (testComponent_m_iff s).mpr hc
      have hn1 : ¬ ¬ testComponent (m s) := fun h => h hmc
      have hn2 : ¬ ¬ testComponent s := fun h => h hc
      rw [if_neg hn1, if_neg hn2, Q.mul_zero]
    else
      have hnmc : ¬ testComponent (m s) := fun hmc => hc ((testComponent_m_iff s).mp hmc)
      rw [if_pos hnmc, if_pos hc]
      exact hmN s
  have hsw : Swap exReIm := by
    intro s
    dsimp [exReIm, cutNorm]
    if hc : testComponent s then
      have hsc : testComponent (sw s) := (testComponent_sw_iff s).mpr hc
      rw [if_neg (fun h => h hsc), if_neg (fun h => h hc)]
    else
      have hnsc : ¬ testComponent (sw s) := fun hsc => hc ((testComponent_sw_iff s).mp hsc)
      rw [if_pos hnsc, if_pos hc]
      exact hswN s
  have hax1 : ∀ z : G, exReIm (z, zg) = axisSum 1 0 1 (z, zg) := by
    intro z
    dsimp [exReIm, cutNorm]
    rw [if_pos (fun hc => (testComponent_not_on_axes hc).2 rfl)]
  have hax2 : ∀ z : G, exReIm (zg, z) = axisSum 1 0 1 (zg, z) := by
    intro z
    dsimp [exReIm, cutNorm]
    rw [if_pos (fun hc => (testComponent_not_on_axes hc).1 rfl)]
  have hweak : WeakReIm exReIm := by
    intro x y
    rw [hax1, hax1, hax1, hax2, hax2, hax2]
    dsimp [axisSum, binQ, realG, imagG, zg, zRat, nRat]
    exact ⟨by rat_ring, by rat_ring⟩
  have htp_in : testComponent testPair := ⟨0, testPair, Or.inl ⟨Or.inl rfl, Or.inl rfl⟩, rfl⟩
  have htp_val : exReIm testPair = 0 := by
    dsimp [exReIm, cutNorm]
    rw [if_neg (fun h => h htp_in)]
  have hsum_val : exReIm (realG 1, zg) + exReIm (zg, imagG 1) = 2 := by
    rw [hax1, hax2]
    dsimp [axisSum, binQ, realG, imagG, zg, zRat, nRat]
    decide
  have hnot_add : ¬ AddAxes exReIm := by
    intro ha
    have h := ha (realG 1) (imagG 1)
    rw [la_axes] at h
    change exReIm testPair = exReIm (realG 1, zg) + exReIm (zg, imagG 1) at h
    rw [htp_val, hsum_val] at h
    exact two_ne_zero_rat h.symm
  have hnot_sep : ¬ Sep exReIm := fun hs =>
    hnot_add ((add_iff_separable exReIm hok.1).mpr hs)
  exact ⟨hok, hmix, hsw, hweak, htp_val, hsum_val, hnot_add, hnot_sep⟩

theorem realState_m_iff (s : L) : realState (m s) ↔ realState s := by
  rcases s with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  dsimp [realState, m, ga, gs]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩

theorem realState_sw_iff (s : L) : realState (sw s) ↔ realState s := by
  rcases s with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  dsimp [realState, sw]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem weak_real_axes_counterexample :
    OK exReal ∧ Mix exReal (some 2) ∧ Swap exReal ∧ WeakReal exReal ∧
    exReal testPair = 0 ∧ exReal (realG 1, zg) + exReal (zg, imagG 1) = 1 ∧
    ¬ AddAxes exReal ∧ ¬ Sep exReal := by
  rcases axisSum_laws psd2_one_zero_one with ⟨hokN, hmN, hswN, _, haN⟩
  have hok : OK exReal := by
    refine ⟨?_, ?_⟩
    · dsimp [exReal, cutNorm]
      rw [if_pos ⟨rfl, rfl⟩]
      exact hokN.1
    · intro s
      dsimp [exReal, cutNorm]
      if hr : realState s then
        rw [if_pos hr]; exact hokN.2 s
      else
        rw [if_neg hr]; exact ConstructiveRationalHost.le_refl 0
  have hmix : Mix exReal (some 2) := by
    intro s
    dsimp [scales, exReal, cutNorm]
    if hr : realState s then
      rw [if_pos ((realState_m_iff s).mpr hr), if_pos hr]
      exact hmN s
    else
      have hnm : ¬ realState (m s) := fun hm => hr ((realState_m_iff s).mp hm)
      rw [if_neg hnm, if_neg hr, Q.mul_zero]
  have hsw : Swap exReal := by
    intro s
    dsimp [exReal, cutNorm]
    if hr : realState s then
      rw [if_pos ((realState_sw_iff s).mpr hr), if_pos hr]
      exact hswN s
    else
      have hns : ¬ realState (sw s) := fun hs => hr ((realState_sw_iff s).mp hs)
      rw [if_neg hns, if_neg hr]
  have hweak : WeakReal exReal := by
    intro a b
    dsimp [exReal, cutNorm]
    have hr1 : realState (la (realG a, zg) (zg, realG b)) := ⟨rfl, rfl⟩
    have hr2 : realState (realG a, zg) := ⟨rfl, rfl⟩
    have hr3 : realState (zg, realG b) := ⟨rfl, rfl⟩
    rw [if_pos hr1, if_pos hr2, if_pos hr3]
    exact haN (realG a) (realG b)
  have htp_val : exReal testPair = 0 := by
    dsimp [exReal, cutNorm]
    have hnr : ¬ realState testPair := by
      dsimp [realState, testPair, realG, imagG]
      intro h; have := h.2; omega
    rw [if_neg hnr]
  have hsum_val : exReal (realG 1, zg) + exReal (zg, imagG 1) = 1 := by
    dsimp [exReal, cutNorm]
    have hr1 : realState (realG 1, zg) := ⟨rfl, rfl⟩
    have hnr2 : ¬ realState (zg, imagG 1) := by
      dsimp [realState, zg, imagG]
      intro h; have := h.2; omega
    rw [if_pos hr1, if_neg hnr2]
    dsimp [axisSum, binQ, realG, zg, zRat, nRat]
    decide
  have hnot_add : ¬ AddAxes exReal := by
    intro ha
    have h := ha (realG 1) (imagG 1)
    rw [la_axes] at h
    change exReal testPair = exReal (realG 1, zg) + exReal (zg, imagG 1) at h
    rw [htp_val, hsum_val] at h
    exact ConstructiveRationalHost.zero_ne_one h
  have hnot_sep : ¬ Sep exReal := fun hs =>
    hnot_add ((add_iff_separable exReal hok.1).mpr hs)
  exact ⟨hok, hmix, hsw, hweak, htp_val, hsum_val, hnot_add, hnot_sep⟩

end WitnessedDifference.GaussianReadout
