import Init

set_option autoImplicit false

/-!
# Higher prime powers, conditional on a logarithm law

For a natural number `x ≥ 2` and a prime `p` with `p^2 ≤ x`, the exponents
`k ≥ 2` with `p^k ≤ x` number `m`, and `p^m ≤ x`. From `log_mul` and
`log_mono`, `m log p ≤ log x`. Distinct integers `p ≥ 1` with `p * p ≤ x`
number at most `Nat.sqrt x`.

`higher_power_majorant` concludes `sum ≤ L.sqrtLog x` for a caller-supplied
list. `hchar` has type `contrib t ≤ nsmul t.2 (log t.1)`.
`floor_le_sqrt` has type `nsmul (Nat.sqrt x) (log x) ≤ sqrtLog x`.
No `Law` is instantiated.
-/

namespace GRH.HigherPower

def nsmul {α : Type} (add : α → α → α) (zero : α) : Nat → α → α
  | 0, _ => zero
  | n + 1, a => add (nsmul add zero n a) a

def sumOf {α : Type} (add : α → α → α) (zero : α) : List α → α
  | [] => zero
  | a :: as => add a (sumOf add zero as)

structure Law (α : Type) where
  add : α → α → α
  zero : α
  le : α → α → Prop
  log : Nat → α
  sqrtLog : Nat → α
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  add_le_add : ∀ a b c d, le a c → le b d → le (add a b) (add c d)
  log_one : log 1 = zero
  log_mul : ∀ a b, 0 < a → 0 < b → log (a * b) = add (log a) (log b)
  log_mono : ∀ a b, 0 < a → a ≤ b → le (log a) (log b)
  floor_le_sqrt : ∀ x, le (nsmul add zero (Nat.sqrt x) (log x)) (sqrtLog x)

theorem pos_pow (p m : Nat) (hp : 0 < p) : 0 < p ^ m := by
  induction m with
  | zero =>
    rw [Nat.pow_zero]
    exact Nat.zero_lt_one
  | succ m ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih hp

theorem log_pow {α : Type} (L : Law α) (p m : Nat) (hp : 0 < p) :
    L.log (p ^ m) = nsmul L.add L.zero m (L.log p) := by
  induction m with
  | zero =>
    rw [Nat.pow_zero, L.log_one]
    rfl
  | succ m ih =>
    rw [Nat.pow_succ, L.log_mul (p ^ m) p (pos_pow p m hp) hp, ih]
    rfl

theorem log_nonneg {α : Type} (L : Law α) (x : Nat) (hx : 1 ≤ x) :
    L.le L.zero (L.log x) := by
  have h := L.log_mono 1 x Nat.zero_lt_one hx
  rwa [L.log_one] at h

/-- One prime contributes at most `log x`, because `log (p^m) = m log p`. -/
theorem per_prime_at_most_log {α : Type} (L : Law α) (p m x : Nat) (hp : 0 < p)
    (hm : p ^ m ≤ x) (hx : 1 ≤ x) :
    L.le (nsmul L.add L.zero m (L.log p)) (L.log x) := by
  have _hx : 1 ≤ x := hx
  have hmono := L.log_mono (p ^ m) x (pos_pow p m hp) hm
  rwa [log_pow L p m hp] at hmono

theorem le_nsmul_succ {α : Type} (L : Law α) (a : α) (n : Nat) (ha : L.le L.zero a) :
    L.le (nsmul L.add L.zero n a) (nsmul L.add L.zero (n + 1) a) := by
  have h := L.add_le_add (nsmul L.add L.zero n a) L.zero
      (nsmul L.add L.zero n a) a (L.le_refl _) ha
  rw [L.add_zero] at h
  rw [nsmul]
  exact h

theorem nsmul_mono {α : Type} (L : Law α) (a : α) (m n : Nat) (ha : L.le L.zero a)
    (hmn : m ≤ n) :
    L.le (nsmul L.add L.zero m a) (nsmul L.add L.zero n a) := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    exact L.le_refl _
  | succ n ih =>
    if hmn' : m ≤ n then
      exact L.le_trans _ _ _ (ih hmn') (le_nsmul_succ L a n ha)
    else
      have hmeq : m = n + 1 := by omega
      subst hmeq
      exact L.le_refl _

theorem sum_le_nsmul {α : Type} (L : Law α) (b : α) (as : List α) (_hb : L.le L.zero b)
    (h : ∀ a, a ∈ as → L.le a b) :
    L.le (sumOf L.add L.zero as) (nsmul L.add L.zero as.length b) := by
  induction as with
  | nil =>
    exact L.le_refl _
  | cons a as ih =>
    have ha := h a (List.mem_cons_self)
    have htail : ∀ x, x ∈ as → L.le x b := fun x hx => h x (List.mem_cons_of_mem a hx)
    have ih' := ih htail
    have hstep := L.add_le_add a (sumOf L.add L.zero as) b
        (nsmul L.add L.zero as.length b) ha ih'
    have hform : nsmul L.add L.zero (as.length + 1) b =
        L.add b (nsmul L.add L.zero as.length b) := by
      rw [nsmul, L.add_comm]
    rw [← hform] at hstep
    exact hstep

def maxExp : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, p, x => if p ^ (fuel + 1) ≤ x then fuel + 1 else maxExp fuel p x

theorem maxExp_pow_le (fuel p x : Nat) :
    maxExp fuel p x = 0 ∨ p ^ maxExp fuel p x ≤ x := by
  induction fuel with
  | zero =>
    left
    rfl
  | succ fuel ih =>
    if h : p ^ (fuel + 1) ≤ x then
      right
      simp [maxExp, h]
    else
      simp [maxExp, h]
      exact ih

theorem maxExp_ge (fuel p x k : Nat) (hk : k ≤ fuel) (hp : p ^ k ≤ x) :
    k ≤ maxExp fuel p x := by
  induction fuel generalizing k with
  | zero =>
    omega
  | succ fuel ih =>
    if h : p ^ (fuel + 1) ≤ x then
      simp [maxExp, h]
      omega
    else
      simp [maxExp, h]
      have hk' : k ≤ fuel := by
        if hkf : k ≤ fuel then
          exact hkf
        else
          have hkeq : k = fuel + 1 := by omega
          exact False.elim (h (by simpa [hkeq] using hp))
      exact ih k hk' hp

def higherCount (p x : Nat) : Nat :=
  let m := maxExp x p x
  if m ≤ 1 then 0 else m - 1

theorem pow_pred_le (p m x : Nat) (hp : 1 ≤ p) (hm : 1 ≤ m) (h : p ^ m ≤ x) :
    p ^ (m - 1) ≤ x := by
  have _hm : 1 ≤ m := hm
  have hle : p ^ (m - 1) ≤ p ^ m :=
    Nat.pow_le_pow_right (by omega : 0 < p) (Nat.sub_le m 1)
  exact Nat.le_trans hle h

theorem higherCount_pow_le (p x : Nat) (hp : 1 ≤ p) (hx : 1 ≤ x) :
    p ^ higherCount p x ≤ x := by
  have hspec := maxExp_pow_le x p x
  if hm : maxExp x p x ≤ 1 then
    simp [higherCount, hm, Nat.pow_zero]
    exact hx
  else
    simp [higherCount, hm]
    have hpow : p ^ maxExp x p x ≤ x := by
      cases hspec with
      | inl h0 =>
        omega
      | inr h =>
        exact h
    exact pow_pred_le p (maxExp x p x) x hp (by omega) hpow

theorem le_sqrt_of_sq_le (p x : Nat) (h : p * p ≤ x) : p ≤ Nat.sqrt x := by
  if hle : p ≤ Nat.sqrt x then
    exact hle
  else
    have hgt : Nat.sqrt x < p := Nat.lt_of_not_ge hle
    have hsucc : Nat.sqrt x + 1 ≤ p := Nat.succ_le_of_lt hgt
    have hleft : (Nat.sqrt x + 1) * (Nat.sqrt x + 1) ≤ p * (Nat.sqrt x + 1) :=
      Nat.mul_le_mul_right _ hsucc
    have hright : p * (Nat.sqrt x + 1) ≤ p * p := Nat.mul_le_mul_left p hsucc
    have hmul := Nat.le_trans hleft hright
    have hxlt : x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := Nat.lt_succ_sqrt x
    exact False.elim (Nat.not_le_of_gt hxlt (Nat.le_trans hmul h))

def hits : List Nat → Nat → Nat
  | [], _ => 0
  | a :: as, i => if a = i then 1 else hits as i

def hitSum : Nat → List Nat → Nat
  | 0, _ => 0
  | n + 1, xs => hitSum n xs + hits xs n

theorem hits_zero_of_not_mem : ∀ (xs : List Nat) (i : Nat), i ∉ xs → hits xs i = 0
  | [], _, _ => rfl
  | a :: as, i, h => by
    have ha : a ≠ i := by
      intro heq
      cases heq
      exact h List.mem_cons_self
    have htail : i ∉ as := by
      intro hi
      exact h (List.mem_cons_of_mem a hi)
    simp [hits, ha, hits_zero_of_not_mem as i htail]

theorem hits_le_one : ∀ (xs : List Nat), xs.Nodup → ∀ i, hits xs i ≤ 1
  | [], _, _ => by simp [hits]
  | a :: as, h, i => by
    have htail : as.Nodup := (List.nodup_cons.mp h).2
    if ha : a = i then
      have hone : hits (a :: as) i = 1 := by simp [hits, ha]
      omega
    else
      simp [hits, ha]
      exact hits_le_one as htail i

theorem hitSum_le : ∀ (s : Nat) (xs : List Nat), xs.Nodup → hitSum s xs ≤ s
  | 0, _, _ => by simp [hitSum]
  | s + 1, xs, h => by
    have hrec := hitSum_le s xs h
    have hone := hits_le_one xs h s
    simp [hitSum]
    omega

theorem hitSum_nil : ∀ s : Nat, hitSum s [] = 0
  | 0 => rfl
  | s + 1 => by simp [hitSum, hits, hitSum_nil s]

theorem hitSum_cons (s a : Nat) (as : List Nat) (ha : a < s) (hnot : a ∉ as) :
    hitSum s (a :: as) = hitSum s as + 1 := by
  induction s with
  | zero =>
    omega
  | succ s ih =>
    if hlast : a = s then
      have hzero : hits as s = 0 := by
        apply hits_zero_of_not_mem
        intro hs
        cases hlast
        exact hnot hs
      have hprefix : ∀ t, t ≤ s → hitSum t (a :: as) = hitSum t as := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t ih2 =>
          have ht' : t ≤ s := by omega
          have hne : a ≠ t := by
            cases hlast
            omega
          rw [hitSum, hitSum, hits, if_neg hne, ih2 ht']
      have hhead : hitSum s (a :: as) = hitSum s as := hprefix s (Nat.le_refl s)
      rw [hitSum, hitSum, hits, if_pos hlast, hhead, hzero]
    else
      have ha' : a < s := by omega
      have ih' := ih ha'
      rw [hitSum, hitSum, hits, if_neg hlast, ih']
      omega

theorem length_eq_hitSum : ∀ (s : Nat) (xs : List Nat),
    xs.Nodup → (∀ p, p ∈ xs → p < s) → xs.length = hitSum s xs
  | _, [], _, _ => by
    rw [hitSum_nil]
    rfl
  | s, a :: as, hN, hB => by
    have hnot : a ∉ as := (List.nodup_cons.mp hN).1
    have htail : as.Nodup := (List.nodup_cons.mp hN).2
    have ha : a < s := hB a List.mem_cons_self
    have hB' : ∀ p, p ∈ as → p < s := fun p hp => hB p (List.mem_cons_of_mem a hp)
    have ih := length_eq_hitSum s as htail hB'
    have hplus := hitSum_cons s a as ha hnot
    simp [hplus, ih]

theorem nodup_bounded_length (s : Nat) (xs : List Nat) (hN : xs.Nodup)
    (hB : ∀ p, p ∈ xs → p < s) : xs.length ≤ s := by
  rw [length_eq_hitSum s xs hN hB]
  exact hitSum_le s xs hN

/-- `0` also satisfies `0 * 0 ≤ x`, so the `sqrt + 1` pigeonhole is one slot too wide.
Primes are at least `2`, hence at least `1`, and `p ↦ p - 1` lands in `0 .. sqrt x - 1`. -/
theorem map_pred_nodup (ps : List Nat) (hN : ps.Nodup) (h1 : ∀ p, p ∈ ps → 1 ≤ p) :
    (ps.map (fun p => p - 1)).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hnot : p ∉ ps := (List.nodup_cons.mp hN).1
    have htailN : ps.Nodup := (List.nodup_cons.mp hN).2
    have h1tail : ∀ q, q ∈ ps → 1 ≤ q := fun q hq => h1 q (List.mem_cons_of_mem p hq)
    refine List.nodup_cons.mpr ⟨?_, ih htailN h1tail⟩
    intro hmem
    rcases (List.mem_map).1 hmem with ⟨q, hq, hqeq⟩
    have hp1 : 1 ≤ p := h1 p List.mem_cons_self
    have hq1 : 1 ≤ q := h1tail q hq
    have hp' : p - 1 + 1 = p := Nat.sub_add_cancel hp1
    have hq' : q - 1 + 1 = q := Nat.sub_add_cancel hq1
    have hpq : p = q := by
      rw [← hp', ← hq', hqeq]
    cases hpq
    exact hnot hq

theorem prime_slots (x : Nat) (ps : List Nat) (hN : ps.Nodup)
    (h1 : ∀ p, p ∈ ps → 1 ≤ p)
    (hB : ∀ p, p ∈ ps → p * p ≤ x) : ps.length ≤ Nat.sqrt x := by
  let qs := ps.map (fun p => p - 1)
  have hNq : qs.Nodup := map_pred_nodup ps hN h1
  have hBq : ∀ q, q ∈ qs → q < Nat.sqrt x := by
    intro q hq
    rcases (List.mem_map).1 hq with ⟨p, hp, rfl⟩
    have hp1 : 1 ≤ p := h1 p hp
    have hle : p ≤ Nat.sqrt x := le_sqrt_of_sq_le p x (hB p hp)
    omega
  have hlen := nodup_bounded_length (Nat.sqrt x) qs hNq hBq
  have hlenEq : qs.length = ps.length := by simp [qs]
  omega

theorem higher_power_majorant {α : Type} (L : Law α) (x : Nat) (hx : 2 ≤ x)
    (ps : List (Nat × Nat)) (contrib : Nat × Nat → α)
    (hterms : ∀ t, t ∈ ps → 2 ≤ t.1 ∧ t.2 = higherCount t.1 x ∧ t.1 * t.1 ≤ x)
    (hchar : ∀ t, t ∈ ps → L.le (contrib t) (nsmul L.add L.zero t.2 (L.log t.1)))
    (hdistinct : (ps.map Prod.fst).Nodup) :
    L.le (sumOf L.add L.zero (ps.map contrib)) (L.sqrtLog x) := by
  have hx1 : 1 ≤ x := by omega
  have hlog : L.le L.zero (L.log x) := log_nonneg L x hx1
  have hprimes : ∀ p, p ∈ ps.map Prod.fst → p * p ≤ x := by
    intro p hp
    rcases (List.mem_map).1 hp with ⟨t, ht, rfl⟩
    exact (hterms t ht).2.2
  have hone : ∀ p, p ∈ ps.map Prod.fst → 1 ≤ p := by
    intro p hp
    rcases (List.mem_map).1 hp with ⟨t, ht, rfl⟩
    have h2 : 2 ≤ t.1 := (hterms t ht).1
    omega
  have hslotMap := prime_slots x (ps.map Prod.fst) hdistinct hone hprimes
  have hlenEq : (ps.map Prod.fst).length = ps.length := by simp
  have hslot : ps.length ≤ Nat.sqrt x := by
    rw [hlenEq] at hslotMap
    exact hslotMap
  have hbound : ∀ a, a ∈ ps.map contrib → L.le a (L.log x) := by
    intro a ha
    rcases (List.mem_map).1 ha with ⟨t, ht, rfl⟩
    have ht1 := hterms t ht
    have hprime : 0 < t.1 := by omega
    have hcount : t.1 ^ t.2 ≤ x := by
      rw [ht1.2.1]
      exact higherCount_pow_le t.1 x (by omega : 1 ≤ t.1) hx1
    have hper := per_prime_at_most_log L t.1 t.2 x hprime hcount hx1
    exact L.le_trans _ _ _ (hchar t ht) hper
  have hsum := sum_le_nsmul L (L.log x) (ps.map contrib) hlog hbound
  have hlenC : (ps.map contrib).length = ps.length := by simp
  have hmono := nsmul_mono L (L.log x) (ps.map contrib).length (Nat.sqrt x) hlog (by
    rw [hlenC]
    exact hslot)
  exact L.le_trans _ _ _ (L.le_trans _ _ _ hsum hmono) (L.floor_le_sqrt x)

end GRH.HigherPower

#print axioms GRH.HigherPower.per_prime_at_most_log
#print axioms GRH.HigherPower.higherCount_pow_le
#print axioms GRH.HigherPower.prime_slots
#print axioms GRH.HigherPower.higher_power_majorant

#eval IO.println "LEMMA_SIG_BEGIN"
#check GRH.HigherPower.per_prime_at_most_log
#check GRH.HigherPower.prime_slots
#check GRH.HigherPower.higher_power_majorant
#check GRH.HigherPower.Law.floor_le_sqrt
#eval IO.println "LEMMA_SIG_END"
