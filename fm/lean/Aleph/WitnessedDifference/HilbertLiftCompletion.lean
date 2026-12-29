import WitnessedDifference.ConstructiveRationalHost

/-!
# Hilbert-lift completion: the finite part

Port of the exact finite half of the TFQM Hilbert-lift construction
(TFQ-1021, `code/rust/src/qm/hilbert_lift_completion.rs`). Everything here is a
statement about finitely many integer or constructive-rational coordinates.

* Zero padding `embed : (Fin n → Int) → (Fin m → Int)` for `n ≤ m` preserves the
  `ℓ²` form, is injective, is the identity at `n = m`, and composes
  (`embed_comp`): the finite stages form a directed system whose canonical maps
  into the finitely supported sequences form a cocone (`ofFin_embed`).
* Finite Cauchy-Schwarz over `Int`, proved through an explicit Lagrange
  identity (`lagrange_identity`).
* Bessel-type truncation: the squared mass of a truncation is at most the full
  mass, and the tail is exactly the difference.
* The norm chain `sup² ≤ ℓ²² ≤ ℓ¹²` for finite integer vectors.
* The harmonic witness over the constructive rationals `Q`
  (`FiniteHermitianization.Q`): the truncations `h_n = (1, 1/2, …, 1/n, 0, …)`
  satisfy `‖h_m - h_n‖₂² + 1/m ≤ 1/n` for `1 ≤ n ≤ m`, while
  `‖h_{2n} - h_n‖₁ ≥ 1/2`. So the sequence is `ℓ²`-Cauchy with modulus
  `k ↦ k + 1` and not `ℓ¹`-Cauchy.

Out of scope: the continuum completion itself (the Hilbert space, the scalar
field `ℝ` or `ℂ`, and the identification of the `ℓ²` uniformity); that is left
to an open obligation. Lean core only, no Mathlib, no `Classical.choice`.
-/

namespace WitnessedDifference.HilbertLiftCompletion

open WitnessedDifference.FiniteHermitianization (Q RawRat int_sq_nonneg)

set_option linter.unusedSimpArgs false

macro "lift_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add] at *; try omega))

/-! ## Finite integer sums -/

/-- `isum n f = f 0 + … + f (n-1)` over `Int`. -/
def isum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => isum n f + f n

/-- Sums agree when the summands agree below the length. -/
theorem isum_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    isum n f = isum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [isum]
      rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-- A sum of length `n + k` splits into its first `n` terms and the next `k`. -/
theorem isum_split (n k : Nat) (f : Nat → Int) :
    isum (n + k) f = isum n f + isum k (fun j => f (n + j)) := by
  induction k with
  | zero => simp [isum]
  | succ k ih =>
      rw [show n + (k + 1) = (n + k) + 1 by omega]
      simp only [isum]
      rw [ih]
      omega

/-- A sum of terms that vanish below the length is zero. -/
theorem isum_eq_zero {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → f i = 0) :
    isum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [isum]
      rw [ih (fun i hi => h i (by omega)), h n (by omega)]
      rfl

/-- Terms beyond `n` that vanish do not change the sum. -/
theorem isum_extend {n m : Nat} {f : Nat → Int} (hnm : n ≤ m)
    (h : ∀ i, n ≤ i → f i = 0) : isum m f = isum n f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [isum_split, isum_eq_zero (fun j _ => h (n + j) (by omega))]
  omega

/-- A sum of nonnegative terms is nonnegative. -/
theorem isum_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ isum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
      simp only [isum]
      have := ih (fun i hi => h i (by omega))
      have := h n (by omega)
      omega

/-! ## The finite stages and zero padding -/

/-- A stage vector read as a sequence: coordinates `≥ n` are zero. -/
def ext {n : Nat} (x : Fin n → Int) : Nat → Int :=
  fun i => if h : i < n then x ⟨i, h⟩ else 0

/-- The exact `ℓ²` form on the stage `Fin n → Int`. -/
def finInner {n : Nat} (x y : Fin n → Int) : Int :=
  isum n (fun i => ext x i * ext y i)

/-- The `ℓ²` form on sequences, read on the first `N` coordinates. -/
def seqInner (N : Nat) (f g : Nat → Int) : Int :=
  isum N (fun i => f i * g i)

/-- Zero padding from the stage `n` to the stage `m ≥ n`. -/
def embed {n m : Nat} (_h : n ≤ m) (x : Fin n → Int) : Fin m → Int :=
  fun i => ext x i.val

/-- Zero padding by `k` coordinates, from `n` to `n + k`. -/
def pad {n : Nat} (k : Nat) (x : Fin n → Int) : Fin (n + k) → Int :=
  embed (Nat.le_add_right n k) x

/-- The canonical map of a stage into the finitely supported sequences. -/
def ofFin {n : Nat} (x : Fin n → Int) : Nat → Int := ext x

/-- A stage vector vanishes at every coordinate at or beyond its stage. -/
theorem ext_ge {n : Nat} (x : Fin n → Int) {i : Nat} (hi : n ≤ i) : ext x i = 0 := by
  simp only [ext]
  rw [dif_neg (by omega)]

/-- Cocone: padding a stage vector and then reading it as a sequence gives the
same sequence as reading the original vector. -/
theorem ofFin_embed {n m : Nat} (h : n ≤ m) (x : Fin n → Int) :
    ofFin (embed h x) = ofFin x := by
  funext i
  simp only [ofFin, ext, embed]
  by_cases hi : i < m
  · rw [dif_pos hi]
  · rw [dif_neg hi, dif_neg (by omega)]

/-- The stage form is the sequence form of the canonical images, on any window
`N ≥ n`. -/
theorem finInner_eq_seqInner {n N : Nat} (hN : n ≤ N) (x y : Fin n → Int) :
    finInner x y = seqInner N (ofFin x) (ofFin y) := by
  simp only [finInner, seqInner, ofFin]
  symm
  apply isum_extend hN
  intro i hi
  rw [ext_ge x hi, Int.zero_mul]

/-- Zero padding from `n` to any `m ≥ n` is an isometric embedding for the
`ℓ²` form. -/
theorem embed_isometry {n m : Nat} (h : n ≤ m) (x y : Fin n → Int) :
    finInner (embed h x) (embed h y) = finInner x y := by
  rw [finInner_eq_seqInner (Nat.le_refl m), finInner_eq_seqInner h,
    ofFin_embed, ofFin_embed]

/-- Zero padding by `k` coordinates preserves the `ℓ²` form. -/
theorem pad_isometry {n : Nat} (k : Nat) (x y : Fin n → Int) :
    finInner (pad k x) (pad k y) = finInner x y :=
  embed_isometry _ x y

/-- Zero padding from a stage to itself is the identity. -/
theorem embed_refl {n : Nat} (x : Fin n → Int) : embed (Nat.le_refl n) x = x := by
  funext i
  simp only [embed, ext]
  rw [dif_pos i.isLt]

/-- Zero padding composes: padding `n → m` and then `m → p` is padding `n → p`
(the directed-system law). -/
theorem embed_comp {n m p : Nat} (h1 : n ≤ m) (h2 : m ≤ p) (x : Fin n → Int) :
    embed h2 (embed h1 x) = embed (Nat.le_trans h1 h2) x := by
  funext i
  simp only [embed]
  have := congrFun (ofFin_embed h1 x) i.val
  simpa only [ofFin] using this

/-- Padding by `k` and then by `j` is padding by `k + j`, up to the stage
index `n + k + j = n + (k + j)`. -/
theorem pad_pad {n : Nat} (k j : Nat) (x : Fin n → Int) :
    ofFin (pad j (pad k x)) = ofFin (pad (k + j) x) := by
  simp only [pad, ofFin_embed]

/-- Zero padding is injective. -/
theorem embed_injective {n m : Nat} (h : n ≤ m) {x y : Fin n → Int}
    (hxy : embed h x = embed h y) : x = y := by
  funext i
  have := congrFun hxy ⟨i.val, by omega⟩
  simp only [embed, ext] at this
  rwa [dif_pos i.isLt, dif_pos i.isLt] at this

/-! ## Finite Cauchy-Schwarz -/

/-- The Lagrange row: `Σ_{i<k} (a_i v - u b_i)² = A v² + u² B - 2 u v C`. -/
theorem lagrange_row (k : Nat) (a b : Nat → Int) (u v : Int) :
    isum k (fun i => (a i * v - u * b i) * (a i * v - u * b i)) =
      isum k (fun i => a i * a i) * (v * v) + u * u * isum k (fun i => b i * b i) -
        (u * v * isum k (fun i => a i * b i) + u * v * isum k (fun i => a i * b i)) := by
  induction k with
  | zero => simp [isum]
  | succ k ih =>
      simp only [isum]
      rw [ih]
      lift_ring

/-- Lagrange identity: `(Σ a²)(Σ b²) - (Σ ab)² = Σ_{i<j<n} (a_i b_j - a_j b_i)²`. -/
theorem lagrange_identity (n : Nat) (a b : Nat → Int) :
    isum n (fun i => a i * a i) * isum n (fun i => b i * b i) -
        isum n (fun i => a i * b i) * isum n (fun i => a i * b i) =
      isum n (fun j => isum j (fun i => (a i * b j - a j * b i) * (a i * b j - a j * b i))) := by
  induction n with
  | zero => simp [isum]
  | succ n ih =>
      simp only [isum]
      rw [← ih, lagrange_row]
      lift_ring

/-- Finite Cauchy-Schwarz over `Int`: `(Σ a_i b_i)² ≤ (Σ a_i²)(Σ b_i²)`. -/
theorem cauchy_schwarz (n : Nat) (a b : Nat → Int) :
    isum n (fun i => a i * b i) * isum n (fun i => a i * b i) ≤
      isum n (fun i => a i * a i) * isum n (fun i => b i * b i) := by
  have h := lagrange_identity n a b
  have hnn : 0 ≤ isum n (fun j => isum j (fun i =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    isum_nonneg (fun j _ => isum_nonneg (fun i _ => int_sq_nonneg _))
  omega

/-- Cauchy-Schwarz on a finite stage. -/
theorem finInner_cauchy_schwarz {n : Nat} (x y : Fin n → Int) :
    finInner x y * finInner x y ≤ finInner x x * finInner y y :=
  cauchy_schwarz n (ext x) (ext y)

/-! ## Bessel-type truncation -/

/-- Truncation of a sequence to its first `k` coordinates. -/
def trunc (k : Nat) (f : Nat → Int) : Nat → Int :=
  fun i => if i < k then f i else 0

/-- The full squared mass on `k + t` coordinates is the truncated mass plus the
tail mass `Σ_{j<t} f(k+j)²`. -/
theorem bessel_split (k t : Nat) (f : Nat → Int) :
    seqInner (k + t) f f =
      seqInner (k + t) (trunc k f) (trunc k f) + isum t (fun j => f (k + j) * f (k + j)) := by
  simp only [seqInner]
  rw [isum_split, isum_split]
  have h1 : isum k (fun i => trunc k f i * trunc k f i) = isum k (fun i => f i * f i) :=
    isum_congr (fun i hi => by simp only [trunc]; rw [if_pos hi])
  have h2 : isum t (fun j => trunc k f (k + j) * trunc k f (k + j)) = 0 :=
    isum_eq_zero (fun j _ => by simp only [trunc]; rw [if_neg (by omega)]; rfl)
  rw [h1, h2]
  omega

/-- Bessel-type inequality: truncation does not increase the squared mass. -/
theorem bessel_truncation (k t : Nat) (f : Nat → Int) :
    seqInner (k + t) (trunc k f) (trunc k f) ≤ seqInner (k + t) f f := by
  rw [bessel_split k t f]
  have : 0 ≤ isum t (fun j => f (k + j) * f (k + j)) :=
    isum_nonneg (fun j _ => int_sq_nonneg _)
  omega

/-- The squared distance from a sequence to its truncation is exactly the tail
mass, the difference of the two squared masses. -/
theorem truncation_tail (k t : Nat) (f : Nat → Int) :
    seqInner (k + t) (fun i => f i - trunc k f i) (fun i => f i - trunc k f i) =
      seqInner (k + t) f f - seqInner (k + t) (trunc k f) (trunc k f) := by
  have hs := bessel_split k t f
  simp only [seqInner] at hs ⊢
  rw [isum_split]
  have h1 : isum k (fun i => (f i - trunc k f i) * (f i - trunc k f i)) = 0 :=
    isum_eq_zero (fun i hi => by simp only [trunc]; rw [if_pos hi]; simp)
  have h2 : isum t (fun j => (f (k + j) - trunc k f (k + j)) * (f (k + j) - trunc k f (k + j))) =
      isum t (fun j => f (k + j) * f (k + j)) :=
    isum_congr (fun j _ => by simp only [trunc]; rw [if_neg (by omega)]; simp)
  rw [h1, h2]
  omega

/-! ## The norm chain `sup² ≤ ℓ²² ≤ ℓ¹²` -/

/-- Integer absolute value. -/
def absI (x : Int) : Int := if 0 ≤ x then x else -x

/-- The integer absolute value is nonnegative. -/
theorem absI_nonneg (x : Int) : 0 ≤ absI x := by
  simp only [absI]; split <;> omega

/-- The square of the absolute value is the square: `|x|·|x| = x·x`. -/
theorem absI_mul_self (x : Int) : absI x * absI x = x * x := by
  simp only [absI]; split
  · rfl
  · rw [Int.neg_mul_neg]

/-- The sup norm of the first `n` coordinates. -/
def supTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => if supTo n f ≤ absI (f n) then absI (f n) else supTo n f

/-- The `ℓ¹` norm of the first `n` coordinates. -/
def l1To (n : Nat) (f : Nat → Int) : Int := isum n (fun i => absI (f i))

/-- The sup norm of finitely many coordinates is nonnegative. -/
theorem supTo_nonneg (n : Nat) (f : Nat → Int) : 0 ≤ supTo n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
      simp only [supTo]; split
      · exact absI_nonneg _
      · exact ih

/-- The square of the sup norm is at most the squared `ℓ²` norm. -/
theorem sup_sq_le_l2_sq (n : Nat) (f : Nat → Int) :
    supTo n f * supTo n f ≤ seqInner n f f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
      simp only [supTo, seqInner, isum] at ih ⊢
      have hsq := int_sq_nonneg (f n)
      have hsum : 0 ≤ isum n (fun i => f i * f i) := isum_nonneg (fun i _ => int_sq_nonneg _)
      split
      · rw [absI_mul_self]; omega
      · omega

/-- The squared `ℓ²` norm is at most the square of the `ℓ¹` norm. -/
theorem l2_sq_le_l1_sq (n : Nat) (f : Nat → Int) :
    seqInner n f f ≤ l1To n f * l1To n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
      simp only [l1To, seqInner, isum] at ih ⊢
      have hL : 0 ≤ isum n (fun i => absI (f i)) := isum_nonneg (fun i _ => absI_nonneg _)
      have hc := Int.mul_nonneg hL (absI_nonneg (f n))
      have ha := absI_mul_self (f n)
      lift_ring

/-- The norm chain `sup² ≤ ℓ²² ≤ ℓ¹²` on the first `n` coordinates. -/
theorem norm_chain (n : Nat) (f : Nat → Int) :
    supTo n f * supTo n f ≤ seqInner n f f ∧ seqInner n f f ≤ l1To n f * l1To n f :=
  ⟨sup_sq_le_l2_sq n f, l2_sq_le_l1_sq n f⟩

/-! ## The harmonic witness over the constructive rationals -/

/-- `frac a d` is the rational `a / (d + 1)`. -/
def frac (a : Int) (d : Nat) : Q :=
  Q.mk ⟨a, (d : Int) + 1, by omega⟩

/-- `recip k` is the rational `1 / (k + 1)`, the `k`-th harmonic coordinate. -/
def recip (k : Nat) : Q := frac 1 k

/-- The rational one half. -/
def half : Q := frac 1 1

/-- `recip k` is the inverse of `k + 1`: `recip k * (k + 1) = 1`. -/
theorem recip_mul (k : Nat) : recip k * Q.ofInt ((k : Int) + 1) = 1 := by
  apply Quotient.sound
  change _ * _ = _ * _
  simp only [RawRat.mul, RawRat.ofInt, Int.ofNat_eq_natCast, Int.natCast_one]
  omega

/-- `half` is the quotient `1 / 2` of the field `Q`. -/
theorem half_eq : half = (1 : Q) / 2 := by
  apply Quotient.sound
  change RawRat.equiv _ _
  decide

/-- Order on fractions is cross multiplication: `a/(d+1) ≤ b/(e+1)` iff `a(e+1) ≤ b(d+1)`. -/
theorem frac_le_iff (a b : Int) (d e : Nat) :
    frac a d ≤ frac b e ↔ a * ((e : Int) + 1) ≤ b * ((d : Int) + 1) := Iff.rfl

/-- Fractions with the same denominator add numerators. -/
theorem frac_add (a b : Int) (d : Nat) : frac a d + frac b d = frac (a + b) d := by
  apply Quotient.sound
  change _ * _ = _ * _
  simp only [RawRat.add]
  lift_ring

/-- A zero numerator gives the rational zero. -/
theorem frac_zero (d : Nat) : frac 0 d = 0 := by
  apply Quotient.sound
  change _ * _ = _ * _
  simp only [RawRat.ofInt, Int.ofNat_eq_natCast, Int.natCast_zero, Int.zero_mul]

/-- Every harmonic coordinate `1/(k+1)` is nonnegative. -/
theorem recip_nonneg (k : Nat) : (0 : Q) ≤ recip k := by
  rw [← frac_zero k, recip, frac_le_iff]
  omega

/-- `recip` is antitone: larger index, smaller coordinate. -/
theorem recip_antitone {j k : Nat} (h : j ≤ k) : recip k ≤ recip j := by
  rw [recip, recip, frac_le_iff]
  omega

/-- The one-step telescoping bound `1/(q+2)² + 1/(q+2) ≤ 1/(q+1)`. -/
theorem recip_step (q : Nat) : recip (q + 1) * recip (q + 1) + recip (q + 1) ≤ recip q := by
  change RawRat.le _ _
  simp only [RawRat.le, RawRat.add, RawRat.mul, Int.natCast_add, Int.natCast_one]
  have hy : 0 ≤ (q : Int) := Int.natCast_nonneg q
  generalize (q : Int) = y at hy ⊢
  lift_ring

/-- Finite sums over `Q`. -/
def qsum : Nat → (Nat → Q) → Q
  | 0, _ => 0
  | n + 1, f => qsum n f + f n

/-- Rational sums agree when the summands agree below the length. -/
theorem qsum_congr {n : Nat} {f g : Nat → Q} (h : ∀ i, i < n → f i = g i) :
    qsum n f = qsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [qsum]
      rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-- A rational sum of terms that vanish below the length is zero. -/
theorem qsum_eq_zero {n : Nat} {f : Nat → Q} (h : ∀ i, i < n → f i = 0) :
    qsum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [qsum]
      rw [ih (fun i hi => h i (by omega)), h n (by omega), Q.add_zero]

/-- A rational sum of length `n + k` splits into its first `n` terms and the next `k`. -/
theorem qsum_split (n k : Nat) (f : Nat → Q) :
    qsum (n + k) f = qsum n f + qsum k (fun j => f (n + j)) := by
  induction k with
  | zero => simp only [qsum]; rw [Nat.add_zero, Q.add_zero]
  | succ k ih =>
      rw [show n + (k + 1) = (n + k) + 1 by omega]
      simp only [qsum]
      rw [ih, Q.add_assoc]

/-- The `n`-th truncation of the harmonic vector: `h_n i = 1/(i+1)` for `i < n`,
and `0` otherwise. -/
def harm (n : Nat) : Nat → Q := fun i => if i < n then recip i else 0

/-- Squared `ℓ²` distance on the first `N` coordinates, over `Q`. -/
def qsqdist (N : Nat) (f g : Nat → Q) : Q :=
  qsum N (fun i => (f i - g i) * (f i - g i))

/-- Absolute value on `Q`. -/
def qabs (a : Q) : Q := if 0 ≤ a then a else -a

/-- `ℓ¹` distance on the first `N` coordinates, over `Q`. -/
def ql1dist (N : Nat) (f g : Nat → Q) : Q :=
  qsum N (fun i => qabs (f i - g i))

/-- `a - a = 0` in `Q`. -/
theorem q_sub_self (a : Q) : a - a = 0 := by
  rw [Q.sub_eq_add_neg, Q.add_neg_cancel]

/-- `a - 0 = a` in `Q`. -/
theorem q_sub_zero (a : Q) : a - 0 = a := by
  rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]

/-- Below `n` the two truncations agree. -/
theorem harm_diff_lo {n m i : Nat} (hnm : n ≤ m) (hi : i < n) : harm m i - harm n i = 0 := by
  simp only [harm]
  rw [if_pos (by omega), if_pos hi, q_sub_self]

/-- Between `n` and `m` the difference is the harmonic coordinate. -/
theorem harm_diff_mid {n m i : Nat} (hni : n ≤ i) (him : i < m) :
    harm m i - harm n i = recip i := by
  simp only [harm]
  rw [if_pos him, if_neg (by omega), q_sub_zero]

/-- The squared `ℓ²` distance between the truncations `h_{n+k}` and `h_n` is the
tail sum `Σ_{j<k} 1/(n+j+1)²`. -/
theorem qsqdist_harm (n k : Nat) :
    qsqdist (n + k) (harm (n + k)) (harm n) =
      qsum k (fun j => recip (n + j) * recip (n + j)) := by
  simp only [qsqdist]
  rw [qsum_split, qsum_eq_zero (fun i hi => by
      rw [harm_diff_lo (by omega) hi, Q.zero_mul]), Q.zero_add]
  exact qsum_congr (fun j hj => by rw [harm_diff_mid (by omega) (by omega)])

/-- The `ℓ¹` distance between `h_{n+k}` and `h_n` is the harmonic difference
`Σ_{j<k} 1/(n+j+1)`. -/
theorem ql1dist_harm (n k : Nat) :
    ql1dist (n + k) (harm (n + k)) (harm n) = qsum k (fun j => recip (n + j)) := by
  simp only [ql1dist]
  rw [qsum_split, qsum_eq_zero (fun i hi => by
      rw [harm_diff_lo (by omega) hi]; simp only [qabs]
      rw [if_pos (WitnessedDifference.ConstructiveRationalHost.le_refl 0)]), Q.zero_add]
  exact qsum_congr (fun j hj => by
    rw [harm_diff_mid (by omega) (by omega)]; simp only [qabs]
    rw [if_pos (recip_nonneg _)])

/-- Adding the same rational on the left preserves `≤`. -/
theorem q_add_le_add_left {a b : Q} (c : Q) (h : a ≤ b) : c + a ≤ c + b := by
  rw [Q.add_comm c a, Q.add_comm c b]
  exact (Lean.Grind.OrderedAdd.add_le_left_iff c).mp h

/-- Telescoping tail bound: `Σ_{j<k} 1/(p+2+j)² + 1/(p+k+1) ≤ 1/(p+1)`. -/
theorem harmonic_tail_bound (p k : Nat) :
    qsum k (fun j => recip (p + 1 + j) * recip (p + 1 + j)) + recip (p + k) ≤ recip p := by
  induction k with
  | zero =>
      simp only [qsum]
      rw [Q.zero_add, Nat.add_zero]
      exact WitnessedDifference.ConstructiveRationalHost.le_refl _
  | succ k ih =>
      simp only [qsum]
      rw [show p + 1 + k = (p + k) + 1 by omega, show p + (k + 1) = (p + k) + 1 by omega,
        Q.add_assoc]
      exact WitnessedDifference.ConstructiveRationalHost.le_trans
        (q_add_le_add_left _ (recip_step (p + k))) ih

/-- The harmonic `ℓ²` bound: for `1 ≤ n ≤ m`,
`‖h_m - h_n‖₂² + 1/m ≤ 1/n`. -/
theorem harmonic_sqdist_tail (n m : Nat) (hn : 1 ≤ n) (hnm : n ≤ m) :
    qsqdist m (harm m) (harm n) + recip (m - 1) ≤ recip (n - 1) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [qsqdist_harm, Nat.add_comm 1 p,
    show p + 1 + k - 1 = p + k by omega, show p + 1 - 1 = p by omega]
  exact harmonic_tail_bound p k

/-- The same bound in subtraction form: `‖h_m - h_n‖₂² ≤ 1/n - 1/m`. -/
theorem harmonic_sqdist_le_sub (n m : Nat) (hn : 1 ≤ n) (hnm : n ≤ m) :
    qsqdist m (harm m) (harm n) ≤ recip (n - 1) - recip (m - 1) := by
  have h := (Lean.Grind.OrderedAdd.add_le_left_iff (-recip (m - 1))).mp
    (harmonic_sqdist_tail n m hn hnm)
  rwa [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, ← Q.sub_eq_add_neg] at h

/-- `ℓ²`-Cauchy with modulus `k ↦ k + 1`: all truncations from stage `M ≥ 1` on
are within squared distance `1/M` of each other. -/
theorem harmonic_l2_cauchy (M n m : Nat) (hM : 1 ≤ M) (hMn : M ≤ n) (hnm : n ≤ m) :
    qsqdist m (harm m) (harm n) ≤ recip (M - 1) := by
  have h := harmonic_sqdist_tail n m (by omega) hnm
  have h0 : qsqdist m (harm m) (harm n) ≤ qsqdist m (harm m) (harm n) + recip (m - 1) := by
    have := q_add_le_add_left (qsqdist m (harm m) (harm n)) (recip_nonneg (m - 1))
    rwa [Q.add_zero] at this
  exact WitnessedDifference.ConstructiveRationalHost.le_trans h0
    (WitnessedDifference.ConstructiveRationalHost.le_trans h (recip_antitone (by omega)))

/-- Lower bound for the harmonic block: `Σ_{i<j} 1/(n+i+1) ≥ j/(2n)` for `j ≤ n`. -/
theorem harmonic_block_ge (p j : Nat) (hj : j ≤ p + 1) :
    frac (j : Int) (p + p + 1) ≤ qsum j (fun i => recip (p + 1 + i)) := by
  induction j with
  | zero =>
      rw [Int.natCast_zero, frac_zero]
      exact WitnessedDifference.ConstructiveRationalHost.le_refl _
  | succ j ih =>
      simp only [qsum]
      have hstep : frac 1 (p + p + 1) ≤ recip (p + 1 + j) := by
        rw [recip, frac_le_iff]; omega
      have h1 := (Lean.Grind.OrderedAdd.add_le_left_iff (frac 1 (p + p + 1))).mp (ih (by omega))
      have h2 := q_add_le_add_left (qsum j (fun i => recip (p + 1 + i))) hstep
      rw [frac_add, Int.natCast_add, Int.natCast_one] at *
      exact WitnessedDifference.ConstructiveRationalHost.le_trans h1 h2

/-- The harmonic `ℓ¹` gap: for `n ≥ 1`, `‖h_{2n} - h_n‖₁ ≥ 1/2`. -/
theorem harmonic_l1_gap (n : Nat) (hn : 1 ≤ n) :
    half ≤ ql1dist (n + n) (harm (n + n)) (harm n) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 p, ql1dist_harm]
  have h := harmonic_block_ge p (p + 1) (Nat.le_refl _)
  have he : half = frac ((p + 1 : Nat) : Int) (p + p + 1) := by
    apply Quotient.sound
    change _ * _ = _ * _
    simp only [Int.natCast_add, Int.natCast_one]
    omega
  rw [he]
  exact h

/-- Not `ℓ¹`-Cauchy: past every stage `M ≥ 1` there are two truncations at
`ℓ¹` distance at least `1/2`. -/
theorem harmonic_not_l1_cauchy (M : Nat) (hM : 1 ≤ M) :
    ∃ n m, M ≤ n ∧ n ≤ m ∧ half ≤ ql1dist m (harm m) (harm n) :=
  ⟨M, M + M, Nat.le_refl M, by omega, harmonic_l1_gap M hM⟩

/-- The harmonic witness separates the uniformities: the truncations are
`ℓ²`-Cauchy with modulus `k ↦ k + 1` and are not `ℓ¹`-Cauchy. -/
theorem harmonic_separates_uniformities :
    (∀ M n m, 1 ≤ M → M ≤ n → n ≤ m → qsqdist m (harm m) (harm n) ≤ recip (M - 1)) ∧
    (∀ M, 1 ≤ M → ∃ n m, M ≤ n ∧ n ≤ m ∧ half ≤ ql1dist m (harm m) (harm n)) :=
  ⟨fun M n m hM hMn hnm => harmonic_l2_cauchy M n m hM hMn hnm,
   fun M hM => harmonic_not_l1_cauchy M hM⟩

end WitnessedDifference.HilbertLiftCompletion
