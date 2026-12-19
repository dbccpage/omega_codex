/-
Paper012 Child B: finite QM kernel. Lean core only (v4.33.0), no Mathlib,
no sorry / axiom / admit declarations. Exact Int / Rat only.

Scaling convention: concrete probabilities/amplitudes are Int-scaled
(e.g. [[1,0],[0,1]] at scale 2 is [[1/2,0],[0,1/2]]; amplitudes (3,4)
at scale 5 are (3/5,4/5)). Rat appears only in abstract normalization
identities, because concrete Rat arithmetic does not kernel-reduce
(gcd is well-founded recursion) and native_decide would import an axiom.
-/

namespace Paper012B

/-- Square, kept as a plain product so `omega`/`ac_rfl` see atoms. -/
def sq (a : Int) : Int := a * a

theorem sq_add (x y : Int) : sq (x + y) = sq x + 2 * (x * y) + sq y := by
  unfold sq
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h : x * y + y * x = 2 * (x * y) := by
    rw [Int.mul_comm y x]; omega
  omega

theorem sq_nonneg (a : Int) : 0 ≤ sq a := by
  unfold sq
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ (-a) * (-a) := Int.mul_nonneg (by omega) (by omega)
    rwa [Int.neg_mul_neg] at h2

theorem sq_neg (a : Int) : sq (-a) = sq a := by
  unfold sq; exact Int.neg_mul_neg a a

/-! ## 1. Finite weights: normalization, l1 vs l2/Born, phase loss -/

/-- Abstract normalization: parts summing to a nonzero total normalize to 1.
This is bookkeeping, not a derivation of any weight law. -/
theorem weights_normalize (x y s : Rat) (hs : s ≠ 0) (h : x + y = s) :
    x / s + y / s = 1 := by
  rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, h]
  exact Rat.mul_inv_cancel s hs

/-- Born weights of a 2-amplitude vector normalize, PROVIDED the Born
reading `w_i = a_i^2 / Σ a_j^2` is already supplied. The theorem assumes
the squaring; it does not derive it. -/
theorem born_normalizes (a b : Rat) (h : a * a + b * b ≠ 0) :
    (a * a) / (a * a + b * b) + (b * b) / (a * a + b * b) = 1 := by
  rw [Rat.div_def, Rat.div_def, ← Rat.add_mul]
  exact Rat.mul_inv_cancel _ h

/-- l1 is degree-1 homogeneous and disjointly additive (nonnegative case);
squared-l2 is additive but NOT degree-1 homogeneous. Replica extensivity
therefore selects l1 over squared-l2; it does not select Born weights,
which are a different (quadratic) reading. Concrete (3,4) plus general
scaling failure. -/
theorem l1_homogeneous (a b : Int) : (2 * a + 2 * b) = 2 * (a + b) := by omega

theorem l2sq_not_degree1 (a b : Int) (h : sq a + sq b ≠ 0) :
    sq (2 * a) + sq (2 * b) ≠ 2 * (sq a + sq b) := by
  have h1 : sq (2 * a) = 4 * sq a := by unfold sq; ac_rfl
  have h2 : sq (2 * b) = 4 * sq b := by unfold sq; ac_rfl
  rw [h1, h2]
  intro hc
  apply h
  omega

theorem l1_vs_l2_concrete :
    (3 + 4 = 7) ∧ (sq 3 + sq 4 = 25) ∧
    (6 + 8 = 2 * 7) ∧ (sq 6 + sq 8 = 100) ∧ (sq 6 + sq 8 ≠ 2 * 25) ∧
    (sq 3 + sq 4 + sq 3 + sq 4 = 50) ∧ (50 ≠ (2 * 5) * (2 * 5)) := by
  unfold sq; decide

/-- Representation ≠ derivation, concretely. The weight pair (9,16)/25 is
simultaneously (i) Born weights of amplitudes (3,4)/5 and (ii) plain l1
weights summing to 25. The l1-normalized reading of the same amplitudes
(3,4)/7 is a different weight pair (cross-multiplied). Weights alone do
not select the exponent; the exponent is supplied structure. -/
theorem representation_not_derivation :
    (sq 3 = 9) ∧ (sq 4 = 16) ∧ (9 + 16 = 25) ∧
    (3 * 25 ≠ 9 * 7) ∧ (4 * 25 ≠ 16 * 7) ∧ (3 + 4 = 7) := by
  unfold sq; decide

/-- Normalization also destroys scale: (3,4) and (6,8) have identical
normalized Born weights (cross-multiplied) but different total squared
norms 25 ≠ 100. -/
theorem normalization_loses_scale :
    (sq 3 * 100 = sq 6 * 25) ∧ (sq 4 * 100 = sq 8 * 25) ∧
    (sq 3 + sq 4 = 25) ∧ (sq 6 + sq 8 = 100) := by
  unfold sq; decide

/-- Phase/sign loss: (3,4) and (3,-4) have identical Born weights
componentwise, but different interference `(a+b)^2`: 49 vs 1. Hence the
Born map is not injective and interference is not a function of Born
weights. -/
theorem phase_loss_sign :
    (sq 3 = sq 3) ∧ (sq 4 = sq (-4)) ∧
    (sq (3 + 4) = 49) ∧ (sq (3 + (-4)) = 1) ∧ (49 ≠ 1) := by
  unfold sq; decide

theorem born_not_injective :
    ∃ a b c d : Int, (a, b) ≠ (c, d) ∧ sq a = sq c ∧ sq b = sq d ∧
      sq (a + b) ≠ sq (c + d) :=
  ⟨3, 4, 3, -4, by decide, by unfold sq; decide, by unfold sq; decide,
   by unfold sq; decide⟩

/-- Complex-phase version with Int pairs (re, im): (3,4) and its conjugate
(3,-4) have the same norm-squared 25, but against reference (0,1) the
interference norms differ: 34 vs 18. Phase is invisible in own Born
weight, visible only relative to a reference. -/
theorem phase_loss_conjugate :
    (sq 3 + sq 4 = 25) ∧ (sq 3 + sq (-4) = 25) ∧
    (sq (3 + 0) + sq (4 + 1) = 34) ∧ (sq (3 + 0) + sq (-4 + 1) = 18) ∧
    (34 ≠ 18) := by
  unfold sq; decide

theorem conj_norm_invariant (x y : Int) : sq x + sq (-y) = sq x + sq y := by
  rw [sq_neg]

/-! ## 2. Bell / CHSH, finite and exact -/

def IsPM (a : Int) : Prop := a = 1 ∨ a = -1

def chsh (a0 a1 b0 b1 : Int) : Int := a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1

/-- Local deterministic bound: every ±1 assignment has |CHSH| ≤ 2. -/
theorem chsh_det_bound {a0 a1 b0 b1 : Int}
    (h0 : IsPM a0) (h1 : IsPM a1) (h2 : IsPM b0) (h3 : IsPM b1) :
    -2 ≤ chsh a0 a1 b0 b1 ∧ chsh a0 a1 b0 b1 ≤ 2 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    unfold chsh <;> decide

/-- The bound is tight (not vacuous): both endpoints are attained. -/
theorem chsh_bound_tight : chsh 1 1 1 1 = 2 ∧ chsh (-1) 1 1 1 = -2 := by
  unfold chsh; decide

/-- PR correlators (1,1,1,-1) give CHSH = 4 > 2. -/
theorem pr_chsh : 1 + 1 + 1 - (-1) = 4 ∧ (4 : Int) > 2 := by decide

/-- Finite mixture bound. Pairs are (weight, CHSH value), Int-scaled.
Nonnegative weights and per-term values ≤ 2 give weighted sum ≤ 2·total.
This is the exact model class excluded below: finite nonnegative mixtures
of deterministic local assignments (= nonnegative global tables over the
16 assignments). Nothing is claimed here about model classes not reducible
to this form without further argument. -/
def sumW : List (Int × Int) → Int
  | [] => 0
  | p :: l => p.1 + sumW l

def sumWS : List (Int × Int) → Int
  | [] => 0
  | p :: l => p.1 * p.2 + sumWS l

theorem mixture_bound (l : List (Int × Int))
    (h : ∀ p ∈ l, 0 ≤ p.1 ∧ p.2 ≤ 2) :
    sumWS l ≤ 2 * sumW l := by
  induction l with
  | nil => decide
  | cons p l ih =>
    have hp := h p List.mem_cons_self
    have hl : ∀ q ∈ l, 0 ≤ q.1 ∧ q.2 ≤ 2 :=
      fun q hq => h q (List.mem_cons_of_mem p hq)
    have hih := ih hl
    have hterm : p.1 * p.2 ≤ p.1 * 2 :=
      Int.mul_le_mul_of_nonneg_left hp.2 hp.1
    unfold sumWS sumW
    omega

/-- No nonnegative global table realizes PR CHSH value 4 (scaled): any
finite nonnegative mixture of deterministic local assignments with total
weight N > 0 has weighted CHSH ≠ 4N, indeed ≤ 2N < 4N. -/
theorem no_nonneg_global_pr (l : List (Int × Int)) (N : Int) (hN : 0 < N)
    (hsum : sumW l = N)
    (h : ∀ p ∈ l, 0 ≤ p.1 ∧ ∃ a0 a1 b0 b1 : Int,
      IsPM a0 ∧ IsPM a1 ∧ IsPM b0 ∧ IsPM b1 ∧ p.2 = chsh a0 a1 b0 b1) :
    sumWS l ≤ 2 * N ∧ sumWS l ≠ 4 * N := by
  have h' : ∀ p ∈ l, 0 ≤ p.1 ∧ p.2 ≤ 2 := by
    intro p hp
    obtain ⟨hw, a0, a1, b0, b1, ha0, ha1, hb0, hb1, hval⟩ := h p hp
    exact ⟨hw, hval ▸ (chsh_det_bound ha0 ha1 hb0 hb1).2⟩
  have hb := mixture_bound l h'
  rw [hsum] at hb
  constructor <;> omega

/-- Signed representation exists. Signed weight numerator (×16):
`1 + CHSH(a0,a1,b0,b1)`. On ±1 assignments it is 3 or -1, i.e. the
signed measure is μ = (1+CHSH)/16 ∈ {3/16, -1/16}. -/
def signedW (a0 a1 b0 b1 : Int) : Int := 1 + chsh a0 a1 b0 b1

theorem signedW_values {a0 a1 b0 b1 : Int}
    (h0 : IsPM a0) (h1 : IsPM a1) (h2 : IsPM b0) (h3 : IsPM b1) :
    signedW a0 a1 b0 b1 = 3 ∨ signedW a0 a1 b0 b1 = -1 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    unfold signedW chsh <;> decide

def assignments : List (Int × Int × Int × Int) :=
  [(1,1,1,1),(1,1,1,-1),(1,1,-1,1),(1,1,-1,-1),
   (1,-1,1,1),(1,-1,1,-1),(1,-1,-1,1),(1,-1,-1,-1),
   (-1,1,1,1),(-1,1,1,-1),(-1,1,-1,1),(-1,1,-1,-1),
   (-1,-1,1,1),(-1,-1,1,-1),(-1,-1,-1,1),(-1,-1,-1,-1)]

def sumOver (f : Int × Int × Int × Int → Int) : Int :=
  (assignments.map f).foldl (· + ·) 0

/-- Signed table receipts (×16): total mass 16 (=1), all four PR
correlators reproduced (each weighted sum 16, i.e. E = (1,1,1,-1)),
exactly 8 negative entries summing to -8, i.e. negative mass N = 8/16
= 1/2. Marginal compatibility holds in the signed category; the
obstruction is exactly nonnegativity, nothing else. -/
theorem signed_pr_receipts :
    sumOver (fun t => signedW t.1 t.2.1 t.2.2.1 t.2.2.2) = 16 ∧
    sumOver (fun t => signedW t.1 t.2.1 t.2.2.1 t.2.2.2 * (t.1 * t.2.2.1)) = 16 ∧
    sumOver (fun t => signedW t.1 t.2.1 t.2.2.1 t.2.2.2 * (t.1 * t.2.2.2)) = 16 ∧
    sumOver (fun t => signedW t.1 t.2.1 t.2.2.1 t.2.2.2 * (t.2.1 * t.2.2.1)) = 16 ∧
    sumOver (fun t => signedW t.1 t.2.1 t.2.2.1 t.2.2.2 * (t.2.1 * t.2.2.2)) = -16 ∧
    (assignments.filter (fun t => signedW t.1 t.2.1 t.2.2.1 t.2.2.2 < 0)).length = 8 ∧
    ((assignments.filter (fun t => signedW t.1 t.2.1 t.2.2.1 t.2.2.2 < 0)).map
      (fun t => signedW t.1 t.2.1 t.2.2.1 t.2.2.2)).foldl (· + ·) 0 = -8 := by
  decide

/-- PR probability table at scale 4: entry 2 (=1/2) iff outcome equality
matches `¬(x∧y)`, else 0. Uniform table: entry 1 (=1/4) everywhere.
Both have identical single-party marginals (sum over the other outcome
= 2 at scale 4, i.e. 1/2): marginals are compatible and no-signalling,
yet correlators differ. -/
def prW : Bool → Bool → Bool → Bool → Int
  | x, y, a, b => if (a == b) == !(x && y) then 2 else 0

theorem pr_marginals (x y a : Bool) :
    prW x y a true + prW x y a false = 2 ∧
    prW x y true a + prW x y false a = 2 := by
  cases x <;> cases y <;> cases a <;> decide

theorem uniform_marginals (a : Bool) : (1 : Int) + 1 = 2 ∧ a = a := ⟨by decide, rfl⟩

def signB : Bool → Int
  | true => 1
  | false => -1

def corrNum (w : Bool → Bool → Bool → Bool → Int) (x y : Bool) : Int :=
  signB true * signB true * w x y true true +
  signB true * signB false * w x y true false +
  signB false * signB true * w x y false true +
  signB false * signB false * w x y false false

/-- Correlator numerators (×4): PR gives (4,4,4,-4), CHSH numerator 16
(CHSH = 4); uniform gives (0,0,0,0), CHSH = 0. Same marginals,
different CHSH: a ker collision for the marginal map. -/
theorem pr_vs_uniform_correlators :
    corrNum prW false false = 4 ∧ corrNum prW false true = 4 ∧
    corrNum prW true false = 4 ∧ corrNum prW true true = -4 ∧
    (4 + 4 + 4 - (-4) : Int) = 16 ∧
    corrNum (fun _ _ _ _ => 1) false false = 0 ∧
    corrNum (fun _ _ _ _ => 1) true true = 0 := by
  decide

/-! ## 3. Composition: nonfactorization, orthogonality fence -/

def det2 (a b c d : Int) : Int := a * d - b * c

/-- Every outer product (product table / product amplitude) has det 0. -/
theorem outer_product_det_zero (p q r s : Int) :
    det2 (p * r) (p * s) (q * r) (q * s) = 0 := by
  unfold det2
  have h : (p * r) * (q * s) = (p * s) * (q * r) := by ac_rfl
  omega

/-- Proportional rows also force det 0 (rank ≤ 1 in row form). -/
theorem proportional_rows_det_zero (a b k : Int) :
    det2 a b (k * a) (k * b) = 0 := by
  unfold det2
  have h : a * (k * b) = b * (k * a) := by ac_rfl
  omega

/-- Nonfactorizable concrete table: [[1,0],[0,1]] (scale 2:
[[1/2,0],[0,1/2]], perfectly correlated; also Bell amplitude table up to
scale) has det 1 ≠ 0, hence is not an outer product of any two vectors,
in particular not a product of its marginals. Composition creates
tables the product form cannot reach; det ≠ 0 is the exact obstruction
in 2×2. -/
theorem nonfactorizable :
    det2 1 0 0 1 = 1 ∧
    ¬ ∃ p q r s : Int, 1 = p * r ∧ 0 = p * s ∧ 0 = q * r ∧ 1 = q * s := by
  constructor
  · decide
  · rintro ⟨p, q, r, s, h1, h2, h3, h4⟩
    have hd := outer_product_det_zero p q r s
    rw [← h1, ← h2, ← h3, ← h4] at hd
    unfold det2 at hd
    omega

/-- Factorizable tables exist (det criterion is not vacuous):
[[1,2],[2,4]] = (1,2) ⊗ (1,2), det 0. -/
theorem factorizable_witness :
    det2 1 2 2 4 = 0 ∧ (1 : Int) = 1 * 1 ∧ (2 : Int) = 1 * 2 ∧
    (2 : Int) = 2 * 1 ∧ (4 : Int) = 2 * 2 := by decide

/-- Orthogonality necessity (polarization, finite form): a linear map
with columns (a,c), (b,d) preserving squared norm on e1, e2, e1+e2
(at common scale N) must have orthogonal columns a·b + c·d = 0.
Three test vectors suffice in 2D; all-vectors preservation is more
than enough. -/
theorem orthogonal_necessity {a b c d N : Int}
    (h1 : sq a + sq c = N) (h2 : sq b + sq d = N)
    (h3 : sq (a + b) + sq (c + d) = 2 * N) :
    a * b + c * d = 0 := by
  rw [sq_add, sq_add] at h3
  omega

/-- Orthogonality sufficiency: orthonormal columns (scale 1) preserve
squared norm for every vector. So under the all-vectors norm-preservation
demand, orthogonality is necessary AND sufficient — not a convenience. -/
theorem orthogonal_sufficiency {a b c d : Int}
    (h1 : sq a + sq c = 1) (h2 : sq b + sq d = 1) (h3 : a * b + c * d = 0)
    (x y : Int) :
    sq (a * x + b * y) + sq (c * x + d * y) = sq x + sq y := by
  rw [sq_add, sq_add]
  have e1 : sq (a * x) = sq a * sq x := by unfold sq; ac_rfl
  have e2 : sq (b * y) = sq b * sq y := by unfold sq; ac_rfl
  have e3 : sq (c * x) = sq c * sq x := by unfold sq; ac_rfl
  have e4 : sq (d * y) = sq d * sq y := by unfold sq; ac_rfl
  have e5 : (a * x) * (b * y) = (a * b) * (x * y) := by ac_rfl
  have e6 : (c * x) * (d * y) = (c * d) * (x * y) := by ac_rfl
  have g1 : sq a * sq x + sq c * sq x = sq x := by
    have : (sq a + sq c) * sq x = sq x := by rw [h1]; exact Int.one_mul _
    rwa [Int.add_mul] at this
  have g2 : sq b * sq y + sq d * sq y = sq y := by
    have : (sq b + sq d) * sq y = sq y := by rw [h2]; exact Int.one_mul _
    rwa [Int.add_mul] at this
  have g3 : (a * b) * (x * y) + (c * d) * (x * y) = 0 := by
    have : (a * b + c * d) * (x * y) = 0 := by rw [h3]; exact Int.zero_mul _
    rwa [Int.add_mul] at this
  rw [e1, e2, e3, e4, e5, e6]
  omega

/-- Nontrivial orthogonal example exists at scale 25: columns (3,4),
(-4,3) (the 3-4-5 rotation, scaled). -/
theorem orthogonal_witness :
    sq 3 + sq 4 = 25 ∧ sq (-4) + sq 3 = 25 ∧ 3 * (-4) + 4 * 3 = 0 := by
  unfold sq; decide

/-- Fence: preserving weights in ONE basis does not force orthogonality.
diag(1,2) preserves the first Born weight x² for every input, yet does
not preserve norm ((0,1) ↦ squared norm 4 ≠ 1) and is not orthogonal.
Orthogonality is forced by all-vectors/all-bases preservation, not by
single-basis weight bookkeeping. -/
theorem one_basis_weights_not_orthogonal :
    (∀ x _y : Int, sq x = sq x) ∧ sq 0 + sq (2 * 1) ≠ sq 0 + sq 1 ∧
    sq 1 + sq 0 = 1 ∧ sq 0 + sq 2 ≠ 1 := by
  refine ⟨fun x _y => rfl, ?_, ?_, ?_⟩ <;> unfold sq <;> decide

/-- Sign flip diag(1,-1) preserves BOTH computational-basis Born weights
for every input, yet changes interference (1+1)²=4 vs (1-1)²=0. Even
full single-basis weight preservation does not determine the dynamics;
phase structure is additional supplied data. -/
theorem sign_flip_preserves_weights_not_interference :
    (∀ x y : Int, sq x = sq x ∧ sq (-y) = sq y) ∧
    sq (1 + 1) = 4 ∧ sq (1 + (-1)) = 0 := by
  refine ⟨fun x y => ⟨rfl, sq_neg y⟩, ?_, ?_⟩ <;> unfold sq <;> decide

/-! ## 4. Unification: correspondence obstruction = ker p ⊄ ker d -/

/-- Common form. If a report map `p` collides on x,y while a demand map
`d` separates them (ker p ⊄ ker d, witnessed), then no postprocessing
decoder f with d = f ∘ p exists. Postprocessing cannot separate a
collision. -/
theorem collision_blocks_decoder {α β γ : Type} {p : α → β} {d : α → γ}
    {x y : α} (hp : p x = p y) (hd : d x ≠ d y) :
    ¬ ∃ f : β → γ, ∀ z, d z = f (p z) := by
  rintro ⟨f, hf⟩
  apply hd
  rw [hf x, hf y, hp]

/-- Conversely a decoder forces ker p ⊆ ker d. (The reverse implication,
ker inclusion ⇒ decoder, needs choice/indefinite description and is NOT
claimed in this core-only, axiom-free module.) -/
theorem decoder_implies_ker {α β γ : Type} {p : α → β} {d : α → γ}
    (h : ∃ f : β → γ, ∀ z, d z = f (p z)) :
    ∀ x y, p x = p y → d x = d y := by
  obtain ⟨f, hf⟩ := h
  intro x y hp
  rw [hf x, hf y, hp]

theorem postprocessing_cannot_separate {α β γ δ : Type}
    {p : α → β} {d : α → γ} {x y : α} (hp : p x = p y) (hd : d x ≠ d y)
    (g : β → δ) : g (p x) = g (p y) ∧ d x ≠ d y :=
  ⟨by rw [hp], hd⟩

/-- Vacuity control: decoders DO exist when there is no collision
(p = d = id). The obstruction theorem is not vacuous. -/
theorem decoder_exists_witness :
    ∃ f : Int → Int, ∀ _z, _z = f _z := ⟨fun z => z, fun _z => rfl⟩

/-- Instance 1 (interference): p = Born weight pair, d = interference.
Collision (3,4) vs (3,-4); invariant separating them is the cross term
2ab: 24 vs -24. -/
theorem interference_collision :
    (sq 3, sq 4) = (sq 3, sq (-4)) ∧ sq (3 + 4) ≠ sq (3 + (-4)) ∧
    2 * (3 * 4) = 24 ∧ 2 * (3 * (-4)) = -24 := by
  unfold sq; decide

/-- Instance 2 (Bell): p = single-party marginals, d = CHSH. PR and
uniform tables share marginals (pr_marginals / uniform_marginals) but
CHSH numerators 16 vs 0. Separating invariant: CHSH value, equivalently
negative mass N = 1/2 vs 0 for a global table. -/
theorem bell_collision :
    (∀ x y a : Bool, prW x y a true + prW x y a false = 2) ∧
    corrNum prW false false + corrNum prW false true +
      corrNum prW true false - corrNum prW true true = 16 ∧
    corrNum (fun _ _ _ _ => 1) false false + corrNum (fun _ _ _ _ => 1) false true +
      corrNum (fun _ _ _ _ => 1) true false - corrNum (fun _ _ _ _ => 1) true true = 0 := by
  refine ⟨fun x y a => (pr_marginals x y a).1, ?_, ?_⟩ <;> decide

/-- Instance 3 (Schur/determinant): p = diagonal of [[2,t],[t,2]],
d = determinant (Schur complement is det/2). t=0 vs t=1: same diagonal
(2,2), det 4 vs 3. Separating invariant: off-diagonal coupling t,
read out by det/Schur complement. -/
theorem schur_collision :
    ((2, 2) : Int × Int) = (2, 2) ∧ det2 2 0 0 2 = 4 ∧ det2 2 1 1 2 = 3 ∧
    (4 : Int) ≠ 3 := by
  unfold det2; decide

/-- The three obstructions share the ker form but are NOT identical:
their separating invariants and realizability status differ.
Interference: both sides are legitimate amplitudes with nonnegative
Born weights. Schur: both sides have positive diagonal and positive
det (both PSD in the 2×2 sense). Bell: the PR side has NO nonnegative
global realization at all (no_nonneg_global_pr), while the uniform side
does. A ker collision (non-recoverability) is strictly weaker than
Bell nonexistence; identifying them would erase exactly this. -/
theorem obstructions_not_identical :
    (0 ≤ sq 3 ∧ 0 ≤ sq 4 ∧ 0 ≤ sq (-4)) ∧
    (0 < det2 2 0 0 2 ∧ 0 < det2 2 1 1 2) ∧
    ((4 : Int) > 2) ∧
    (∀ (l : List (Int × Int)) (N : Int), 0 < N → sumW l = N →
      (∀ p ∈ l, 0 ≤ p.1 ∧ ∃ a0 a1 b0 b1 : Int,
        IsPM a0 ∧ IsPM a1 ∧ IsPM b0 ∧ IsPM b1 ∧ p.2 = chsh a0 a1 b0 b1) →
      sumWS l ≠ 4 * N) := by
  refine ⟨⟨sq_nonneg 3, sq_nonneg 4, sq_nonneg (-4)⟩, ?_, by decide, ?_⟩
  · unfold det2; decide
  · intro l N hN hsum h
    exact (no_nonneg_global_pr l N hN hsum h).2

end Paper012B

#print axioms Paper012B.weights_normalize
#print axioms Paper012B.born_normalizes
#print axioms Paper012B.l2sq_not_degree1
#print axioms Paper012B.born_not_injective
#print axioms Paper012B.chsh_det_bound
#print axioms Paper012B.mixture_bound
#print axioms Paper012B.no_nonneg_global_pr
#print axioms Paper012B.signed_pr_receipts
#print axioms Paper012B.pr_marginals
#print axioms Paper012B.outer_product_det_zero
#print axioms Paper012B.nonfactorizable
#print axioms Paper012B.orthogonal_necessity
#print axioms Paper012B.orthogonal_sufficiency
#print axioms Paper012B.collision_blocks_decoder
#print axioms Paper012B.decoder_implies_ker
#print axioms Paper012B.obstructions_not_identical
