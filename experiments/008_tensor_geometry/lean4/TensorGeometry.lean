/-
  TensorGeometry.lean

  Finite, checkable core of the tensor-geometry assessment, over `Int`.
  Lean 4 core only: no Mathlib, no `sorry` / `admit` / `axiom` /
  `native_decide`. Every theorem below is proved by explicit
  decompositions, entry arguments, or `decide` on concrete entries.

  Contents:
  * order-3 tensors as functions, rank-1 tensors, decompositions as lists
    of rank-1 terms, and `RankLE T r` ("T has a decomposition with at
    most r terms"), the finite content of the post's `R(T) ≤ r`;
  * the matrix multiplication tensor `M2`, exactly as displayed in the
    post (formula form; agreement with the post's printed NumPy array is
    checked in `../code/checks.py`, check (i));
  * Strassen's 7-term decomposition as printed in the post, giving
    `RankLE M2 7`, and entry arguments giving `¬ RankLE M2 1` and
    `¬ RankLE M2 0`;
  * the diagonal tensor `D3 2`: `RankLE (D3 2) 2`, `¬ RankLE (D3 2) 1`;
  * the Kronecker product on product index types and submultiplicativity
    of `RankLE`, hence `RankLE (kron M2 M2) 49`;
  * the wire product: `W4`, the flattening (under the post's own
    row-major convention) of `D_{A,B}(2) ⊗ D_{B,C}(2) ⊗ D_{A,C}(2)`,
    satisfies `W4 ≠ M2` (entry witness), while the permuted identity
    `W4 a b c = M2 (bitswap a) b (bitswap c)` does hold — the identity
    printed in the post is false as stated and true only after a
    within-axis coordinate permutation the post does not state.
-/

/-- An order-3 tensor over `Int` with index types `α`, `β`, `γ`. -/
def Tensor3 (α β γ : Type) : Type := α → β → γ → Int

/-- A rank-1 tensor: the outer product of three vectors. -/
def rankOne {α β γ : Type} (u : α → Int) (v : β → Int) (w : γ → Int) :
    Tensor3 α β γ :=
  fun i j k => u i * v j * w k

/-- The tensor presented by a list of rank-1 terms. -/
def sumList {α β γ : Type} :
    List ((α → Int) × (β → Int) × (γ → Int)) → Tensor3 α β γ
  | [] => fun _ _ _ => 0
  | (u, v, w) :: l => fun i j k => u i * v j * w k + sumList l i j k

/-- `RankLE T r`: `T` is a sum of at most `r` rank-1 tensors.
    This is the finite content of the post's `R(T) ≤ r`. -/
def RankLE {α β γ : Type} (T : Tensor3 α β γ) (r : Nat) : Prop :=
  ∃ l, l.length ≤ r ∧ T = sumList l

theorem RankLE_mono {α β γ : Type} {T : Tensor3 α β γ} {r r' : Nat}
    (h : RankLE T r) (hrs : r ≤ r') : RankLE T r' := by
  obtain ⟨l, hl, hT⟩ := h
  exact ⟨l, Nat.le_trans hl hrs, hT⟩

/-- Helper: over `Int`, a product that is zero has a zero factor.
    (Proved from `Int.natAbs` to stay inside Lean core.) -/
theorem int_mul_eq_zero {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have h2 : a.natAbs * b.natAbs = 0 := by
    have h3 := congrArg Int.natAbs h
    rwa [Int.natAbs_mul, Int.natAbs_zero] at h3
  have h4 : a.natAbs = 0 ∨ b.natAbs = 0 := by
    cases hn : a.natAbs with
    | zero => exact Or.inl rfl
    | succ m =>
      cases hk : b.natAbs with
      | zero => exact Or.inr rfl
      | succ n =>
        rw [hn, hk] at h2
        simp [Nat.succ_mul, Nat.mul_succ] at h2
  cases h4 with
  | inl h5 => exact Or.inl (Int.natAbs_eq_zero.mp h5)
  | inr h5 => exact Or.inr (Int.natAbs_eq_zero.mp h5)

/-- Helper: if `x * y * z = 1` over `Int`, every factor is nonzero. -/
theorem ne_zero_of_mul_eq_one {x y z : Int} (h : x * y * z = 1) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hz; rw [hz, Int.zero_mul, Int.zero_mul] at h; exact absurd h (by decide)
  · intro hz; rw [hz, Int.mul_zero, Int.zero_mul] at h; exact absurd h (by decide)
  · intro hz; rw [hz, Int.mul_zero] at h; exact absurd h (by decide)

/-- Case split on `Fin 4`. -/
theorem fin4_cases (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  have h : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by
    have hlt := a.isLt
    omega
  rcases h with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

/-- Case split on `Fin 2`. -/
theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  have h : a.val = 0 ∨ a.val = 1 := by
    have hlt := a.isLt
    omega
  rcases h with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

/-- A vector in `Int^4` given by its four entries. -/
def vec4 (a b c d : Int) : Fin 4 → Int := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-! ## The matrix multiplication tensor `M(2)` -/

/-- `M(2)`, the order-3 tensor encoding multiplication of `2 × 2`
    matrices, in the post's formula form: with `a = (i, j)`,
    `b = (j', k)`, `c = (i', k')` (row-major flattening, as in the
    post's `M(n)` constructor), the entry is `1` iff `j = j'`, `i = i'`
    and `k = k'`. Agreement with the post's printed NumPy array is
    checked in `../code/checks.py`, check (i): 64/64 entries. -/
def M2 : Tensor3 (Fin 4) (Fin 4) (Fin 4) := fun a b c =>
  let i := a.val / 2
  let j := a.val % 2
  let j' := b.val / 2
  let k := b.val % 2
  let i' := c.val / 2
  let k' := c.val % 2
  if j = j' ∧ i = i' ∧ k = k' then 1 else 0

theorem M2_000 : M2 0 0 0 = 1 := by decide
theorem M2_120 : M2 1 2 0 = 1 := by decide
theorem M2_213 : M2 2 1 3 = 1 := by decide
theorem M2_011 : M2 0 1 1 = 1 := by decide
theorem M2_111 : M2 1 1 1 = 0 := by decide
theorem M2_220 : M2 2 2 0 = 0 := by decide

/-- Strassen's decomposition of `M(2)`, transcribed term by term from
    the post (its `e₁, …, e₄` are positions `0, …, 3` here). -/
def strassenTerms : List ((Fin 4 → Int) × (Fin 4 → Int) × (Fin 4 → Int)) :=
  [ (vec4 1 0 0 1,     vec4 1 0 0 1,     vec4 1 0 0 1),
    (vec4 0 0 1 1,     vec4 1 0 0 0,     vec4 0 0 1 (-1)),
    (vec4 1 0 0 0,     vec4 0 1 0 (-1),  vec4 0 1 0 1),
    (vec4 0 0 0 1,     vec4 (-1) 0 1 0, vec4 1 0 1 0),
    (vec4 1 1 0 0,     vec4 0 0 0 1,     vec4 (-1) 1 0 0),
    (vec4 (-1) 0 1 0,  vec4 1 1 0 0,     vec4 0 0 0 1),
    (vec4 0 1 0 (-1),  vec4 0 0 1 1,     vec4 1 0 0 0) ]

/-- The seven Strassen terms sum to `M(2)`: checked entry by entry
    (64 entries, kernel computation via `decide`). -/
theorem strassen_eq : sumList strassenTerms = M2 := by
  funext a b c
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases b with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide

/-- `R(M(2)) ≤ 7`: the finite content of Strassen's bound, hence
    (by the post's recursion argument, which is analysis, not formalized
    here) `ω ≤ log₂ 7`. -/
theorem M2_rank_le_7 : RankLE M2 7 :=
  ⟨strassenTerms, by decide, strassen_eq.symm⟩

/-- `R(M(2)) ≤ 1` is false. Entry argument: a single rank-1 tensor
    `u ⊗ v ⊗ w` agreeing with `M(2)` at `(0,0,0)`, `(1,2,0)`, `(2,1,3)`
    and `(0,1,1)` forces `u 1 ≠ 0`, `v 1 ≠ 0`, `w 1 ≠ 0`, but
    `M(2)` vanishes at `(1,1,1)`. -/
theorem not_rankLE_M2_one : ¬ RankLE M2 1 := by
  rintro ⟨l, hlen, h⟩
  have point : ∀ a b c, M2 a b c = sumList l a b c :=
    fun a b c => by rw [h]
  cases l with
  | nil =>
    have e : M2 0 0 0 = 0 := point 0 0 0
    rw [M2_000] at e
    exact absurd e (by decide)
  | cons x l' =>
    cases l' with
    | nil =>
      obtain ⟨u, v, w⟩ := x
      have e : ∀ a b c, M2 a b c = u a * v b * w c := by
        intro a b c
        have h1 := point a b c
        simpa [sumList] using h1
      have e1 : u 0 * v 0 * w 0 = 1 := by
        have h1 := e 0 0 0; rw [M2_000] at h1; exact h1.symm
      have e2 : u 1 * v 2 * w 0 = 1 := by
        have h1 := e 1 2 0; rw [M2_120] at h1; exact h1.symm
      have e3 : u 2 * v 1 * w 3 = 1 := by
        have h1 := e 2 1 3; rw [M2_213] at h1; exact h1.symm
      have e4 : u 0 * v 1 * w 1 = 1 := by
        have h1 := e 0 1 1; rw [M2_011] at h1; exact h1.symm
      have e5 : u 1 * v 1 * w 1 = 0 := by
        have h1 := e 1 1 1; rw [M2_111] at h1; exact h1.symm
      have hu1 : u 1 ≠ 0 := (ne_zero_of_mul_eq_one e2).1
      have hv1 : v 1 ≠ 0 := (ne_zero_of_mul_eq_one e3).2.1
      have hw1 : w 1 ≠ 0 := (ne_zero_of_mul_eq_one e4).2.2
      cases int_mul_eq_zero e5 with
      | inl h6 =>
        cases int_mul_eq_zero h6 with
        | inl h7 => exact hu1 h7
        | inr h7 => exact hv1 h7
      | inr h6 => exact hw1 h6
    | cons y l'' =>
      simp only [List.length_cons] at hlen
      omega

/-- `R(M(2)) ≤ 0` is false (it follows from the rank-1 case by
    monotonicity). -/
theorem not_rankLE_M2_zero : ¬ RankLE M2 0 := by
  intro h
  exact not_rankLE_M2_one (RankLE_mono h (by decide))

/-! ## The diagonal tensor `D₃(2)` -/

/-- The order-3 diagonal tensor `D₃(n) = ∑ᵢ eᵢ ⊗ eᵢ ⊗ eᵢ` of the post:
    entry `1` on the diagonal, `0` elsewhere. -/
def D3 (n : Nat) : Tensor3 (Fin n) (Fin n) (Fin n) := fun i j k =>
  if i = j ∧ j = k then 1 else 0

/-- The standard basis vector at `a`. -/
def evec {n : Nat} (a : Fin n) : Fin n → Int := fun t => if t = a then 1 else 0

theorem D3_000 : D3 2 0 0 0 = 1 := by decide
theorem D3_111 : D3 2 1 1 1 = 1 := by decide
theorem D3_010 : D3 2 0 1 0 = 0 := by decide

/-- `R(D₃(2)) ≤ 2`, by the two diagonal terms. -/
theorem D3_rank_le_2 : RankLE (D3 2) 2 :=
  ⟨[(evec 0, evec 0, evec 0), (evec 1, evec 1, evec 1)], by decide, by
    funext i j k
    rcases fin2_cases i with rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl <;>
    rcases fin2_cases k with rfl | rfl <;> decide⟩

/-- `R(D₃(2)) ≤ 1` is false. Entry argument: a single rank-1 tensor
    agreeing with `D₃(2)` at `(0,0,0)` and `(1,1,1)` has `v 1 ≠ 0`,
    but it vanishes at `(0,1,0)`, forcing `v 1 = 0`. -/
theorem not_rankLE_D3_one : ¬ RankLE (D3 2) 1 := by
  rintro ⟨l, hlen, h⟩
  have point : ∀ a b c, D3 2 a b c = sumList l a b c :=
    fun a b c => by rw [h]
  cases l with
  | nil =>
    have e : D3 2 0 0 0 = 0 := point 0 0 0
    rw [D3_000] at e
    exact absurd e (by decide)
  | cons x l' =>
    cases l' with
    | nil =>
      obtain ⟨u, v, w⟩ := x
      have e : ∀ a b c, D3 2 a b c = u a * v b * w c := by
        intro a b c
        have h1 := point a b c
        simpa [sumList] using h1
      have e1 : u 0 * v 0 * w 0 = 1 := by
        have h1 := e 0 0 0; rw [D3_000] at h1; exact h1.symm
      have e2 : u 1 * v 1 * w 1 = 1 := by
        have h1 := e 1 1 1; rw [D3_111] at h1; exact h1.symm
      have e3 : u 0 * v 1 * w 0 = 0 := by
        have h1 := e 0 1 0; rw [D3_010] at h1; exact h1.symm
      have hu0 : u 0 ≠ 0 := (ne_zero_of_mul_eq_one e1).1
      have hw0 : w 0 ≠ 0 := (ne_zero_of_mul_eq_one e1).2.2
      have hv1 : v 1 ≠ 0 := (ne_zero_of_mul_eq_one e2).2.1
      cases int_mul_eq_zero e3 with
      | inl h6 =>
        cases int_mul_eq_zero h6 with
        | inl h7 => exact hu0 h7
        | inr h7 => exact hv1 h7
      | inr h6 => exact hw0 h6
    | cons y l'' =>
      simp only [List.length_cons] at hlen
      omega

/-! ## Kronecker product and submultiplicativity -/

/-- The Kronecker product of order-3 tensors, on product index types:
    `(T ⊗ S) (a, a') (b, b') (c, c') = T a b c * S a' b' c'`.
    This is the post's entrywise definition, with the pair `(i, i')`
    kept as a pair instead of being flattened. -/
def kron {α α' β β' γ γ' : Type} (T : Tensor3 α β γ) (S : Tensor3 α' β' γ') :
    Tensor3 (α × α') (β × β') (γ × γ') :=
  fun a b c => T a.1 b.1 c.1 * S a.2 b.2 c.2

/-- Combine one rank-1 term of `T` with one rank-1 term of `S` into a
    rank-1 term of `T ⊗ S`. -/
def combine {α α' β β' γ γ' : Type}
    (x : (α → Int) × (β → Int) × (γ → Int))
    (y : (α' → Int) × (β' → Int) × (γ' → Int)) :
    ((α × α') → Int) × ((β × β') → Int) × ((γ × γ') → Int) :=
  (fun a => x.1 a.1 * y.1 a.2,
   fun b => x.2.1 b.1 * y.2.1 b.2,
   fun c => x.2.2 c.1 * y.2.2 c.2)

/-- Reassociation of a product of two rank-1 entries into the entry of
    the combined rank-1 term. -/
theorem prod3 (a b c d e f : Int) :
    (a * b * c) * (d * e * f) = (a * d) * (b * e) * (c * f) := by
  simp only [Int.mul_assoc]
  rw [Int.mul_left_comm d b, Int.mul_left_comm e c, Int.mul_left_comm d c]

theorem sumList_append {α β γ : Type}
    (l₁ l₂ : List ((α → Int) × (β → Int) × (γ → Int))) (i j k) :
    sumList (l₁ ++ l₂) i j k = sumList l₁ i j k + sumList l₂ i j k := by
  induction l₁ with
  | nil => simp [sumList]
  | cons x l₁ ih =>
    simp only [List.cons_append, sumList]
    rw [ih, Int.add_assoc]

theorem sumList_map_combine {α α' β β' γ γ' : Type}
    (x : (α → Int) × (β → Int) × (γ → Int))
    (l₂ : List ((α' → Int) × (β' → Int) × (γ' → Int))) (a b c) :
    sumList (l₂.map (combine x)) a b c
      = kron (rankOne x.1 x.2.1 x.2.2) (sumList l₂) a b c := by
  obtain ⟨ux, vx, wx⟩ := x
  induction l₂ with
  | nil => simp [sumList, kron, rankOne]
  | cons y l₂ ih =>
    obtain ⟨uy, vy, wy⟩ := y
    show (ux a.1 * uy a.2) * (vx b.1 * vy b.2) * (wx c.1 * wy c.2)
          + sumList (l₂.map (combine (ux, vx, wx))) a b c
        = (ux a.1 * vx b.1 * wx c.1)
          * ((uy a.2 * vy b.2 * wy c.2) + sumList l₂ a.2 b.2 c.2)
    rw [ih]
    show (ux a.1 * uy a.2) * (vx b.1 * vy b.2) * (wx c.1 * wy c.2)
          + (ux a.1 * vx b.1 * wx c.1) * sumList l₂ a.2 b.2 c.2
        = (ux a.1 * vx b.1 * wx c.1)
          * ((uy a.2 * vy b.2 * wy c.2) + sumList l₂ a.2 b.2 c.2)
    rw [Int.mul_add, prod3]

theorem sumList_flatMap_combine {α α' β β' γ γ' : Type}
    (l₁ : List ((α → Int) × (β → Int) × (γ → Int)))
    (l₂ : List ((α' → Int) × (β' → Int) × (γ' → Int))) (a b c) :
    sumList (l₁.flatMap (fun x => l₂.map (combine x))) a b c
      = kron (sumList l₁) (sumList l₂) a b c := by
  induction l₁ with
  | nil => simp [sumList, kron]
  | cons x l₁ ih =>
    simp only [List.flatMap_cons, sumList_append, sumList_map_combine, ih,
      sumList, kron, rankOne]
    rw [Int.add_mul]

theorem length_flatMap_combine {α α' β β' γ γ' : Type}
    (l₁ : List ((α → Int) × (β → Int) × (γ → Int)))
    (l₂ : List ((α' → Int) × (β' → Int) × (γ' → Int))) :
    (l₁.flatMap (fun x => l₂.map (combine x))).length
      = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp
  | cons x l₁ ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih,
      List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Submultiplicativity of rank, the finite content of the post's
    `R(T ⊗ S) ≤ R(T) · R(S)`: decompositions of `T` and `S` with `r`
    and `s` terms combine into a decomposition of `T ⊗ S` with `r * s`
    terms. -/
theorem RankLE_kron {α α' β β' γ γ' : Type}
    {T : Tensor3 α β γ} {S : Tensor3 α' β' γ'} {r s : Nat}
    (hT : RankLE T r) (hS : RankLE S s) : RankLE (kron T S) (r * s) := by
  obtain ⟨l₁, hl₁, hT⟩ := hT
  obtain ⟨l₂, hl₂, hS⟩ := hS
  subst hT; subst hS
  refine ⟨l₁.flatMap (fun x => l₂.map (combine x)), ?_, ?_⟩
  · rw [length_flatMap_combine]
    exact Nat.mul_le_mul hl₁ hl₂
  · funext a b c
    exact (sumList_flatMap_combine l₁ l₂ a b c).symm

/-- The instance used by the post's recursion: `R(M(2) ⊗ M(2)) ≤ 49`. -/
theorem M2_kron_rank_le_49 : RankLE (kron M2 M2) 49 :=
  RankLE_kron M2_rank_le_7 M2_rank_le_7

/-! ## The wire product, and why `M(2)` is not it -/

/-- The binary wire `D_{A,B}(2)` as an order-3 tensor of shape
    `(2, 2, 1)`, as in the post. -/
def wireAB : Tensor3 (Fin 2) (Fin 2) (Fin 1) := fun i j _ => if i = j then 1 else 0

/-- The binary wire `D_{B,C}(2)`, shape `(1, 2, 2)`. -/
def wireBC : Tensor3 (Fin 1) (Fin 2) (Fin 2) := fun _ j k => if j = k then 1 else 0

/-- The binary wire `D_{A,C}(2)`, shape `(2, 1, 2)`. -/
def wireAC : Tensor3 (Fin 2) (Fin 1) (Fin 2) := fun i _ k => if i = k then 1 else 0

/-- High half of a flattened pair index: `a = 2 * hi a + lo a`. -/
def hi (a : Fin 4) : Fin 2 := ⟨a.val / 2, by have h := a.isLt; omega⟩

/-- Low half of a flattened pair index. -/
def lo (a : Fin 4) : Fin 2 := ⟨a.val % 2, by have h := a.isLt; omega⟩

/-- The unique element of `Fin 1`. -/
def star : Fin 1 := ⟨0, by decide⟩

/-- `W4`: the product of the three binary wires, read as a `4 × 4 × 4`
    tensor using the post's own flattening convention (the composite
    index `(i, i')` is `2 * i + i'`, exactly as in the post's `M(n)`
    constructor and in `np.kron`). The post asserts `M(2) = W4`. -/
def W4 : Tensor3 (Fin 4) (Fin 4) (Fin 4) := fun a b c =>
  kron (kron wireAB wireBC) wireAC
    ((hi a, star), lo a) ((hi b, lo b), star) ((star, hi c), lo c)

/-- The entrywise unfolding of `W4`. -/
theorem W4_apply (a b c : Fin 4) : W4 a b c =
    (if a.val / 2 = b.val / 2 then 1 else 0) *
    (if b.val % 2 = c.val / 2 then 1 else 0) *
    (if a.val % 2 = c.val % 2 then 1 else 0) := by
  simp [W4, kron, wireAB, wireBC, wireAC, hi, lo, Fin.ext_iff]

theorem W4_220 : W4 2 2 0 = 1 := by decide
theorem W4_120 : W4 1 2 0 = 0 := by decide

/-- The post's identity `M(2) = D_{A,B}(2) ⊗ D_{B,C}(2) ⊗ D_{A,C}(2)`
    is false as stated: at the entry `(2, 2, 0)` the wire product is
    `1` and `M(2)` is `0`. (A second witness: at `(1, 2, 0)` the wire
    product is `0` and `M(2)` is `1`.) -/
theorem wire_product_ne_M2 : W4 ≠ M2 := by
  intro h
  have h1 := congrFun (congrFun (congrFun h 2) 2) 0
  rw [W4_220, M2_220] at h1
  exact absurd h1 (by decide)

/-- Swap the two halves of a flattened pair index. -/
def bitswap (a : Fin 4) : Fin 4 :=
  ⟨a.val % 2 * 2 + a.val / 2, by have h := a.isLt; omega⟩

/-- What is true instead: the wire product is `M(2)` precomposed with
    the within-axis permutation that swaps the two halves of the index
    in axes `A` and `C` (and is the identity in axis `B`). Checked on
    all 64 entries. The post does not state this permutation; its
    identity is the special case where the permutation is the identity,
    which fails by `wire_product_ne_M2`. -/
theorem wire_perm (a b c : Fin 4) :
    W4 a b c = M2 (bitswap a) b (bitswap c) := by
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases b with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide

/-! ## Axiom audit (output recorded in `../docs/verification.md`) -/

#print axioms strassen_eq
#print axioms M2_rank_le_7
#print axioms not_rankLE_M2_one
#print axioms not_rankLE_M2_zero
#print axioms D3_rank_le_2
#print axioms not_rankLE_D3_one
#print axioms RankLE_kron
#print axioms M2_kron_rank_le_49
#print axioms wire_product_ne_M2
#print axioms wire_perm
