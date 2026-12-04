/-!
# Tensor Composition Uniqueness and Bilinear Rival Exclusion

Core Lean 4.33.0 only (zero Mathlib, zero `sorry`, zero `native_decide`,
zero user-defined axioms). AuthorityEffect: None.

Self-contained unification of `CompositionTensorMub.lean`,
`SolutionFqTensorLuRivalExclusion.lean`, `BilinearProduct.lean`,
`HilbertWalkInterface.lean`, and `TensorCompositionBoundary.lean` (all
historical copies preserved byte-identical). Establishes:
1. Non-factorizability of the Bell state and surjectivity of direct-sum splitting.
2. Uniqueness of bilinear Kronecker embeddings on `Bool × Bool`.
3. Tag-injectivity separation between `tensorComb` and the bilinear rival `dumpRightComb`.
4. Local unitary covariance failure of the `projDump` rival under `pauliZ`, plus
   arbitrary-dimension Kronecker inner-product factorization, orthogonality
   inheritance, unbiased-overlap factorization, and a concrete `d = 2 × 3 = 6`
   basis-vector witness.
-/

namespace MUB.TensorComposition

-- ============================================================================
-- Section 1: Tensor product, Bell non-factorizability, and direct-sum splitting
-- ============================================================================

def delta {α : Type} [DecidableEq α] (q r : α) : Int :=
  if q = r then 1 else 0

def tensor (u v : Bool → Int) : Bool × Bool → Int :=
  fun p => u p.1 * v p.2

def bell : Bool × Bool → Int :=
  fun p => if p.1 == p.2 then 1 else 0

/-- The unnormalized Bell state `(1, 0, 0, 1)` on `Bool × Bool` does not factor
as a product `tensor u v`. -/
theorem bell_not_product :
    ¬ ∃ u v : Bool → Int, ∀ p : Bool × Bool, bell p = tensor u v p := by
  intro ⟨u, v, huv⟩
  have hff : u false * v false = 1 := (huv (false, false)).symm
  have htt : u true * v true = 1 := (huv (true, true)).symm
  have hft : u false * v true = 0 := (huv (false, true)).symm
  rcases Int.mul_eq_zero.mp hft with hu | hv
  · rw [hu, Int.zero_mul] at hff
    cases hff
  · rw [hv, Int.mul_zero] at htt
    cases htt

def sumSplit (w : Sum Bool Bool → Int) : (Bool → Int) × (Bool → Int) :=
  ⟨fun a => w (Sum.inl a), fun b => w (Sum.inr b)⟩

def sumJoin (p : (Bool → Int) × (Bool → Int)) : Sum Bool Bool → Int :=
  fun x => Sum.casesOn x p.1 p.2

/-- Every function on `Sum Bool Bool` decomposes losslessly into its two components. -/
theorem sum_component_embedding_surjective (w : Sum Bool Bool → Int) :
    sumJoin (sumSplit w) = w := by
  funext x
  rcases x with a | b <;> rfl

-- ============================================================================
-- Section 2: Uniqueness of bilinear Kronecker embeddings on Bool × Bool
-- ============================================================================

structure BilinearKroneckerEmbed where
  embed : (Bool → Int) → (Bool → Int) → (Bool × Bool → Int)
  add_left :
    ∀ u1 u2 v p,
      embed (fun q => u1 q + u2 q) v p = embed u1 v p + embed u2 v p
  add_right :
    ∀ u v1 v2 p,
      embed u (fun q => v1 q + v2 q) p = embed u v1 p + embed u v2 p
  smul_left :
    ∀ (c : Int) u v p,
      embed (fun q => c * u q) v p = c * embed u v p
  smul_right :
    ∀ (c : Int) u v p,
      embed u (fun q => c * v q) p = c * embed u v p
  kronecker :
    ∀ i j p,
      embed (delta i) (delta j) p = delta (i, j) p

def tensorEmbed : BilinearKroneckerEmbed where
  embed := tensor
  add_left := fun u1 u2 v p => Int.add_mul (u1 p.1) (u2 p.1) (v p.2)
  add_right := fun u v1 v2 p => Int.mul_add (u p.1) (v1 p.2) (v2 p.2)
  smul_left := fun c u v p => by
    unfold tensor
    rw [Int.mul_assoc]
  smul_right := fun c u v p => by
    unfold tensor
    rw [← Int.mul_assoc, Int.mul_comm (u p.1) c, Int.mul_assoc]
  kronecker := fun i j p => by
    rcases p with ⟨a, b⟩
    unfold tensor delta
    cases i <;> cases j <;> cases a <;> cases b <;> simp

theorem bool_vec_expand (u : Bool → Int) (q : Bool) :
    u q = u false * delta false q + u true * delta true q := by
  cases q <;> simp [delta]

theorem embed_eq_tensor (E : BilinearKroneckerEmbed)
    (u v : Bool → Int) (p : Bool × Bool) :
    E.embed u v p = tensor u v p := by
  rcases p with ⟨a, b⟩
  have hu : u = fun q => u false * delta false q + u true * delta true q :=
    funext (bool_vec_expand u)
  have hv : v = fun q => v false * delta false q + v true * delta true q :=
    funext (bool_vec_expand v)
  rw [hu, hv]
  rw [E.add_left, E.smul_left, E.smul_left, E.add_right, E.add_right,
      E.smul_right, E.smul_right, E.smul_right, E.smul_right,
      E.kronecker, E.kronecker, E.kronecker, E.kronecker]
  unfold tensor delta
  cases a <;> cases b <;> simp

theorem bilinear_product_unique_on_bool_prod (E : BilinearKroneckerEmbed) :
    (∀ u v p, E.embed u v p = tensor u v p) ∧
      (∀ u v p, tensorEmbed.embed u v p = tensor u v p) :=
  ⟨embed_eq_tensor E, fun _ _ _ => rfl⟩

-- ============================================================================
-- Section 3: Tagged combining interfaces and `dumpRight` rival separation
-- ============================================================================

structure CombiningEmbed where
  embed : (Bool → Int) → (Bool → Int) → (Bool × Bool → Int)
  tag : Bool → Bool → Bool × Bool
  add_left :
    ∀ u1 u2 v p,
      embed (fun q => u1 q + u2 q) v p = embed u1 v p + embed u2 v p
  add_right :
    ∀ u v1 v2 p,
      embed u (fun q => v1 q + v2 q) p = embed u v1 p + embed u v2 p
  smul_left :
    ∀ (c : Int) u v p,
      embed (fun q => c * u q) v p = c * embed u v p
  smul_right :
    ∀ (c : Int) u v p,
      embed u (fun q => c * v q) p = c * embed u v p
  kronecker :
    ∀ i j p,
      embed (delta i) (delta j) p = delta (tag i j) p

def tensorComb : CombiningEmbed where
  embed := tensor
  tag := fun i j => (i, j)
  add_left := tensorEmbed.add_left
  add_right := tensorEmbed.add_right
  smul_left := tensorEmbed.smul_left
  smul_right := tensorEmbed.smul_right
  kronecker := tensorEmbed.kronecker

def dumpRight (u v : Bool → Int) : Bool × Bool → Int
  | (a, false) => u a * (v false + v true)
  | (_, true) => 0

private theorem dumpRight_add_left (u1 u2 v : Bool → Int) (p : Bool × Bool) :
    dumpRight (fun q => u1 q + u2 q) v p = dumpRight u1 v p + dumpRight u2 v p := by
  rcases p with ⟨a, b⟩
  cases b
  · exact Int.add_mul (u1 a) (u2 a) (v false + v true)
  · rfl

private theorem dumpRight_add_right (u v1 v2 : Bool → Int) (p : Bool × Bool) :
    dumpRight u (fun q => v1 q + v2 q) p = dumpRight u v1 p + dumpRight u v2 p := by
  rcases p with ⟨a, b⟩
  cases b
  · have hsum :
        (v1 false + v2 false) + (v1 true + v2 true) =
          (v1 false + v1 true) + (v2 false + v2 true) := by omega
    change u a * ((v1 false + v2 false) + (v1 true + v2 true)) =
      u a * (v1 false + v1 true) + u a * (v2 false + v2 true)
    rw [hsum, Int.mul_add]
  · rfl

private theorem dumpRight_smul_left (c : Int) (u v : Bool → Int) (p : Bool × Bool) :
    dumpRight (fun q => c * u q) v p = c * dumpRight u v p := by
  rcases p with ⟨a, b⟩
  cases b
  · exact Int.mul_assoc c (u a) (v false + v true)
  · exact (Int.mul_zero c).symm

private theorem dumpRight_smul_right (c : Int) (u v : Bool → Int) (p : Bool × Bool) :
    dumpRight u (fun q => c * v q) p = c * dumpRight u v p := by
  rcases p with ⟨a, b⟩
  cases b
  · change u a * (c * v false + c * v true) = c * (u a * (v false + v true))
    rw [← Int.mul_add, ← Int.mul_assoc, Int.mul_comm (u a) c, Int.mul_assoc]
  · exact (Int.mul_zero c).symm

theorem dumpRight_kronecker (i j : Bool) (p : Bool × Bool) :
    dumpRight (delta i) (delta j) p = delta (i, false) p := by
  rcases p with ⟨a, b⟩
  cases b
  · have hsum : delta j false + delta j true = 1 := by
      cases j <;> simp [delta]
    change delta i a * (delta j false + delta j true) = delta (i, false) (a, false)
    rw [hsum, Int.mul_one]
    cases i <;> cases a <;> simp [delta]
  · change (0 : Int) = delta (i, false) (a, true)
    cases i <;> cases a <;> simp [delta]

def dumpRightComb : CombiningEmbed where
  embed := dumpRight
  tag := fun i _ => (i, false)
  add_left := dumpRight_add_left
  add_right := dumpRight_add_right
  smul_left := dumpRight_smul_left
  smul_right := dumpRight_smul_right
  kronecker := dumpRight_kronecker

theorem dumpRight_not_tensor :
    ¬ ∀ u v p, dumpRight u v p = tensor u v p := by
  intro h
  have ht := h (delta false) (delta true) (false, true)
  have h0 : dumpRight (delta false) (delta true) (false, true) = 0 := rfl
  have h1 : tensor (delta false) (delta true) (false, true) = 1 := by
    unfold tensor delta; simp
  rw [h0, h1] at ht
  exact Int.zero_ne_one ht

theorem dumpRight_tag_not_injective :
    dumpRightComb.tag false false = dumpRightComb.tag false true := rfl

theorem tensor_tag_injective :
    ∀ i1 j1 i2 j2, tensorComb.tag i1 j1 = tensorComb.tag i2 j2 →
      i1 = i2 ∧ j1 = j2 :=
  fun _ _ _ _ h => Prod.mk.inj h

theorem embed_expands (C : CombiningEmbed) (u v : Bool → Int) (p : Bool × Bool) :
    C.embed u v p =
      u false * v false * delta (C.tag false false) p +
        u false * v true * delta (C.tag false true) p +
          u true * v false * delta (C.tag true false) p +
            u true * v true * delta (C.tag true true) p := by
  have hu : u = fun q => u false * delta false q + u true * delta true q :=
    funext (bool_vec_expand u)
  have hv : v = fun q => v false * delta false q + v true * delta true q :=
    funext (bool_vec_expand v)
  conv => lhs; rw [hu, hv]
  rw [C.add_left, C.smul_left, C.smul_left, C.add_right, C.add_right,
      C.smul_right, C.smul_right, C.smul_right, C.smul_right,
      C.kronecker, C.kronecker, C.kronecker, C.kronecker]
  grind

private theorem tag_delta_eq (C : CombiningEmbed)
    (hinj : ∀ i1 j1 i2 j2, C.tag i1 j1 = C.tag i2 j2 → i1 = i2 ∧ j1 = j2)
    (i j i' j' : Bool) :
    delta (C.tag i j) (C.tag i' j') = delta (i, j) (i', j') := by
  unfold delta
  by_cases hpair : (i, j) = (i', j')
  · cases hpair
    simp
  · have htag : C.tag i j ≠ C.tag i' j' := fun ht =>
      hpair (Prod.ext (hinj i j i' j' ht).1 (hinj i j i' j' ht).2)
    simp [hpair, htag]

theorem injective_tag_recovers_product (C : CombiningEmbed)
    (hinj : ∀ i1 j1 i2 j2, C.tag i1 j1 = C.tag i2 j2 → i1 = i2 ∧ j1 = j2)
    (u v : Bool → Int) (i j : Bool) :
    C.embed u v (C.tag i j) = tensor u v (i, j) := by
  rw [embed_expands,
      tag_delta_eq C hinj false false i j,
      tag_delta_eq C hinj false true i j,
      tag_delta_eq C hinj true false i j,
      tag_delta_eq C hinj true true i j]
  unfold tensor delta
  cases i <;> cases j <;> simp

theorem two_combinings_share_interface_and_disagree :
    (∀ u v p, tensorComb.embed u v p = tensor u v p) ∧
      (∀ u v p, dumpRightComb.embed u v p = dumpRight u v p) ∧
      dumpRight (delta false) (delta true) (false, true) ≠
        tensor (delta false) (delta true) (false, true) ∧
      dumpRightComb.tag false false = dumpRightComb.tag false true ∧
      (∀ i1 j1 i2 j2, tensorComb.tag i1 j1 = tensorComb.tag i2 j2 →
        i1 = i2 ∧ j1 = j2) ∧
      (∀ u v i j, tensorComb.embed u v (tensorComb.tag i j) = tensor u v (i, j)) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, rfl, tensor_tag_injective,
    injective_tag_recovers_product tensorComb tensor_tag_injective⟩
  have h0 : dumpRight (delta false) (delta true) (false, true) = 0 := rfl
  have h1 : tensor (delta false) (delta true) (false, true) = 1 := by
    unfold tensor delta; simp
  omega

-- ============================================================================
-- Section 4: Local unitary covariance failure & Kronecker inner-product factorization
-- ============================================================================

structure Vec2 where
  x0 : Int
  x1 : Int
  deriving DecidableEq, Repr

def Vec2.add (u v : Vec2) : Vec2 := ⟨u.x0 + v.x0, u.x1 + v.x1⟩

def Vec2.smul (c : Int) (u : Vec2) : Vec2 := ⟨c * u.x0, c * u.x1⟩

def projDump (u v : Vec2) : Vec2 :=
  ⟨(v.x0 + v.x1) * u.x0, (v.x0 + v.x1) * u.x1⟩

theorem projDump_linear_left (u1 u2 v : Vec2) :
    projDump (Vec2.add u1 u2) v = Vec2.add (projDump u1 v) (projDump u2 v) := by
  dsimp [projDump, Vec2.add]
  rw [Int.mul_add, Int.mul_add]

theorem projDump_linear_right (u v1 v2 : Vec2) :
    projDump u (Vec2.add v1 v2) = Vec2.add (projDump u v1) (projDump u v2) := by
  simp only [projDump, Vec2.add, Vec2.mk.injEq]
  constructor <;> grind

def e0 : Vec2 := ⟨1, 0⟩
def e1 : Vec2 := ⟨0, 1⟩

def pauliZ (v : Vec2) : Vec2 := ⟨v.x0, -v.x1⟩

theorem projDump_collision :
    projDump e0 e0 = e0 ∧ projDump e0 e1 = e0 := by decide

theorem rival_fails_local_unitary_covariance :
    (projDump e0 (pauliZ e0)).x0 ≠ (projDump e0 (pauliZ e1)).x0 := by decide

/-- Finite integer sum over an arbitrary list. -/
def sumIntList {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldr (fun x acc => f x + acc) 0

private theorem sumIntList_congr {α : Type} (l : List α) {f g : α → Int}
    (h : ∀ x, f x = g x) : sumIntList l f = sumIntList l g := by
  have hfg : f = g := funext h
  rw [hfg]

private theorem sumIntList_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    c * sumIntList l f = sumIntList l (fun x => c * f x) := by
  induction l with
  | nil => exact Int.mul_zero c
  | cons a as ih =>
    simp only [sumIntList, List.foldr_cons]
    rw [Int.mul_add]
    exact congrArg (c * f a + ·) ih

private theorem sumIntList_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    sumIntList l f * c = sumIntList l (fun x => f x * c) := by
  induction l with
  | nil => exact Int.zero_mul c
  | cons a as ih =>
    simp only [sumIntList, List.foldr_cons]
    rw [Int.add_mul]
    exact congrArg (f a * c + ·) ih

/-- Standard integer inner product `∑_{i : Fin k} u i * v i`. -/
def vecInner {k : Nat} (u v : Fin k → Int) : Int :=
  sumIntList (List.finRange k) (fun i => u i * v i)

/-- Kronecker product `u ⊗ v` on `Fin m × Fin n`. -/
def kronVec {m n : Nat} (u : Fin m → Int) (v : Fin n → Int) : Fin m → Fin n → Int :=
  fun i j => u i * v j

/-- Double-sum inner product `∑_{i : Fin m} ∑_{j : Fin n} A i j * B i j`. -/
def kronInner {m n : Nat} (A B : Fin m → Fin n → Int) : Int :=
  sumIntList (List.finRange m) (fun i =>
    sumIntList (List.finRange n) (fun j => A i j * B i j))

/-- Algebraic Kronecker inner-product factorization in arbitrary finite dimensions
`m, n`: `⟨u₁ ⊗ u₂, v₁ ⊗ v₂⟩ = ⟨u₁, v₁⟩ · ⟨u₂, v₂⟩`. -/
theorem kronInner_factorizes {m n : Nat}
    (u₁ v₁ : Fin m → Int) (u₂ v₂ : Fin n → Int) :
    kronInner (kronVec u₁ u₂) (kronVec v₁ v₂) = vecInner u₁ v₁ * vecInner u₂ v₂ := by
  unfold kronInner kronVec vecInner
  have hterm : ∀ (i : Fin m) (j : Fin n),
      (u₁ i * u₂ j) * (v₁ i * v₂ j) = (u₁ i * v₁ i) * (u₂ j * v₂ j) := by
    intro i j
    grind
  have hinner : ∀ i : Fin m,
      sumIntList (List.finRange n) (fun j => (u₁ i * u₂ j) * (v₁ i * v₂ j)) =
        (u₁ i * v₁ i) * sumIntList (List.finRange n) (fun j => u₂ j * v₂ j) := by
    intro i
    rw [sumIntList_congr _ (hterm i), ← sumIntList_mul_left]
  rw [sumIntList_congr _ hinner, ← sumIntList_mul_right]

/-- Orthogonality of the left factor forces Kronecker orthogonality. -/
theorem kronInner_orth_of_left {m n : Nat}
    (u₁ v₁ : Fin m → Int) (u₂ v₂ : Fin n → Int)
    (h : vecInner u₁ v₁ = 0) :
    kronInner (kronVec u₁ u₂) (kronVec v₁ v₂) = 0 := by
  rw [kronInner_factorizes, h, Int.zero_mul]

/-- Orthogonality of the right factor forces Kronecker orthogonality. -/
theorem kronInner_orth_of_right {m n : Nat}
    (u₁ v₁ : Fin m → Int) (u₂ v₂ : Fin n → Int)
    (h : vecInner u₂ v₂ = 0) :
    kronInner (kronVec u₁ u₂) (kronVec v₁ v₂) = 0 := by
  rw [kronInner_factorizes, h, Int.mul_zero]

/-- Squared Kronecker inner-product factorization in arbitrary finite dimensions:
`⟨u₁ ⊗ u₂, v₁ ⊗ v₂⟩² = ⟨u₁, v₁⟩² · ⟨u₂, v₂⟩²`. -/
theorem kronInner_sq_factorizes {m n : Nat}
    (u₁ v₁ : Fin m → Int) (u₂ v₂ : Fin n → Int) :
    (kronInner (kronVec u₁ u₂) (kronVec v₁ v₂)) ^ 2 =
      (vecInner u₁ v₁) ^ 2 * (vecInner u₂ v₂) ^ 2 := by
  rw [kronInner_factorizes]
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  grind

/-- Unbiased-overlap factorization: if `(u₁, v₁)` satisfies the exact integer
overlap equation `m · ⟨u₁, v₁⟩² = ‖u₁‖² · ‖v₁‖²` and `(u₂, v₂)` satisfies
`n · ⟨u₂, v₂⟩² = ‖u₂‖² · ‖v₂‖²`, then `(u₁ ⊗ u₂, v₁ ⊗ v₂)` satisfies the
composite overlap equation `(m · n) · ⟨u₁ ⊗ u₂, v₁ ⊗ v₂⟩² = ‖u₁ ⊗ u₂‖² · ‖v₁ ⊗ v₂‖²`. -/
theorem kron_unbiased_overlap_factorizes {m n : Nat}
    (u₁ v₁ : Fin m → Int) (u₂ v₂ : Fin n → Int)
    (h1 : (m : Int) * (vecInner u₁ v₁) ^ 2 = vecInner u₁ u₁ * vecInner v₁ v₁)
    (h2 : (n : Int) * (vecInner u₂ v₂) ^ 2 = vecInner u₂ u₂ * vecInner v₂ v₂) :
    ((m * n : Nat) : Int) * (kronInner (kronVec u₁ u₂) (kronVec v₁ v₂)) ^ 2 =
      kronInner (kronVec u₁ u₂) (kronVec u₁ u₂) *
        kronInner (kronVec v₁ v₂) (kronVec v₁ v₂) := by
  rw [kronInner_sq_factorizes, kronInner_factorizes, kronInner_factorizes]
  have hcast : ((m * n : Nat) : Int) = (m : Int) * (n : Int) := Int.natCast_mul m n
  rw [hcast]
  calc
    (m : Int) * (n : Int) * ((vecInner u₁ v₁) ^ 2 * (vecInner u₂ v₂) ^ 2)
        = ((m : Int) * (vecInner u₁ v₁) ^ 2) * ((n : Int) * (vecInner u₂ v₂) ^ 2) := by
            grind
    _ = (vecInner u₁ u₁ * vecInner v₁ v₁) * (vecInner u₂ u₂ * vecInner v₂ v₂) := by
            rw [h1, h2]
    _ = vecInner u₁ u₁ * vecInner u₂ u₂ * (vecInner v₁ v₁ * vecInner v₂ v₂) := by
            grind

def stdD2 : Fin 2 → Int := fun i => if i.val = 0 then 1 else 0
def hadD2 : Fin 2 → Int := fun _ => 1
def hadD2Orth : Fin 2 → Int := fun i => if i.val = 0 then 1 else -1

def stdD3 : Fin 3 → Int := fun j => if j.val = 0 then 1 else 0
def flatD3 : Fin 3 → Int := fun _ => 1

/-- Concrete `d = 2 × 3 = 6` Kronecker basis-vector witness: squared overlap
factorizes as `1 = 1 · 1`, squared norms factorize as `1 · 1 = 1` and `2 · 3 = 6`
(exact unbiased overlap `1 / 6`), and replacing `hadD2` by `hadD2Orth` produces
exact Kronecker orthogonality. -/
theorem d6_kron_overlap_witness :
    (kronInner (kronVec stdD2 stdD3) (kronVec hadD2 flatD3)) ^ 2 =
      (vecInner stdD2 hadD2) ^ 2 * (vecInner stdD3 flatD3) ^ 2 ∧
    (kronInner (kronVec stdD2 stdD3) (kronVec hadD2 flatD3)) ^ 2 = 1 ∧
    kronInner (kronVec stdD2 stdD3) (kronVec stdD2 stdD3) = 1 ∧
    kronInner (kronVec hadD2 flatD3) (kronVec hadD2 flatD3) = 6 ∧
    6 * (kronInner (kronVec stdD2 stdD3) (kronVec hadD2 flatD3)) ^ 2 =
      kronInner (kronVec stdD2 stdD3) (kronVec stdD2 stdD3) *
        kronInner (kronVec hadD2 flatD3) (kronVec hadD2 flatD3) ∧
    kronInner (kronVec hadD2 flatD3) (kronVec hadD2Orth flatD3) = 0 := by
  refine ⟨kronInner_sq_factorizes stdD2 hadD2 stdD3 flatD3, by decide, by decide, by decide,
    ?_, kronInner_orth_of_left hadD2 hadD2Orth flatD3 flatD3 (by decide)⟩
  exact kron_unbiased_overlap_factorizes stdD2 hadD2 stdD3 flatD3 (by decide) (by decide)

end MUB.TensorComposition
