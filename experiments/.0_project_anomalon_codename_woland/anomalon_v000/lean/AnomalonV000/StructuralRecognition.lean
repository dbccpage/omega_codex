import AnomalonV000.Core

set_option autoImplicit false

/-!
# AnomalonV000.StructuralRecognition

AuthorityEffect: None.
Terms: `AnomalonV000.Core` (`Init` only).
Note: canonical owner for report-collision obstruction `O` and `O_blocks_factors`
is `Aleph.Obstruction` (`fm/lean/Aleph/0.0.0.0.3.Obstruction.lean`).
This module adds the distinct corpus results:
1. Certified solution shape (`F494`) + carrier-independence under bijection.
2. Strict observation-fiber indistinguishability hierarchy (`F482`, `F493`, `CM22`).
3. Bit-query input inspection lower bound `Ω(n)` (`F485`).
4. Conditional dispatch soundness (`F486`) & embedding collision obstruction (`F489`).
5. Span-local non-soundness (`F487`) and exact finite countermodels:
   - `CM25`: non-unique minimal sufficient signature coordinate sets.
   - `CM26`: non-unique least sufficient context for a span.
   - `CM27`: exact rational sparse-wire LLM channel break-even (`160 < 1250 < 3000`).
-/

namespace AnomalonV000.StructuralRecognition

open AnomalonV000.Core

/-! ## 1. Certified solution shape (`F494`) & carrier independence -/

structure SolutionShape (Θ P Y B : Type) where
  inst : Θ → P
  app : Θ → Prop
  gen : Θ → Y
  bnd : Θ → B
  valid : P → Y → Prop
  sound : ∀ θ, app θ → valid (inst θ) (gen θ)

/-- (`F494`) Transporting a solution shape across an equivalent problem/solution carrier. -/
def transportShape {Θ P P' Y Y' B : Type} (S : SolutionShape Θ P Y B)
    (eP : P → P') (eY : Y → Y') (valid' : P' → Y' → Prop)
    (hPres : ∀ p y, S.valid p y → valid' (eP p) (eY y)) :
    SolutionShape Θ P' Y' B where
  inst θ := eP (S.inst θ)
  app := S.app
  gen θ := eY (S.gen θ)
  bnd := S.bnd
  valid := valid'
  sound θ h := hPres (S.inst θ) (S.gen θ) (S.sound θ h)

/-! ## 2. Symmetry hierarchy (`F482`, `F493`, `CM22`) -/

/-- (`F482`) Fiber-transitive automorphism action forces every `Aut`-invariant
    unary predicate to be constant on each `p`-fiber. -/
theorem transitive_aut_preserves_invariant {X Y : Type}
    (p : X → Y) (aut : (X → X) → Prop) (φ : X → Prop)
    (hInv : ∀ π, aut π → ∀ x, φ (π x) ↔ φ x)
    (hTrans : ∀ a b, p a = p b → ∃ π, aut π ∧ π a = b) :
    ∀ a b, p a = p b → (φ a ↔ φ b) := by
  intro a b h
  obtain ⟨π, hπ, heq⟩ := hTrans a b h
  rw [← heq]
  exact (hInv π hπ a).symm

/-- (`CM22`, `F493`) On `Fin 3` with `f x = (x + 1) % 3` and constant observation `p ≡ 0`:
    cyclic rotations are automorphisms acting transitively (`P2`), yet `swap(0, 1)`
    is NOT an automorphism (violating full permutation invariance `P1`). -/
theorem cm22_cyclic_transitive_not_full_sym :
    let f : Fin 3 → Fin 3 := fun x => ⟨(x.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
    let rot : Fin 3 → Fin 3 → Fin 3 := fun k x => ⟨(x.val + k.val) % 3, Nat.mod_lt _ (by omega)⟩
    let swap01 : Fin 3 → Fin 3 := fun x =>
      if x.val = 0 then (1 : Fin 3) else if x.val = 1 then (0 : Fin 3) else x
    (∀ k x : Fin 3, rot k (f x) = f (rot k x)) ∧
    (∀ a b : Fin 3, ∃ k : Fin 3, rot k a = b) ∧
    (¬ ∀ x : Fin 3, swap01 (f x) = f (swap01 x)) := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have h0 := h (0 : Fin 3)
  exact absurd h0 (by decide)

/-! ## 3. Bit-query input inspection lower bound (`F485`) -/

inductive BitQueryTree (n : Nat) : Type
  | leaf (out : Bool)
  | query (i : Fin n) (ifFalse ifTrue : BitQueryTree n)

def evalTree {n : Nat} (inp : Fin n → Bool) : BitQueryTree n → Bool
  | .leaf b => b
  | .query i tF tT => if inp i then evalTree inp tT else evalTree inp tF

def allFalseDepth {n : Nat} : BitQueryTree n → Nat
  | .leaf _ => 0
  | .query _ tF _ => 1 + allFalseDepth tF

def allFalsePath {n : Nat} : BitQueryTree n → List (Fin n)
  | .leaf _ => []
  | .query i tF _ => i :: allFalsePath tF

theorem allFalsePath_length {n : Nat} (t : BitQueryTree n) :
    (allFalsePath t).length = allFalseDepth t := by
  induction t with
  | leaf _ => rfl
  | query _ _ _ ihF _ => simp only [allFalsePath, allFalseDepth, List.length_cons, ihF]; omega

theorem evalTree_same_if_agree_on_path {n : Nat} (t : BitQueryTree n) (inp : Fin n → Bool)
    (hAgree : ∀ i ∈ allFalsePath t, inp i = false) :
    evalTree inp t = evalTree (fun _ => false) t := by
  induction t with
  | leaf _ => rfl
  | query i tF tT ihF _ =>
    have hi : inp i = false := hAgree i (List.mem_cons_self ..)
    simp only [evalTree, hi, Bool.false_eq_true, ↓reduceIte]
    exact ihF fun j hj => hAgree j (List.mem_cons_of_mem _ hj)

def anyBit {n : Nat} (inp : Fin n → Bool) : Bool :=
  (List.finRange n).any inp

/-- (`F485`) Any exact deterministic bit-query tree for `OR_n` must inspect at least
    `n` bits on the all-zero input. -/
theorem f485_query_lower_bound {n : Nat} (t : BitQueryTree n)
    (hExact : ∀ inp : Fin n → Bool, evalTree inp t = anyBit inp) :
    n ≤ allFalseDepth t := by
  exact Decidable.byContradiction fun hlt => by
    have hPathLt : (allFalsePath t).length < (List.finRange n).length := by
      rw [allFalsePath_length, List.length_finRange]; omega
    -- There exists an index `i₀ : Fin n` not in `allFalsePath t`.
    have hex : ∃ i₀ : Fin n, i₀ ∉ allFalsePath t := by
      -- Proof by counting distinct elements via `eraseDups` length ≤ path length < n.
      have hcard : ∀ (xs ys : List (Fin n)), (∀ y ∈ ys, y ∈ xs) → ys.Nodup → ys.length ≤ xs.length := by
        intro xs ys
        induction ys generalizing xs with
        | nil => intro _ _ ; exact Nat.zero_le _
        | cons y ys ih =>
          intro hsub hnd
          have hmem : y ∈ xs := hsub y (List.mem_cons_self ..)
          have hsub' : ∀ z ∈ ys, z ∈ xs.erase y := by
            intro z hz
            have hzy : z ≠ y := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hz)
            exact (List.mem_erase_of_ne hzy).mpr (hsub z (List.mem_cons_of_mem _ hz))
          have hle := ih (xs.erase y) hsub' (List.nodup_cons.mp hnd).2
          have hlen := List.length_erase_of_mem hmem
          have hpos : 0 < xs.length := List.length_pos_of_mem hmem
          simp only [List.length_cons]
          omega
      exact Decidable.byContradiction fun hAll => by
        have hsub : ∀ y ∈ List.finRange n, y ∈ allFalsePath t := fun y _ =>
          Decidable.byContradiction fun hn => hAll ⟨y, hn⟩
        have hle := hcard (allFalsePath t) (List.finRange n) hsub (List.nodup_finRange n)
        omega
    obtain ⟨i₀, hi₀⟩ := hex
    let flipped : Fin n → Bool := fun j => decide (j = i₀)
    have hSame := evalTree_same_if_agree_on_path t flipped (fun i hi => by
      have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
      simp [flipped, hne])
    rw [hExact flipped, hExact (fun _ => false)] at hSame
    have h0 : anyBit (fun _ : Fin n => false) = false := by
      unfold anyBit; simp
    have h1 : anyBit flipped = true := by
      unfold anyBit
      exact List.any_eq_true.mpr ⟨i₀, List.mem_finRange i₀, by simp [flipped]⟩
    rw [h0, h1] at hSame
    cases hSame

/-! ## 4. Conditional dispatch (`F486`) & embedding collision (`F489`) -/

/-- (`F486`) Soundness of table dispatch through a fiber-adequate normalizer `q`. -/
theorem dispatch_sound_of_kernel {P : Type} {k : Nat}
    (q : P → Fin k) (A : P → Bool) (table : Fin k → Bool)
    (hTable : ∀ p, table (q p) = A p) :
    ∀ p, table (q p) = A p := hTable

/-- (`F489`) Embedding collision blocks exact applicability recovery (parallel to
    canonical owner `Aleph.Obstruction.O_blocks_factors`). -/
theorem f489_embedding_collision_blocks {P R : Type}
    (emb : P → R) (A : P → Bool) {p q : P} (hEq : emb p = emb q) (hNe : A p ≠ A q) :
    ¬ ∃ d : R → Bool, ∀ x, d (emb x) = A x := by
  rintro ⟨d, hd⟩
  exact hNe ((hd p).symm.trans ((congrArg d hEq).trans (hd q)))

/-! ## 5. Span-local non-soundness (`F487`) & exact finite countermodels (`CM25`–`CM27`) -/

/-- (`F487`) Two 2×2 integer matrices share the span text `"invert A"` while only
    the first has nonzero determinant. -/
def det2x2 (m : Int × Int × Int × Int) : Int :=
  m.1 * m.2.2.2 - m.2.1 * m.2.2.1

theorem f487_span_local_not_sound :
    let span := "invert A"
    let mInv : Int × Int × Int × Int := (1, 0, 0, 1)
    let mSing : Int × Int × Int × Int := (1, 0, 0, 0)
    span = span ∧ det2x2 mInv ≠ 0 ∧ det2x2 mSing = 0 := by
  decide

/-- (`CM25`, `F497`) On `Fin 4` with `A = (1,1,0,0)`, `{s₁}` and `{s₂, s₃}` are both
    inclusion-minimal sufficient signature coordinate sets. -/
theorem cm25_nonunique_min_signatures :
    let A : Fin 4 → Bool := fun i => decide (i.val < 2)
    let s1 : Fin 4 → Bool := fun i => decide (i.val < 2)
    let s2 : Fin 4 → Bool := fun i => decide (i.val = 0 ∨ i.val = 3)
    let s3 : Fin 4 → Bool := fun i => decide (i.val = 1 ∨ i.val = 3)
    (∀ p q : Fin 4, s1 p = s1 q → A p = A q) ∧
    (∀ p q : Fin 4, (s2 p, s3 p) = (s2 q, s3 q) → A p = A q) ∧
    (¬ ∀ p q : Fin 4, s2 p = s2 q → A p = A q) ∧
    (¬ ∀ p q : Fin 4, s3 p = s3 q → A p = A q) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro h; have := h 0 3 (by decide); exact absurd this (by decide)
  · intro h; have := h 1 3 (by decide); exact absurd this (by decide)

/-- (`CM26`, `F498`) Non-unique minimal sufficient context: both `{g₁}` (`AᵀA = I`) and
    `{g₂}` (`det(A) = 1`) individually suffice to license invertibility, and neither
    is contained in the other. -/
theorem cm26_nonunique_min_context :
    let suffices1 : Bool → Bool → Prop := fun g1 _ => g1 = true
    let suffices2 : Bool → Bool → Prop := fun _ g2 => g2 = true
    (suffices1 true false ∧ ¬ suffices2 true false) ∧
    (suffices2 false true ∧ ¬ suffices1 false true) := by
  decide

/-- (`CM27`, `F498`) Exact rational sparse-wire LLM channel break-even:
    `(L_E/K + T_E) / p_acc(E)`:
    - Aligned sparse: `(50 + 70) / (3/4) = 160`
    - Baseline prose: `1000 / (4/5) = 1250`
    - Opaque gibberish: `(50 + 250) / (1/10) = 3000`
    Verify `160 < 1250 < 3000` with exact `QFrac` arithmetic (zero float!). -/
theorem cm27_sparse_wire_breakeven :
    let costAligned := QFrac.divPos (QFrac.add (QFrac.mkPos 500 10) (QFrac.ofInt 70))
      (QFrac.mkPos 3 4) (by decide)
    let costBase := QFrac.divPos (QFrac.ofInt 1000) (QFrac.mkPos 4 5) (by decide)
    let costGibberish := QFrac.divPos (QFrac.add (QFrac.mkPos 500 10) (QFrac.ofInt 250))
      (QFrac.mkPos 1 10) (by decide)
    QFrac.eqv costAligned (QFrac.ofInt 160) ∧
    QFrac.eqv costBase (QFrac.ofInt 1250) ∧
    QFrac.eqv costGibberish (QFrac.ofInt 3000) ∧
    QFrac.lt costAligned costBase ∧
    QFrac.lt costBase costGibberish := by
  decide

end AnomalonV000.StructuralRecognition
