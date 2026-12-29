/-!
# LGGR III · Signed defects, descent and transport

The inputs to `defect` are integers. Only binary verdicts have the three
interpretations below. A zero sum can hide disagreement, and zero on each
record can hide joint rejection. The kernel results concern finite lists
of integer contributions. The quotient and transport results allow
arbitrary types. No evaluator accuracy or role semantics are assumed.
-/

namespace LGGR3

def defect (e1 e2 eg : Int) : Int :=
  eg - e1 * e2

theorem defect_range
    (e1 e2 eg : Int)
    (h1 : e1 = 0 ∨ e1 = 1)
    (h2 : e2 = 0 ∨ e2 = 1)
    (hg : eg = 0 ∨ eg = 1) :
    defect e1 e2 eg = -1 ∨
    defect e1 e2 eg = 0 ∨
    defect e1 e2 eg = 1 := by
  rcases h1 with rfl | rfl <;>
  rcases h2 with rfl | rfl <;>
  rcases hg with rfl | rfl <;>
  decide

theorem local_green_global_red :
    defect 1 1 0 = -1 := by
  rfl

/-- C02–C03. All three signs have exact meanings on the binary domain.
A failed product requires at least one failed local check. -/
theorem binary_signs (a b g : Int)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hg : g = 0 ∨ g = 1) :
    (defect a b g = -1 ↔ a = 1 ∧ b = 1 ∧ g = 0) ∧
    (defect a b g = 0 ↔ g = a * b) ∧
    (defect a b g = 1 ↔ (a = 0 ∨ b = 0) ∧ g = 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hg with rfl | rfl <;> decide

theorem unrestricted_defect (n : Int) : defect 0 1 n = n := by
  simp [defect]

theorem zero_includes_joint_rejection :
    defect 0 0 0 = 0 ∧ defect 1 1 1 = 0 := by decide

/-- C04. These are sums with multiplicity. They represent pass counts
only when the summands are verdict bits. -/
def globalSum (samples : List (Int × Int × Int)) : Int :=
  samples.map (fun (_, _, eg) => eg) |>.sum

def localSum (samples : List (Int × Int × Int)) : Int :=
  samples.map (fun (e1, e2, _) => e1 * e2) |>.sum

def defectSum (samples : List (Int × Int × Int)) : Int :=
  samples.map (fun (e1, e2, eg) => defect e1 e2 eg) |>.sum

theorem global_sub_local_eq_defect_sum
    (samples : List (Int × Int × Int)) :
    globalSum samples - localSum samples = defectSum samples := by
  induction samples with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨e1, e2, eg⟩
    simp only [globalSum, localSum, defectSum, List.map_cons, List.sum_cons]
    simp only [globalSum, localSum, defectSum] at ih
    unfold defect at ih ⊢
    omega

theorem binary_defect_cancellation :
    defect 0 1 1 = 1 ∧
    defect 1 1 0 = -1 ∧
    defect 0 1 1 + defect 1 1 0 = 0 ∧
    defect 0 1 1 ≠ 0 ∧
    defect 1 1 0 ≠ 0 := by
  decide

/-- C05. A nonzero term contributes exactly when its weight is positive.
For unit weights on binary triples this is the disagreement count. -/
def weightedDisagreement (xs : List (Nat × Int)) : Nat :=
  (xs.map fun (w, d) => w * d.natAbs).sum

theorem weighted_disagreement_zero_iff (xs : List (Nat × Int)) :
    weightedDisagreement xs = 0 ↔
      ∀ z ∈ xs, 0 < z.1 → z.2 = 0 := by
  induction xs with
  | nil => simp [weightedDisagreement]
  | cons z xs ih =>
    change z.1 * z.2.natAbs + weightedDisagreement xs = 0 ↔ _
    rw [Nat.add_eq_zero_iff, Nat.mul_eq_zero, Int.natAbs_eq_zero, ih]
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨h, ht⟩
      exact ⟨fun hp => h.resolve_left (Nat.ne_of_gt hp), ht⟩
    · rintro ⟨h, ht⟩
      refine ⟨?_, ht⟩
      by_cases hz : z.1 = 0
      · exact Or.inl hz
      · exact Or.inr (h (Nat.pos_of_ne_zero hz))

theorem zero_weight_can_hide_disagreement :
    weightedDisagreement [(0, defect 1 1 0)] = 0 ∧ defect 1 1 0 ≠ 0 := by
  decide

/-- C06. This is the Volume III fixture. Its last two local pairs differ
from Volume I's, although the aggregate verdicts and totals agree. -/
def phoneSamples : List (Int × Int × Int) :=
  [(1, 1, 1), (1, 1, 0), (1, 1, 0), (0, 1, 0), (0, 0, 0)]

theorem phone_totals :
    globalSum phoneSamples = 1 ∧
    localSum phoneSamples = 3 ∧
    defectSum phoneSamples = -2 := by
  decide

def kernelResidual (composed product : Int) : Int :=
  composed - product

def scaledWeights (scale : Int) (weights : List Int) : List Int :=
  weights.map fun weight => scale * weight

def pairwiseProducts (left right : List Int) : List Int :=
  left.flatMap fun scale => scaledWeights scale right

def boundaryProducts (groups : List (List Int × List Int)) : List Int :=
  groups.flatMap fun group => pairwiseProducts group.1 group.2

def groupConvolution (groups : List (List Int × List Int)) : Int :=
  (groups.map fun group => group.1.sum * group.2.sum).sum

private theorem scaled_weights_sum (scale : Int) (weights : List Int) :
    (scaledWeights scale weights).sum = scale * weights.sum := by
  induction weights with
  | nil =>
    simp [scaledWeights]
  | cons weight rest ih =>
    simp only [scaledWeights, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Int.mul_add]

private theorem pairwise_products_sum (left right : List Int) :
    (pairwiseProducts left right).sum = left.sum * right.sum := by
  induction left with
  | nil =>
    simp [pairwiseProducts]
  | cons scale rest ih =>
    simp only [pairwiseProducts, List.flatMap_cons, List.sum_append, List.sum_cons] at ih ⊢
    rw [scaled_weights_sum, ih, Int.add_mul]

private theorem boundary_products_sum (groups : List (List Int × List Int)) :
    (boundaryProducts groups).sum = groupConvolution groups := by
  induction groups with
  | nil =>
    simp [boundaryProducts, groupConvolution]
  | cons group rest ih =>
    simp only [boundaryProducts, groupConvolution, List.flatMap_cons, List.map_cons,
      List.sum_cons, List.sum_append] at ih ⊢
    rw [pairwise_products_sum, ih]

theorem factorized_integer_kernel_has_zero_residual
    (groups : List (List Int × List Int))
    (composite : List Int)
    (h : composite = boundaryProducts groups) :
    kernelResidual composite.sum (groupConvolution groups) = 0 := by
  unfold kernelResidual
  rw [h, boundary_products_sum]
  exact Int.sub_self (groupConvolution groups)

/-- C07. Reordering the products preserves the sum, including
multiplicities. This assumes the list correspondence and does not verify
a path bijection, real exponential weights or evaluator factorization. -/
theorem permuted_integer_kernel_has_zero_residual
    (groups : List (List Int × List Int)) (composite : List Int)
    (h : composite.Perm (boundaryProducts groups)) :
    kernelResidual composite.sum (groupConvolution groups) = 0 := by
  have sum_perm : ∀ {xs ys : List Int}, xs.Perm ys → xs.sum = ys.sum := by
    intro xs ys hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap x y xs => simp [Int.add_left_comm]
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
  rw [sum_perm h]
  exact factorized_integer_kernel_has_zero_residual groups _ rfl

/-- The converse fails even with two nonnegative terms on each side. -/
theorem zero_residual_does_not_force_products :
    let groups := [([(1 : Int)], [(1 : Int), 1])]
    kernelResidual ([0, 2] : List Int).sum (groupConvolution groups) = 0 ∧
      ¬ ([0, 2] : List Int).Perm (boundaryProducts groups) := by
  refine ⟨by decide, ?_⟩
  intro hp
  have h := hp.mem_iff.mp (show (0 : Int) ∈ [0, 2] by decide)
  revert h
  decide

/-- C10. The six labels are declared here. Their semantics require
separate evidence. The final constructor denotes action and alignment. -/
inductive Role where
  | finiteObstruction
  | foundations
  | representation
  | observer
  | continuumShadow
  | action
  deriving DecidableEq, Repr

def roles : List Role :=
  [.finiteObstruction, .foundations, .representation,
   .observer, .continuumShadow, .action]

theorem six_roles : roles.length = 6 := by
  rfl

theorem roles_exact : roles.length = 6 ∧ roles.Nodup ∧ ∀ r : Role, r ∈ roles := by
  refine ⟨six_roles, by decide, ?_⟩
  intro r
  cases r <;> decide

def observerScore (weight residual : Int) : Int :=
  weight * residual

theorem observer_weights_can_change_a_score :
    observerScore 1 1 ≠ observerScore 2 1 := by
  decide

/-- C11. Changing the weight has no effect on a zero residual. -/
theorem observer_score_eq_iff (w v r : Int) :
    observerScore w r = observerScore v r ↔ w = v ∨ r = 0 := by
  unfold observerScore
  rw [← Int.sub_eq_zero, ← Int.sub_mul, Int.mul_eq_zero, Int.sub_eq_zero]

/-- C12. Legacy name. The premises are equalities of verdicts only. -/
theorem fixed_observation_preserves_defect
    (e1 e2 eg e1' e2' eg' : Int)
    (h1 : e1' = e1) (h2 : e2' = e2) (hg : eg' = eg) :
    defect e1' e2' eg' = defect e1 e2 eg := by
  subst e1'
  subst e2'
  subst eg'
  rfl

/-- Proposition 6. Preserving the three verdicts suffices. Neither
injectivity of the transport nor preservation of the context is required. -/
theorem defect_transport {X : Type u} {Y : Type v} (f : X → Y)
    (a b g : X → Int) (a' b' g' : Y → Int)
    (ha : ∀ x, a' (f x) = a x) (hb : ∀ x, b' (f x) = b x)
    (hg : ∀ x, g' (f x) = g x) (x : X) :
    defect (a' (f x)) (b' (f x)) (g' (f x)) = defect (a x) (b x) (g x) :=
  fixed_observation_preserves_defect _ _ _ _ _ _ (ha x) (hb x) (hg x)

/-- C14. A test for variation alone accepts a verdict that is wrong
on every input of this two-element task with identity target. -/
theorem varying_output_can_be_always_wrong :
    ∃ e : Bool → Bool, e true ≠ e false ∧ ∀ x, e x ≠ x := by
  exact ⟨Bool.not, by decide, by decide⟩

structure Carrier where
  classId : Nat
  itemId : Nat
  deriving DecidableEq

/-- A shared verdict triple cannot identify the underlying record.
Conversely even the verdicts themselves can differ at equal defect. -/
theorem verdicts_do_not_identify_records :
    let verdict := fun c : Carrier => (c.classId == 0, true, c.classId == 0)
    (∃ x y : Carrier, x ≠ y ∧ verdict x = verdict y) ∧
    (defect 0 0 0 = defect 1 1 1 ∧ ((0, 0, 0) : Int × Int × Int) ≠ (1, 1, 1)) := by
  exact ⟨⟨⟨0, 0⟩, ⟨0, 1⟩, by decide⟩, by decide⟩

def sameClass (x y : Carrier) : Prop :=
  x.classId = y.classId

def carrierSetoid : Setoid Carrier where
  r := sameClass
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun hxy hyz => hxy.trans hyz
  }

theorem quotient_evaluator_obstruction
    {X : Type u} (s : Setoid X)
    (evaluate : X → Bool)
    (x y : X)
    (hxy : s.r x y)
    (hx : evaluate x = true)
    (hy : evaluate y = false) :
    ¬ ∃ descended : Quotient s → Bool,
        ∀ z, descended (Quotient.mk s z) = evaluate z := by
  intro ⟨descended, hdesc⟩
  have hq : Quotient.mk s x = Quotient.mk s y :=
    Quotient.sound hxy
  have ex := hdesc x
  have ey := hdesc y
  rw [hx] at ex
  rw [hy] at ey
  rw [hq] at ex
  rw [ex] at ey
  contradiction

theorem quotient_evaluator_constant
    {X : Type u} (s : Setoid X)
    (evaluate : X → Bool)
    (descended : Quotient s → Bool)
    (hdesc : ∀ z, descended (Quotient.mk s z) = evaluate z)
    (x y : X)
    (hxy : s.r x y) :
    evaluate x = evaluate y := by
  have hq : Quotient.mk s x = Quotient.mk s y :=
    Quotient.sound hxy
  calc
    evaluate x = descended (Quotient.mk s x) := (hdesc x).symm
    _ = descended (Quotient.mk s y) := by rw [hq]
    _ = evaluate y := hdesc y

/-- C08. Constancy on classes is necessary and sufficient for a
unique decoder on the quotient, including for an empty source. -/
theorem quotient_descent_iff {X : Type u} (s : Setoid X) (e : X → Bool) :
    (∃ d : Quotient s → Bool, (∀ x, d (Quotient.mk s x) = e x) ∧
      ∀ d' : Quotient s → Bool, (∀ x, d' (Quotient.mk s x) = e x) → d' = d) ↔
    ∀ x y, s.r x y → e x = e y := by
  constructor
  · rintro ⟨d, hd, _⟩
    exact quotient_evaluator_constant s e d hd
  · intro h
    refine ⟨Quotient.lift e (fun {x y} => h x y), fun _ => rfl, ?_⟩
    intro d' hd'
    funext q
    exact Quotient.inductionOn q (fun x => hd' x)

/-- C09. For a fixed local product, equal signed defects are equivalent
to equal global verdicts. -/
theorem defect_eq_iff_global_eq (a b g a' b' g' : Int) (hp : a * b = a' * b') :
    defect a b g = defect a' b' g' ↔ g = g' := by
  unfold defect
  rw [hp]
  omega

/-- Without local product invariance a varying global evaluator may
coexist with a constant defect. The two verdicts change together. -/
theorem mixed_global_with_constant_defect :
    ∃ g : Carrier → Int, (∃ x y, sameClass x y ∧ g x ≠ g y) ∧
      ∀ x, defect (g x) 1 (g x) = 0 := by
  refine ⟨fun x => if x.itemId = 0 then 1 else 0,
    ⟨⟨1, 0⟩, ⟨1, 1⟩, rfl, by decide⟩, ?_⟩
  intro x
  simp [defect]

theorem quotient_obstruction_has_a_witness :
    ∃ evaluate : Carrier → Bool, ∃ x y : Carrier,
      sameClass x y ∧ evaluate x = true ∧ evaluate y = false := by
  let x : Carrier := ⟨1, 0⟩
  let y : Carrier := ⟨1, 1⟩
  let evaluate : Carrier → Bool := fun z => z.itemId == 0
  exact ⟨evaluate, x, y, rfl, rfl, rfl⟩

/-! ## Transport on realized reports -/

/-- Restrict the codomain to the values actually reported. This also
covers an empty source. -/
def Image {X : Type u} {R : Type v} (p : X → R) := {r : R // ∃ x, p x = r}

def report {X : Type u} {R : Type v} (p : X → R) (x : X) : Image p :=
  ⟨p x, x, rfl⟩

theorem report_eq_iff {X : Type u} {R : Type v} (p : X → R) (x y : X) :
    report p x = report p y ↔ p x = p y :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Fiber inclusion guarantees the existence of a transport. It does
not certify a particular proposed function. The construction selects a
representative for each realized report by classical choice. -/
theorem transport_exists_iff {X : Type u} {R : Type v} {S : Type w}
    (p : X → R) (q : X → S) :
    (∃ t : Image p → Image q, ∀ x, t (report p x) = report q x) ↔
      ∀ x y, p x = p y → q x = q y := by
  constructor
  · rintro ⟨t, ht⟩ x y h
    apply (report_eq_iff q x y).mp
    rw [← ht x, ← ht y, (report_eq_iff p x y).mpr h]
  · intro h
    refine ⟨fun r => report q (Classical.choose r.property), ?_⟩
    intro x
    exact (report_eq_iff q _ _).mpr (h _ x (Classical.choose_spec (report p x).property))

theorem invertible_transport_iff {X : Type u} {R : Type v} {S : Type w}
    (p : X → R) (q : X → S) :
    (∃ t : Image p → Image q, ∃ s : Image q → Image p,
      (∀ x, t (report p x) = report q x) ∧
      (∀ r, s (t r) = r) ∧ (∀ r, t (s r) = r)) ↔
    ∀ x y, p x = p y ↔ q x = q y := by
  constructor
  · rintro ⟨t, s, ht, hs, _⟩ x y
    have back : ∀ x, s (report q x) = report p x := by
      intro z
      rw [← ht z, hs]
    exact ⟨(transport_exists_iff p q).mp ⟨t, ht⟩ x y,
      (transport_exists_iff q p).mp ⟨s, back⟩ x y⟩
  · intro h
    obtain ⟨t, ht⟩ := (transport_exists_iff p q).mpr (fun x y => (h x y).mp)
    obtain ⟨s, hs⟩ := (transport_exists_iff q p).mpr (fun x y => (h x y).mpr)
    refine ⟨t, s, ht, ?_, ?_⟩
    · rintro ⟨_, x, rfl⟩
      exact (congrArg s (ht x)).trans (hs x)
    · rintro ⟨_, x, rfl⟩
      exact (congrArg t (hs x)).trans (ht x)

/-- Both encodings are the Boolean identity. Even an invertible
candidate (negation) can fail the required equation. -/
theorem equal_fibers_do_not_validate_chosen_transport :
    (∀ x y : Bool, id x = id y ↔ id x = id y) ∧
    (∀ x : Bool, !(!x) = x) ∧ ¬ (∀ x : Bool, !(id x) = id x) := by
  decide

/-! ## Byte order

The two arithmetic identities hold on all naturals. The encoding
and counting results below use bounded digits. -/
def bigEndian (a b : Nat) : Nat :=
  256 * a + b

def littleEndian (a b : Nat) : Nat :=
  a + 256 * b

theorem direct_agreement_iff (a b : Nat) :
    bigEndian a b = littleEndian a b ↔ a = b := by
  unfold bigEndian littleEndian
  omega

theorem transport_repairs (a b : Nat) :
    littleEndian b a = bigEndian a b := by
  unfold littleEndian bigEndian
  omega

/-- Digit bounds matter for injectivity, even though they are unnecessary
for the two arithmetic identities above. -/
theorem unbounded_digits_collide :
    bigEndian 0 256 = bigEndian 1 0 ∧ (0, 256) ≠ ((1, 0) : Nat × Nat) := by
  decide

abbrev BytePair := Fin 256 × Fin 256

def encode (x : Fin 65536) : BytePair :=
  (⟨x.val / 256, by omega⟩, ⟨x.val % 256, by omega⟩)

def readBig (p : BytePair) : Fin 65536 :=
  ⟨bigEndian p.1.val p.2.val, by unfold bigEndian; omega⟩

def readLittle (p : BytePair) : Fin 65536 :=
  ⟨littleEndian p.1.val p.2.val, by unfold littleEndian; omega⟩

theorem read_encode (x : Fin 65536) : readBig (encode x) = x := by
  apply Fin.ext
  change 256 * (x.val / 256) + x.val % 256 = x.val
  omega

theorem encode_read (p : BytePair) : encode (readBig p) = p := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [encode, readBig, bigEndian] <;> omega

theorem readLittle_swap (p : BytePair) : readLittle p.swap = readBig p :=
  Fin.ext (transport_repairs p.1.val p.2.val)

theorem byte_transport_roundtrip (x : Fin 65536) :
    readLittle (encode x).swap = x :=
  (readLittle_swap _).trans (read_encode x)

theorem readLittle_injective : Function.Injective readLittle := by
  intro p q h
  have he : readBig p.swap = readBig q.swap := by
    rw [← readLittle_swap, ← readLittle_swap]
    exact h
  have hp := congrArg encode he
  rw [encode_read, encode_read] at hp
  exact congrArg Prod.swap hp

def diagonalWord (a : Fin 256) : Fin 65536 := readBig (a, a)

def directPasses : List (Fin 65536) := (List.finRange 256).map diagonalWord

/-- The list enumerates exactly the words decoded correctly without a swap. -/
theorem direct_pass_iff (x : Fin 65536) :
    x ∈ directPasses ↔ readLittle (encode x) = x := by
  constructor
  · intro hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    unfold diagonalWord
    rw [encode_read]
    exact readLittle_swap (a, a)
  · intro hx
    have h : readBig (encode x) = readLittle (encode x) := (read_encode x).trans hx.symm
    have he : (encode x).1 = (encode x).2 :=
      Fin.ext ((direct_agreement_iff _ _).mp (congrArg Fin.val h))
    refine List.mem_map.mpr ⟨(encode x).1, List.mem_finRange _, ?_⟩
    unfold diagonalWord
    exact (congrArg readBig (show ((encode x).1, (encode x).1) = encode x from
      Prod.ext rfl he)).trans (read_encode x)

/-- Distinct words are counted once. The last equality expresses the
failure fraction 255/256 on the full domain by cross multiplication. -/
theorem byte_order_counts :
    directPasses.Nodup ∧ directPasses.length = 256 ∧
    (List.finRange 65536).length = 65536 ∧
    (65536 - directPasses.length) * 256 = 65536 * 255 := by
  have hcount : directPasses.length = 256 := by
    rw [directPasses, List.length_map, List.length_finRange]
  refine ⟨?_, hcount, List.length_finRange, by rw [hcount]⟩
  unfold directPasses List.Nodup
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp ?_ (List.nodup_finRange 256)
  intro a b hab h
  have hp := congrArg encode h
  change encode (readBig (a, a)) = encode (readBig (b, b)) at hp
  rw [encode_read, encode_read] at hp
  exact hab (congrArg Prod.fst hp)

example : bigEndian 1 2 = 258 := by
  decide

example : littleEndian 1 2 = 513 := by
  decide

example : littleEndian 2 1 = 258 := by
  decide

end LGGR3
