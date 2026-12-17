import DiscreteStructures

/- ANA-051 slice 3: normal forms. Mined: NormalForms.CanonicalTerminal/
Route0NF.toCanonical/SplitRetraction/ExactRat; SymbolGame.canonical/
canonical_preserves_meaning/canonical_idempotent/NormalFormResult;
GrammarRewriting.normalizeDigits/Section/cancel. Core only, exact ints. -/
namespace Ana051.NormalForms
/-- A normal-form system: normalization is idempotent and equivalence is
    equality of normal forms (so each class has one canonical rep). -/
structure System (α : Type) where
  nf : α → α
  nf_idempotent : ∀ a, nf (nf a) = nf a
def System.Equiv {α : Type} (s : System α) (a b : α) : Prop := s.nf a = s.nf b
theorem System.equiv_refl {α : Type} (s : System α) (a : α) : s.Equiv a a := rfl
theorem System.equiv_symm {α : Type} {s : System α} {a b : α} :
    s.Equiv a b → s.Equiv b a := Eq.symm
theorem System.equiv_trans {α : Type} {s : System α} {a b c : α} :
    s.Equiv a b → s.Equiv b c → s.Equiv a c := Eq.trans
theorem System.nf_equiv {α : Type} (s : System α) (a : α) : s.Equiv a (s.nf a) := by
  unfold System.Equiv; rw [s.nf_idempotent]
/-- Canonical representatives are exactly the fixed points, and two
    canonical representatives of one class are equal (uniqueness). -/
def System.IsCanonical {α : Type} (s : System α) (a : α) : Prop := s.nf a = a
theorem System.nf_isCanonical {α : Type} (s : System α) (a : α) :
    s.IsCanonical (s.nf a) := s.nf_idempotent a
theorem System.canonical_unique {α : Type} {s : System α} {a b : α}
    (ha : s.IsCanonical a) (hb : s.IsCanonical b) (h : s.Equiv a b) : a = b := by
  unfold System.Equiv System.IsCanonical at *; rw [ha, hb] at h; exact h
theorem System.exists_canonical {α : Type} (s : System α) (a : α) :
    ∃ b, s.IsCanonical b ∧ s.Equiv a b := ⟨s.nf a, s.nf_isCanonical a, s.nf_equiv a⟩
/-! ## Sign normal form on integers: canonical rep is `|x|` -/
def signNF (x : Int) : Int := (x.natAbs : Int)
theorem signNF_nonneg (x : Int) : 0 ≤ signNF x := Int.natCast_nonneg _
theorem signNF_idempotent (x : Int) : signNF (signNF x) = signNF x := by
  simp [signNF]
theorem signNF_of_nonneg {x : Int} (h : 0 ≤ x) : signNF x = x := by
  simp [signNF, Int.natAbs_of_nonneg h]
theorem signNF_neg (x : Int) : signNF (-x) = signNF x := by simp [signNF]
def signSystem : System Int := ⟨signNF, signNF_idempotent⟩
theorem sign_canonical_unique {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : signSystem.Equiv a b) : a = b := by
  have h' : signNF a = signNF b := h
  rwa [signNF_of_nonneg ha, signNF_of_nonneg hb] at h'
/-- Exact cost: normalization never increases L1 cost, and the cost of
    the canonical representative is exactly `|x|`. -/
def cost (x : Int) : Nat := x.natAbs
theorem cost_signNF (x : Int) : cost (signNF x) = cost x := by simp [cost, signNF]
theorem cost_signNF_le (x : Int) : cost (signNF x) ≤ cost x := by
  rw [cost_signNF]; exact Nat.le_refl _
theorem foldl_add_seed_nat (xs : List Nat) (seed : Nat) :
    xs.foldl (· + ·) seed = seed + xs.foldl (· + ·) 0 := by
  induction xs generalizing seed with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]; rw [ih]
    have hz : 0 + x = x := Nat.zero_add x
    rw [hz, ih (seed := x)]; omega
def listCost (xs : List Int) : Nat := (xs.map Int.natAbs).foldl (· + ·) 0
theorem listCost_nil : listCost [] = 0 := rfl
theorem listCost_cons (x : Int) (xs : List Int) :
    listCost (x :: xs) = x.natAbs + listCost xs := by
  unfold listCost
  simp only [List.map_cons, List.foldl_cons]
  rw [foldl_add_seed_nat]; simp
/-- Normalizing a whole signed list preserves exact total cost. -/
theorem listCost_map_signNF (xs : List Int) :
    listCost (xs.map signNF) = listCost xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listCost_cons, ih, signNF]
/-! ## Retraction normal form (mined: `SplitRetraction`, `Section.cancel`) -/
/-- Canonical total retraction, owned by `DiscreteStructures`; this is
    an abbreviation, not a second definition (see adapters below). -/
abbrev Retraction (α β : Type) := Ana051.Discrete.TotalRetraction α β
/-- Normal form induced by a retraction: project down, re-embed up. -/
def Retraction.nf {α β : Type} (r : Retraction α β) (b : β) : β := r.up (r.down b)
theorem Retraction.nf_idempotent {α β : Type} (r : Retraction α β) (b : β) :
    r.nf (r.nf b) = r.nf b := by simp [Retraction.nf, r.retract_id]
def Retraction.system {α β : Type} (r : Retraction α β) : System β :=
  ⟨r.nf, r.nf_idempotent⟩
/-- Retraction normal-form theorem: canonical reps are exactly the image
    of `up`, each class has the unique canonical rep `up (down b)`. -/
theorem Retraction.canonical_iff_image {α β : Type} (r : Retraction α β) (b : β) :
    r.system.IsCanonical b ↔ ∃ a, r.up a = b := by
  constructor
  · intro h; exact ⟨r.down b, h⟩
  · rintro ⟨a, rfl⟩; simp [System.IsCanonical, Retraction.system, Retraction.nf,
      r.retract_id]
theorem Retraction.nf_unique_canonical {α β : Type} (r : Retraction α β) (b : β) :
    r.system.IsCanonical (r.nf b) ∧
      ∀ c, r.system.IsCanonical c → r.system.Equiv b c → c = r.nf b := by
  refine ⟨r.nf_idempotent b, fun c hc he => ?_⟩
  have he' : r.system.Equiv c (r.nf b) := by
    unfold System.Equiv Retraction.system
    simp only [r.nf_idempotent]
    exact he.symm
  exact r.system.canonical_unique hc (r.nf_idempotent b) he'

/-! ## Adapters: total retraction ⇄ partial (lift/forget) normal forms -/
/-- The partial form of a total retraction never refuses, and its
    partial retract is exactly `some` of the total normal form. -/
theorem Retraction.toPartial_retract_eq_nf {α β : Type}
    (r : Retraction α β) (b : β) :
    r.toPartial.retract b = some (r.nf b) := rfl
/-- A partial retraction totalised by an explicit default has normal
    form `lift (forget b).getD default`; on the image this agrees with
    the partial retract, off the image it lands on `lift default` --
    which is exactly the information the default invents. -/
theorem PartialRetraction_toTotal_nf {α β : Type}
    (v : Ana051.Discrete.PartialRetraction α β) (default : α) (b : β) :
    Retraction.nf (v.toTotal default) b = v.lift ((v.forget b).getD default) := rfl
theorem PartialRetraction_toTotal_nf_of_none {α β : Type}
    (v : Ana051.Discrete.PartialRetraction α β) (default : α) {b : β}
    (h : v.forget b = none) :
    Retraction.nf (v.toTotal default) b = v.lift default := by
  simp [Retraction.nf, Ana051.Discrete.PartialRetraction.toTotal, h]
/-- Normal-form preservation under the sign system, stated as a system
    fact: normalizing preserves equivalence class and cost. -/
theorem signNF_preserves {x : Int} :
    signSystem.Equiv x (signNF x) ∧ cost (signNF x) = cost x ∧
      signSystem.IsCanonical (signNF x) :=
  ⟨signSystem.nf_equiv x, cost_signNF x, signSystem.nf_isCanonical x⟩
end Ana051.NormalForms
