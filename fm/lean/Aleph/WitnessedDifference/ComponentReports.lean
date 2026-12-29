/-!
# Component reports: report/query factorization, function gluing, separation

Lean-core statements for the finite parts of the derivation proposals DP-1,
DP-6 and DP-2 (`coda_wdp_derivations_20261006`) over constructive `Int` arithmetic.
Zero `Classical.choice`, AuthorityEffect: None.
-/
namespace WitnessedDifference.ComponentReports

universe u v w

/-! ## DP-1: report/query factorization on the realized image -/

section Factorization

variable {X : Type u} {A : Type v} {B : Type w}

/-- The realized image `P = p(X)` of a report. -/
def Image (p : X → A) : Type v := {a : A // ∃ x, p x = a}

/-- The point `p x` of the realized image. -/
def Image.of (p : X → A) (x : X) : Image p := ⟨p x, x, rfl⟩

/-- `D` is a decoder on the realized image: `D (p x) = q x` for every `x`. -/
def IsDecoder (p : X → A) (q : X → B) (D : Image p → B) : Prop :=
  ∀ x, D (Image.of p x) = q x

/-- `q` is constant on every fibre of `p`. -/
def FiberConstant (p : X → A) (q : X → B) : Prop :=
  ∀ x y, p x = p y → q x = q y

/-- A colliding pair: equal reports and unequal query values. -/
def Collision (p : X → A) (q : X → B) : Prop :=
  ∃ x y, p x = p y ∧ q x ≠ q y

/-- DP-1: given a witness section `sec` on the realized image, a decoder exists iff `q` is fibre-constant. -/
theorem decoder_exists_iff_fiber_constant (p : X → A) (q : X → B)
    (sec : Image p → X) (hsec : ∀ a : Image p, p (sec a) = a.1) :
    (∃ D, IsDecoder p q D) ↔ FiberConstant p q := by
  constructor
  · rintro ⟨D, hD⟩ x y hxy
    have hpt : Image.of p x = Image.of p y := Subtype.ext hxy
    rw [← hD x, ← hD y, hpt]
  · intro hconst
    refine ⟨fun a => q (sec a), ?_⟩
    intro x
    exact hconst _ _ (hsec (Image.of p x))

/-- DP-1: the decoder on the realized image is unique. -/
theorem decoder_unique (p : X → A) (q : X → B) (D E : Image p → B)
    (hD : IsDecoder p q D) (hE : IsDecoder p q E) : D = E := by
  funext a
  obtain ⟨a, x, rfl⟩ := a
  exact (hD x).trans (hE x).symm

/-- DP-1: failure of fibre-constancy is equivalent to a colliding pair (when decidable). -/
theorem not_fiber_constant_iff_collision [DecidableEq B] (p : X → A) (q : X → B)
    [Decidable (Collision p q)] :
    ¬ FiberConstant p q ↔ Collision p q := by
  constructor
  · intro h
    if hc : Collision p q then
      exact hc
    else
      exact False.elim (h (fun x y hxy =>
        if hq : q x = q y then
          hq
        else
          False.elim (hc ⟨x, y, hxy, hq⟩)))
  · rintro ⟨x, y, hxy, hne⟩ hconst
    exact hne (hconst x y hxy)

/-- DP-1: when `q` has decidable equality and `Collision p q` is decidable,
    failure of fibre-constancy is witnessed by a colliding pair. -/
theorem decoder_xor_collision (p : X → A) (q : X → B)
    [Decidable (FiberConstant p q)] :
    (FiberConstant p q ∨ ¬ FiberConstant p q) ∧
      ¬ (FiberConstant p q ∧ Collision p q) := by
  constructor
  · if hf : FiberConstant p q then
      exact Or.inl hf
    else
      exact Or.inr hf
  · rintro ⟨hconst, ⟨x, y, hxy, hne⟩⟩
    exact hne (hconst x y hxy)

/-- DP-1: the empty source has a decoder, even into an empty output type. -/
theorem empty_source_has_decoder (p : Empty → A) (q : Empty → B) :
    ∃ D, IsDecoder p q D := by
  refine ⟨fun a => False.elim (let ⟨x, _⟩ := a.2; nomatch x), ?_⟩
  intro x
  nomatch x

/-- DP-1: factorization transfers from a coarse report `p` to a refinement
`pf` with `p = h ∘ pf`. -/
theorem refinement_transfers {Af : Type v} (pf : X → Af) (h : Af → A)
    (p : X → A) (q : X → B) (hcomm : ∀ x, p x = h (pf x))
    (hcoarse : FiberConstant p q) : FiberConstant pf q := by
  intro x y hxy
  apply hcoarse
  rw [hcomm x, hcomm y, hxy]

/-- The four-point converse countermodel: fine report `id`, coarse report the
first coordinate, query the second coordinate. -/
def fineReport (x : Bool × Bool) : Bool × Bool := x
def coarseReport (x : Bool × Bool) : Bool := x.1
def secondQuery (x : Bool × Bool) : Bool := x.2

/-- DP-1: the converse of refinement transfer fails. -/
theorem refinement_converse_fails :
    FiberConstant fineReport secondQuery ∧
      (∀ x, coarseReport x = Prod.fst (fineReport x)) ∧
      Collision coarseReport secondQuery := by
  refine ⟨?_, fun _ => rfl, ⟨(false, false), (false, true), rfl, by decide⟩⟩
  intro x y hxy
  simp only [fineReport] at hxy
  rw [hxy]

/-- The positive DP-1 fixture `X = {x0,x1,x2}`, `p = (0,0,1)`, with query
values coded `0 ↦ 1`, `1 ↦ 2` (numerators over `3`). -/
def fixtureReport : Fin 3 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨_, _⟩ => 1

/-- Query codes: `1` stands for `1/3`, `2` for `2/3`. -/
def fixtureQueryCode : Fin 3 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨_, _⟩ => 2

/-- The scaled integer query values `(1, 1, 2)` (numerators over `3`). -/
def fixtureQuery (x : Fin 3) : Int := (fixtureQueryCode x : Int)

/-- DP-1: the positive fixture's code query is fibre-constant (by `decide`). -/
theorem fixture_code_fiber_constant :
    FiberConstant fixtureReport fixtureQueryCode := by
  unfold FiberConstant; decide

/-- DP-1: the positive fixture is factorable with explicit decoder `0 ↦ 1`, `_ ↦ 2`. -/
theorem fixture_factorable : ∃ D, IsDecoder fixtureReport fixtureQuery D := by
  refine ⟨fun a => if a.1 == 0 then 1 else 2, ?_⟩
  intro x
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => omega

/-- DP-1 "not sufficient" fixture: constant report, identity query on `{0,1}`;
profile metadata passing does not prevent the collision `(0,1)`. -/
theorem constant_report_collides :
    Collision (fun _ : Bool => (0 : Nat)) (fun b : Bool => b) :=
  ⟨false, true, rfl, by decide⟩

/-- DP-1: a decoder required on all of `A` is not unique outside the image. -/
theorem decoder_off_image_not_unique :
    ∃ D E : Bool → Bool, D ≠ E ∧
      D ((fun _ : Unit => false) ()) = (fun _ : Unit => false) () ∧
      E ((fun _ : Unit => false) ()) = (fun _ : Unit => false) () :=
  ⟨fun _ => false, fun b => b, fun h => by
    have := congrFun h true
    exact Bool.noConfusion this, rfl, rfl⟩

end Factorization

/-! ## DP-6: gluing of total functions on a cover -/

section Gluing

variable {X : Type u} {I : Type v} {B : Type w}

/-- The union of a family of subsets. -/
def Union (U : I → X → Prop) : Type u := {x : X // ∃ i, U i x}

/-- Local sections agree on every pairwise overlap. -/
def Compatible (U : I → X → Prop) (s : (i : I) → {x // U i x} → B) : Prop :=
  ∀ i j x (hi : U i x) (hj : U j x), s i ⟨x, hi⟩ = s j ⟨x, hj⟩

/-- A global function on the union restricting to every local section. -/
def Restricts (U : I → X → Prop) (s : (i : I) → {x // U i x} → B)
    (g : Union U → B) : Prop :=
  ∀ i x (hi : U i x), g ⟨x, i, hi⟩ = s i ⟨x, hi⟩

/-- DP-6: given a cover-index selector `idx` on `Union U`, compatible sections glue to
    exactly one function on the union. -/
theorem glue_exists_unique (U : I → X → Prop) (s : (i : I) → {x // U i x} → B)
    (idx : (y : Union U) → Sigma (fun i : I => PLift (U i y.1)))
    (hc : Compatible U s) : ∃ g, Restricts U s g ∧
      ∀ g', Restricts U s g' → g' = g := by
  refine ⟨fun y => s (idx y).1 ⟨y.1, (idx y).2.down⟩, ?_, ?_⟩
  · intro i x hi
    exact hc _ _ _ _ _
  · intro g' hg'
    funext y
    obtain ⟨x, hx⟩ := y
    exact hg' (idx ⟨x, hx⟩).1 x (idx ⟨x, hx⟩).2.down

/-- DP-6: existence of a restricting global function forces compatibility. -/
theorem compatible_of_restricts (U : I → X → Prop)
    (s : (i : I) → {x // U i x} → B) (g : Union U → B)
    (hg : Restricts U s g) : Compatible U s := by
  intro i j x hi hj
  rw [← hg i x hi, ← hg j x hj]

/-- DP-6: an overlap witness refutes compatibility. -/
theorem not_compatible_iff_witness (U : I → X → Prop)
    (s : (i : I) → {x // U i x} → B) :
    (∃ i j x, ∃ (hi : U i x) (hj : U j x), s i ⟨x, hi⟩ ≠ s j ⟨x, hj⟩) →
      ¬ Compatible U s := by
  rintro ⟨i, j, x, hi, hj, hne⟩ hc
  exact hne (hc i j x hi hj)

/-- DP-6: the empty cover glues uniquely (the empty function). -/
theorem empty_cover_glues (U : Empty → X → Prop)
    (s : (i : Empty) → {x // U i x} → B) :
    ∃ g, Restricts U s g ∧ ∀ g', Restricts U s g' → g' = g := by
  refine ⟨fun y => False.elim (let ⟨i, _⟩ := y.2; nomatch i), ?_, ?_⟩
  · intro i
    nomatch i
  · intro g' _
    funext y
    exact False.elim (let ⟨i, _⟩ := y.2; nomatch i)

/-- A finite presheaf on the cover `{a}, {b}` of `{a,b}`. -/
structure CoverPresheaf where
  G : Type
  LA : Type
  LB : Type
  L0 : Type
  resA : G → LA
  resB : G → LB
  ovA : LA → L0
  ovB : LB → L0
  glob0 : G → L0
  lawA : ∀ g, ovA (resA g) = glob0 g
  lawB : ∀ g, ovB (resB g) = glob0 g

/-- A matching family on the cover. -/
def CoverPresheaf.Matching (F : CoverPresheaf) (la : F.LA) (lb : F.LB) : Prop :=
  F.ovA la = F.ovB lb

/-- A global section extends the family `(la, lb)`. -/
def CoverPresheaf.Extends (F : CoverPresheaf) (la : F.LA) (lb : F.LB)
    (g : F.G) : Prop :=
  F.resA g = la ∧ F.resB g = lb

/-- DP-6: restrictions of a global section always form a matching family. -/
theorem CoverPresheaf.restriction_matches (F : CoverPresheaf) (g : F.G) :
    F.Matching (F.resA g) (F.resB g) := by
  unfold CoverPresheaf.Matching
  rw [F.lawA, F.lawB]

/-- Existence failure: `F(∅) = Unit`, every nonempty context `Bool`,
restrictions between nonempty contexts are identities. -/
def existenceFailure : CoverPresheaf where
  G := Bool
  LA := Bool
  LB := Bool
  L0 := Unit
  resA := id
  resB := id
  ovA := fun _ => ()
  ovB := fun _ => ()
  glob0 := fun _ => ()
  lawA := fun _ => rfl
  lawB := fun _ => rfl

/-- DP-6: the matching family `(false, true)` has no global extension. -/
theorem existence_failure_zero_extensions :
    existenceFailure.Matching (false : Bool) (true : Bool) ∧
      ∀ g, ¬ existenceFailure.Extends (false : Bool) (true : Bool) g := by
  refine ⟨rfl, ?_⟩
  intro g h
  have h1 : g = false := h.1
  have h2 : g = true := h.2
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- Uniqueness failure: `F(X) = Bool`, every proper subset `Unit`. -/
def uniquenessFailure : CoverPresheaf where
  G := Bool
  LA := Unit
  LB := Unit
  L0 := Unit
  resA := fun _ => ()
  resB := fun _ => ()
  ovA := id
  ovB := id
  glob0 := fun _ => ()
  lawA := fun _ => rfl
  lawB := fun _ => rfl

/-- DP-6: the unique matching family has two distinct global extensions. -/
theorem uniqueness_failure_two_extensions :
    uniquenessFailure.Matching () () ∧
      uniquenessFailure.Extends () () (false : Bool) ∧
      uniquenessFailure.Extends () () (true : Bool) ∧ (false ≠ true) :=
  ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, Bool.noConfusion⟩

/-- DP-6: existence for every matching family is surjectivity of the
restriction map onto matching families. -/
theorem CoverPresheaf.every_matching_extends_iff (F : CoverPresheaf) :
    (∀ la lb, F.Matching la lb → ∃ g, F.Extends la lb g) ↔
      ∀ m : {p : F.LA × F.LB // F.Matching p.1 p.2},
        ∃ g, (F.resA g, F.resB g) = m.1 := by
  constructor
  · rintro h ⟨⟨la, lb⟩, hm⟩
    obtain ⟨g, h1, h2⟩ := h la lb hm
    exact ⟨g, by rw [h1, h2]⟩
  · intro h la lb hm
    obtain ⟨g, hg⟩ := h ⟨(la, lb), hm⟩
    exact ⟨g, congrArg Prod.fst hg, congrArg Prod.snd hg⟩

end Gluing

/-! ## DP-2: zero-distance quotient and separation -/

section Separation

/-- An integer-scaled pseudometric on a carrier. -/
structure Pseudometric (S : Type u) where
  d : S → S → Int
  nonneg : ∀ x y, 0 ≤ d x y
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

variable {S : Type u}

/-- The zero-distance relation `Z`. -/
def Pseudometric.Zero (m : Pseudometric S) (x y : S) : Prop := m.d x y = 0

/-- DP-2: the zero-distance relation is an equivalence relation. -/
theorem Pseudometric.zero_equivalence (m : Pseudometric S) :
    Equivalence m.Zero := by
  constructor
  · exact m.self
  · intro x y h
    unfold Pseudometric.Zero at *
    rw [m.symm]; exact h
  · intro x y z hxy hyz
    unfold Pseudometric.Zero at *
    have ht := m.triangle x y z
    have hn := m.nonneg x z
    omega

/-- DP-2: the distance is constant on `Z`-classes. -/
theorem Pseudometric.descends_of_zero (m : Pseudometric S) {s s' t t' : S}
    (hs : m.Zero s s') (ht : m.Zero t t') : m.d s t = m.d s' t' := by
  unfold Pseudometric.Zero at hs ht
  have h1 := m.triangle s s' t
  have h2 := m.triangle s' t' t
  have h3 := m.triangle s' s t'
  have h4 := m.triangle s t t'
  have hs' : m.d s' s = 0 := by rw [m.symm]; exact hs
  have ht' : m.d t' t = 0 := by rw [m.symm]; exact ht
  omega

/-- DP-2: for an equivalence `E`, the inherited formula is well defined iff
`E ⊆ Z`. -/
theorem Pseudometric.well_defined_iff (m : Pseudometric S) (E : S → S → Prop)
    (hE : Equivalence E) :
    (∀ s s' t t', E s s' → E t t' → m.d s t = m.d s' t') ↔
      ∀ s t, E s t → m.Zero s t := by
  constructor
  · intro h s t hst
    have := h s t t t hst (hE.refl t)
    unfold Pseudometric.Zero
    rw [this, m.self]
  · intro h s s' t t' hs ht
    exact m.descends_of_zero (h _ _ hs) (h _ _ ht)

/-- The setoid generated by an equivalence. -/
def setoidOf (E : S → S → Prop) (hE : Equivalence E) : Setoid S := ⟨E, hE⟩

/-- The inherited distance on `S / E` when `E ⊆ Z`. -/
def Pseudometric.quotDist (m : Pseudometric S) (E : S → S → Prop)
    (hE : Equivalence E) (hsub : ∀ s t, E s t → m.Zero s t) :
    Quotient (setoidOf E hE) → Quotient (setoidOf E hE) → Int :=
  @Quotient.lift₂ S S Int (setoidOf E hE) (setoidOf E hE) m.d
    (fun _ _ _ _ hs ht => m.descends_of_zero (hsub _ _ hs) (hsub _ _ ht))

/-- The inherited distance computes on representatives. -/
theorem Pseudometric.quotDist_mk (m : Pseudometric S) (E : S → S → Prop)
    (hE : Equivalence E) (hsub : ∀ s t, E s t → m.Zero s t) (s t : S) :
    m.quotDist E hE hsub (Quotient.mk (setoidOf E hE) s)
      (Quotient.mk (setoidOf E hE) t) = m.d s t := rfl

/-- DP-2: the inherited distance is separated iff `Z ⊆ E` (with `E ⊆ Z`,
iff `E = Z`). -/
theorem Pseudometric.separated_iff (m : Pseudometric S) (E : S → S → Prop)
    (hE : Equivalence E) (hsub : ∀ s t, E s t → m.Zero s t) :
    (∀ a b, m.quotDist E hE hsub a b = 0 → a = b) ↔
      ∀ s t, m.Zero s t → E s t := by
  constructor
  · intro h s t hz
    have := h (Quotient.mk (setoidOf E hE) s) (Quotient.mk (setoidOf E hE) t)
      (by rw [m.quotDist_mk]; exact hz)
    exact Quotient.exact this
  · intro h a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    intro hz
    rw [m.quotDist_mk] at hz
    exact Quotient.sound (h _ _ hz)

/-- The indiscrete pseudometric. -/
def indiscrete (S : Type u) : Pseudometric S where
  d := fun _ _ => 0
  nonneg := fun _ _ => Int.le_refl 0
  self := fun _ => rfl
  symm := fun _ _ => rfl
  triangle := fun _ _ _ => by omega

/-- DP-2: the quotient by the zero relation of the indiscrete pseudometric is
a subsingleton. -/
theorem indiscrete_quotient_singleton :
    ∀ a b : Quotient (setoidOf (indiscrete S).Zero
      (indiscrete S).zero_equivalence), a = b := by
  intro a b
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact Quotient.sound rfl

/-- DP-2: a decoder value within `ε` of two outputs bounds their distance by
`2ε`. -/
theorem fiber_diameter_le (m : Pseudometric S) (u v c : S) (ε : Int)
    (hu : m.d u c ≤ ε) (hv : m.d v c ≤ ε) : m.d u v ≤ 2 * ε := by
  have ht := m.triangle u c v
  have hs : m.d c v = m.d v c := m.symm c v
  omega

/-- DP-2: with gap `Δ` between inequivalent outputs and `2ε < Δ`, a common
decoder value forces equivalence. -/
theorem strict_gap_forces_equivalence (m : Pseudometric S) (E : S → S → Prop)
    (Δ ε : Int) (hgap : ∀ s t, ¬ E s t → Δ ≤ m.d s t) (hstrict : 2 * ε < Δ)
    (u v c : S) [Decidable (E u v)] (hu : m.d u c ≤ ε) (hv : m.d v c ≤ ε) : E u v := by
  if he : E u v then
    exact he
  else
    have h1 := hgap u v he
    have h2 := fiber_diameter_le m u v c ε hu hv
    exact False.elim (by omega)

/-- Absolute value on `Int`. -/
def qabs (x : Int) : Int := if x < 0 then -x else x

/-- The ambient distance `|x - y|` on `Int`. -/
def absMetric : Pseudometric Int where
  d := fun x y => qabs (x - y)
  nonneg := fun x y => by unfold qabs; split <;> omega
  self := fun x => by unfold qabs; split <;> omega
  symm := fun x y => by unfold qabs; split <;> split <;> omega
  triangle := fun x y z => by
    unfold qabs; split <;> split <;> split <;> omega

/-- DP-2: the strict threshold is needed (scaled by 2: outputs `0, 2`, decoder `1`, error `1`). -/
theorem equality_threshold_countermodel :
    absMetric.d 0 1 ≤ 1 ∧ absMetric.d 2 1 ≤ 1 ∧
      2 * (1 : Int) = absMetric.d 0 2 ∧ (0 : Int) ≠ 2 := by
  decide

/-- DP-2 worked example, weights `(1,2)` scaled by `6`:
    `d(a,b) = 8`, `d(a,c) = 6`, `d(b,c) = 10` for `6a = (0,0)`, `6b = (2,3)`, `6c = (6,0)`. -/
def weightedDist (x y : Int × Int) : Int := qabs (x.1 - y.1) + 2 * qabs (x.2 - y.2)

theorem worked_example_distances :
    weightedDist (0, 0) (2, 3) = 8 ∧
      weightedDist (0, 0) (6, 0) = 6 ∧
      weightedDist (2, 3) (6, 0) = 10 := by
  decide

end Separation

end WitnessedDifference.ComponentReports
