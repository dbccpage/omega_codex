**Exact finite statement.** Count labeled action–relation triples \((\alpha,\beta,R)\), with \(\alpha\) an involution on \(\{0,\ldots,i-1\}\), \(\beta\) an involution on \(\{0,\ldots,n-1\}\), and \(R\) preserved by simultaneous action. For \(1\le i\le2\) and \(2\le n\le4\), the counts are:

| Target size \(n\) | Equivariant relations | Total single-valued | Two-element fibres | Two-element fibres with no equivariant selector |
|---:|---:|---:|---:|---:|
| 2 | 34 | 10 | 6 | 2 |
| 3 | 164 | 30 | 30 | 6 |
| 4 | 924 | 96 | 156 | 42 |
| **Total** | **1122** | **136** | **192** | **50** |

Each of the 136 total single-valued relations has exactly one equivariant selector. The minimum obstruction, with size ordered by \((i,n)\) in this class, is the full relation from the trivial singleton to the two-point flip action. These counts are not counts modulo isomorphism.

### Direct proof and scope

* **Selection and equality.** To get unique choice from binary selection, replace each unique output \(y\) by the pair \((y,\mathrm{false}),(y,\mathrm{true})\), and then project away the bit. Conversely, unique choice, used in its dependent form via a sigma carrier, selects the unique off-diagonal partner of each point of each two-element fibre. This partner map is a free involution. `U0FamilySection` then selects the first component of an element of each relation subtype. The reverse implication to `U0FamilySection` applies binary selection to the sigma carrier, with each row specifying one sigma fibre.
* **`UniqueChoiceBool` needs neither `EM` nor `WLEM` to give uniform equality readouts.** In Prop, coverage by two distinct points proves \(x=y\lor x\ne y\) separately for each pair. It does not itself produce a function into `Bool`. Apply `UniqueChoiceBool` to the unique correct bit, with all fibre indices and pairs in one domain. More generally, `UniqueChoiceBool` is equivalent to Boolean comprehension for pointwise propositionally decidable predicates.
* **Orientation prices.** At a supplied point \(a\), a Boolean readout distinguishing \(a\) from its partner is injective by coverage. Conversely, decidable equality gives the readout by comparison with \(a\). The same readout gives the unique pointed map to every target; initiality gives a readout by mapping into the directed Boolean pair. For the less immediate per-object converse, pack an entire predicate family into **one** carrier: take signed tokens in `Option X × Bool` and quotient by equivalence of their truth labels. The unsigned real token at \(x\) has label \(P(x)\); its partner has label \(\neg P(x)\). The two dummy tokens have constant opposite labels. Pointwise propositional decidability makes this quotient a two-point torsor. One propositional equality decision on its carrier gives the entire Boolean classifier, by comparison with the true dummy token. For family orientation, the section supplies the family of points, and the uniform equality theorem supplies the local bills. Here the formal statement uses `exists pick, ...`, not a bare family of forward readouts. To obtain points from a readout alone by selecting its false fibre would require a further argument; having the inverse readout as data avoids that issue.
* **Logic.** `BoolComp ↔ EM ∧ UniqueChoiceBool`, and `DNE ↔ EM → WLEM`. In the standalone presentation below an observer reads into a type, zero means equality of readings, and apartness means inequality of readings. WLEM splits on the equality of the first and intermediate readings to prove cotransitivity. For the converse take the three readings \(\mathrm{False},P,\mathrm{True}\) in the carrier `Prop`. Cotransitivity gives \(\mathrm{False}\ne P\) or \(P\ne\mathrm{True}\), which gives \(\neg\neg P\) or \(\neg P\). Testing zero-stability on readings \(P,\mathrm{True}\) gives DNE. The forward arguments also work for any observer whose zero relation is an equivalence relation.
* **Equivariant separation.** The graph of a total single-valued invariant relation is the graph of an equivariant map: acting on its unique output gives a candidate at the acted-on input, hence the correct output. The Lean theorem for finite search takes an exhaustive target list and a **decision procedure for the relation**, not just decidable equality on the target. A second theorem isolates the equivariance argument for arbitrary Prop-valued relations, assuming ordinary `UniqueChoice` as a hypothesis. In the external category of \(Z/2\)-sets, invariant subsets and their complements interpret classical predicates, and an internally total single-valued relation is the graph of a morphism, also with parameters. The Boolean truth-value object here has **trivial** action. Thus internal `EM`, `BoolComp`, and `UniqueChoice` all hold there, but an internal binary selector or bundle section for the flip torsor would give a fixed point of the flip. There is none. The orbit quotient has one point and the relation permits that entire orbit, but there is still no equivariant lift to the flip carrier. This obstruction uses the flip action on the output `Bool` carrier, not the trivial action on the truth-value object.
* **Census calculation.** If the target action has \(t\) fixed points and \(k\) transpositions, a fixed input row has \(A=\binom t2+k\) invariant two-element choices, of which \(B=\binom t2\) admit an invariant pick. Hence the bad counts for one fixed row and two fixed rows are \(k\) and \(A^2-B^2\). A transposed pair of rows contributes no bad case: make a pick in one row and transport it to the other. For the total single-valued counts, the corresponding counts are \(t,t^2,n\). The counts of all invariant relations for these three source actions are \(2^{t+k},2^{2(t+k)},2^n\). Summing over the labeled target involutions gives the table. The test below uses enumeration rather than these formulas.

```rust
fn add(a: usize, b: usize) -> usize {
    a.checked_add(b).expect("addition overflow")
}

fn mul(a: usize, b: usize) -> usize {
    a.checked_mul(b).expect("multiplication overflow")
}

fn pow(a: usize, b: usize) -> usize {
    a.checked_pow(u32::try_from(b).expect("exponent out of range"))
        .expect("power overflow")
}

fn digits(mut code: usize, base: usize, len: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        out.push(code.checked_rem(base).expect("invalid remainder"));
        code = code.checked_div(base).expect("invalid division");
    }
    assert_eq!(code, 0);
    out
}

fn involutions(n: usize) -> Vec<Vec<usize>> {
    (0..pow(n, n))
        .map(|c| digits(c, n, n))
        .filter(|p| (0..n).all(|x| p[p[x]] == x))
        .collect()
}

fn cell(r: usize, n: usize, x: usize, y: usize) -> bool {
    let shift = u32::try_from(add(mul(n, x), y)).expect("shift out of range");
    r.checked_shr(shift).expect("invalid shift") & 1 == 1
}

fn invariant(r: usize, a: &[usize], b: &[usize]) -> bool {
    let n = b.len();
    (0..a.len()).all(|x| (0..n).all(|y| cell(r, n, x, y) == cell(r, n, a[x], b[y])))
}

fn selectors(r: usize, a: &[usize], b: &[usize]) -> usize {
    let n = b.len();
    let mut count = 0;
    for code in 0..pow(n, a.len()) {
        let f = digits(code, n, a.len());
        if (0..a.len()).all(|x| cell(r, n, x, f[x]) && f[a[x]] == b[f[x]]) {
            count = add(count, 1);
        }
    }
    count
}

#[derive(Debug, Default, PartialEq, Eq)]
struct Census {
    relations: usize,
    single: usize,
    single_fail: usize,
    pairs: usize,
    blocked: usize,
}

fn census(n: usize) -> Census {
    let mut c = Census::default();
    let targets = involutions(n);
    for i in 1..=2 {
        for a in involutions(i) {
            for b in &targets {
                for r in 0..pow(2, mul(i, n)) {
                    if !invariant(r, &a, b) {
                        continue;
                    }
                    c.relations = add(c.relations, 1);
                    let mut single = true;
                    let mut pair = true;
                    for x in 0..i {
                        let mut row = 0;
                        for y in 0..n {
                            if cell(r, n, x, y) {
                                row = add(row, 1);
                            }
                        }
                        single &= row == 1;
                        pair &= row == 2;
                    }
                    if single {
                        c.single = add(c.single, 1);
                        if selectors(r, &a, b) != 1 {
                            c.single_fail = add(c.single_fail, 1);
                        }
                    }
                    if pair {
                        c.pairs = add(c.pairs, 1);
                        if selectors(r, &a, b) == 0 {
                            c.blocked = add(c.blocked, 1);
                        }
                    }
                }
            }
        }
    }
    c
}

#[test]
fn smallest_exhaustive() {
    let a = [0];
    let id = [0, 1];
    let flip = [1, 0];
    let id_expected = [0, 1, 1, 2];
    let flip_invariant = [true, false, false, true];
    for r in 0..4 {
        assert!(invariant(r, &a, &id));
        assert_eq!(selectors(r, &a, &id), id_expected[r]);
        assert_eq!(invariant(r, &a, &flip), flip_invariant[r]);
        assert_eq!(selectors(r, &a, &flip), 0);
    }
    assert_eq!(census(2), Census {
        relations: 34, single: 10, single_fail: 0, pairs: 6, blocked: 2,
    });
}

#[test]
fn larger_census_and_transport_control() {
    assert_eq!(involutions(3).len(), 4);
    assert_eq!(involutions(4).len(), 10);
    assert_eq!(census(3), Census {
        relations: 164, single: 30, single_fail: 0, pairs: 30, blocked: 6,
    });
    assert_eq!(census(4), Census {
        relations: 924, single: 96, single_fail: 0, pairs: 156, blocked: 42,
    });
    let flip = [1, 0];
    assert!(invariant(0b1001, &flip, &flip));
    assert_eq!(selectors(0b1001, &flip, &flip), 1);
    assert!(invariant(0b1111, &flip, &flip));
    assert_eq!(selectors(0b1111, &flip, &flip), 2);
    assert!(!invariant(0b0101, &flip, &flip));
    assert_eq!(selectors(0b0101, &flip, &flip), 0);
}
```

```lean
namespace OWE200

structure Ends (X : Type) where
  swap : X → X
  invol : ∀ x, swap (swap x) = x
  free : ∀ x, swap x ≠ x
  oneOrbit : ∃ a, ∀ x, x = a ∨ x = swap a

structure U0 where
  H : Type
  ends : Ends H

def Two (X : Type) : Prop :=
  ∃ a b : X, a ≠ b ∧ ∀ x, x = a ∨ x = b

def BinarySelection : Prop :=
  ∀ (I Y : Type) (R : I → Y → Prop),
    (∀ i, ∃ a b : Y, a ≠ b ∧ ∀ y, R i y ↔ y = a ∨ y = b) →
    ∃ f : I → Y, ∀ i, R i (f i)

def U0FamilySection : Prop :=
  ∀ (I : Type) (p : I → U0), Nonempty ((i : I) → (p i).H)

def UniqueChoice : Prop :=
  ∀ (X Y : Type) (R : X → Y → Prop),
    (∀ x, ∃ y, R x y) →
    (∀ x y z, R x y → R x z → y = z) →
    ∃ f : X → Y, ∀ x, R x (f x)

def UniqueChoiceBool : Prop :=
  ∀ (X : Type) (R : X → Bool → Prop),
    (∀ x, ∃ y, R x y) →
    (∀ x y z, R x y → R x z → y = z) →
    ∃ f : X → Bool, ∀ x, R x (f x)

def WLEM : Prop := ∀ P : Prop, ¬ P ∨ ¬ ¬ P
def DNE : Prop := ∀ P : Prop, ¬ ¬ P → P
def EM : Prop := ∀ P : Prop, P ∨ ¬ P
def BoolComp : Prop :=
  ∀ (X : Type) (P : X → Prop), ∃ f : X → Bool, ∀ x, P x ↔ f x = true
def PointComp : Prop :=
  ∀ (X : Type) (P : X → Prop), (∀ x, P x ∨ ¬ P x) →
    ∃ f : X → Bool, ∀ x, P x ↔ f x = true

theorem binary_to_unique (h : BinarySelection) : UniqueChoice := by
  intro X Y R ht hu
  have rows : ∀ i, ∃ a b : Y × Bool, a ≠ b ∧
      ∀ z, R i z.1 ↔ z = a ∨ z = b := by
    intro i
    rcases ht i with ⟨a, ha⟩
    refine ⟨(a, false), (a, true), ?_, ?_⟩
    · intro e
      have he := congrArg (fun q : Y × Bool => q.2) e
      cases he
    · intro z
      constructor
      · intro hz
        rcases z with ⟨y, b⟩
        have e : y = a := hu i y a hz ha
        subst y
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      · intro hz
        rcases hz with e | e
        · rw [e]
          exact ha
        · rw [e]
          exact ha
  rcases h X (Y × Bool) (fun i z => R i z.1) rows with ⟨g, hg⟩
  exact ⟨fun i => (g i).1, hg⟩

theorem unique_to_bool (h : UniqueChoice) : UniqueChoiceBool :=
  fun X => h X Bool

private theorem transport_mk {I : Type} {F : I → Type}
    {i : I} {z : Sigma F} (e : z.1 = i) {x : F i}
    (hz : z = ⟨i, x⟩) : (e ▸ z.2) = x := by
  subst z
  rfl

theorem dependent_unique (u : UniqueChoice) (I : Type) (F : I → Type)
    (R : (i : I) → F i → Prop) (ht : ∀ i, ∃ x, R i x)
    (hu : ∀ i x y, R i x → R i y → x = y) :
    ∃ f : (i : I) → F i, ∀ i, R i (f i) := by
  let S : I → Sigma F → Prop := fun i z => ∃ x, z = ⟨i, x⟩ ∧ R i x
  have st : ∀ i, ∃ z, S i z := by
    intro i
    rcases ht i with ⟨x, hx⟩
    exact ⟨⟨i, x⟩, x, rfl, hx⟩
  have su : ∀ i z w, S i z → S i w → z = w := by
    intro i z w hz hw
    rcases hz with ⟨x, ex, hx⟩
    rcases hw with ⟨y, ey, hy⟩
    rw [ex, ey, hu i x y hx hy]
  rcases u I (Sigma F) S st su with ⟨g, hg⟩
  have idx : ∀ i, (g i).1 = i := by
    intro i
    rcases hg i with ⟨x, e, hx⟩
    exact congrArg (fun z : Sigma F => z.1) e
  refine ⟨fun i => idx i ▸ (g i).2, ?_⟩
  intro i
  rcases hg i with ⟨x, e, hx⟩
  rw [transport_mk (idx i) e]
  exact hx

theorem offdiag_unique {X : Type} (h : Two X) (x : X) :
    ∃ y, y ≠ x ∧ ∀ z, z ≠ x → z = y := by
  rcases h with ⟨a, b, hab, cov⟩
  rcases cov x with ex | ex
  · subst x
    refine ⟨b, Ne.symm hab, ?_⟩
    intro z hz
    rcases cov z with e | e
    · exact False.elim (hz e)
    · exact e
  · subst x
    refine ⟨a, hab, ?_⟩
    intro z hz
    rcases cov z with e | e
    · exact e
    · exact False.elim (hz e)

theorem equip_two_family (u : UniqueChoice) (I : Type) (F : I → Type)
    (h : ∀ i, Two (F i)) : Nonempty ((i : I) → Ends (F i)) := by
  let R : (z : Sigma F) → F z.1 → Prop := fun z y => y ≠ z.2
  have ht : ∀ z, ∃ y, R z y := by
    intro z
    rcases offdiag_unique (h z.1) z.2 with ⟨y, hy, _⟩
    exact ⟨y, hy⟩
  have hu : ∀ z y w, R z y → R z w → y = w := by
    intro z y w hy hw
    rcases offdiag_unique (h z.1) z.2 with ⟨v, _, un⟩
    exact (un y hy).trans (un w hw).symm
  rcases dependent_unique u (Sigma F) (fun z => F z.1) R ht hu with ⟨s, hs⟩
  let swap (i : I) (x : F i) : F i := s ⟨i, x⟩
  have free (i : I) (x : F i) : swap i x ≠ x := hs ⟨i, x⟩
  refine ⟨fun i => ⟨swap i, ?_, free i, ?_⟩⟩
  · intro x
    exact hu ⟨i, swap i x⟩ _ _ (free i (swap i x)) (Ne.symm (free i x))
  · rcases h i with ⟨a, b, hab, cov⟩
    have e : b = swap i a := hu ⟨i, a⟩ _ _ (Ne.symm hab) (free i a)
    exact ⟨a, fun x => (cov x).elim Or.inl (fun hx => Or.inr (hx.trans e))⟩

theorem ends_two (p : U0) : Two p.H := by
  rcases p.ends.oneOrbit with ⟨a, cov⟩
  exact ⟨a, p.ends.swap a, Ne.symm (p.ends.free a), cov⟩

theorem binary_factor : BinarySelection ↔ UniqueChoice ∧ U0FamilySection := by
  constructor
  · intro h
    refine ⟨binary_to_unique h, ?_⟩
    intro I p
    let F : I → Type := fun i => (p i).H
    let R : I → Sigma F → Prop := fun i z => z.1 = i
    have rows : ∀ i, ∃ a b : Sigma F, a ≠ b ∧
        ∀ z, R i z ↔ z = a ∨ z = b := by
      intro i
      rcases ends_two (p i) with ⟨a, b, hab, cov⟩
      refine ⟨⟨i, a⟩, ⟨i, b⟩, ?_, ?_⟩
      · intro e
        exact hab (transport_mk (F := F) rfl e)
      · intro z
        constructor
        · intro ez
          rcases z with ⟨j, x⟩
          change j = i at ez
          cases ez
          rcases cov x with e | e
          · exact Or.inl (congrArg (fun v => Sigma.mk _ v) e)
          · exact Or.inr (congrArg (fun v => Sigma.mk _ v) e)
        · intro ez
          rcases ez with e | e
          · exact congrArg (fun w : Sigma F => w.1) e
          · exact congrArg (fun w : Sigma F => w.1) e
    rcases h I (Sigma F) R rows with ⟨f, hf⟩
    have idx : ∀ i, (f i).1 = i := hf
    exact ⟨fun i => idx i ▸ (f i).2⟩
  · intro h I Y R rows
    let F : I → Type := fun i => {y : Y // R i y}
    have two : ∀ i, Two (F i) := by
      intro i
      rcases rows i with ⟨a, b, hab, cov⟩
      let aa : F i := ⟨a, (cov a).mpr (Or.inl rfl)⟩
      let bb : F i := ⟨b, (cov b).mpr (Or.inr rfl)⟩
      refine ⟨aa, bb, ?_, ?_⟩
      · intro e
        exact hab (congrArg (fun x : F i => x.val) e)
      · intro x
        rcases (cov x.val).mp x.property with e | e
        · exact Or.inl (Subtype.ext e)
        · exact Or.inr (Subtype.ext e)
    rcases equip_two_family h.1 I F two with ⟨ends⟩
    rcases h.2 I (fun i => ⟨F i, ends i⟩) with ⟨f⟩
    exact ⟨fun i => (f i).val, fun i => (f i).property⟩

theorem bool_choice_iff_point_comp : UniqueChoiceBool ↔ PointComp := by
  constructor
  · intro h X P cut
    let R : X → Bool → Prop := fun x b => P x ↔ b = true
    apply h X R
    · intro x
      rcases cut x with hp | hn
      · exact ⟨true, fun _ => rfl, fun _ => hp⟩
      · refine ⟨false, fun pp => False.elim (hn pp), ?_⟩
        intro e
        cases e
    · intro x b c hb hc
      cases b <;> cases c
      · rfl
      · have e : false = true := hb.mp (hc.mpr rfl)
        cases e
      · have e : false = true := hc.mp (hb.mpr rfl)
        cases e
      · rfl
  · intro h X R ht hu
    have cut : ∀ x, R x true ∨ ¬ R x true := by
      intro x
      rcases ht x with ⟨b, hb⟩
      cases b
      · right
        intro hp
        cases hu x false true hb hp
      · exact Or.inl hb
    rcases h X (fun x => R x true) cut with ⟨f, hf⟩
    refine ⟨f, ?_⟩
    intro x
    cases e : f x with
    | true =>
      have hp := (hf x).mpr e
      rw [e]
      exact hp
    | false =>
      rcases ht x with ⟨b, hb⟩
      cases b with
      | false =>
        rw [e]
        exact hb
      | true =>
        have contra : false = true := e.symm.trans ((hf x).mp hb)
        cases contra

theorem two_eq_cases {X : Type} (h : Two X) (x y : X) : x = y ∨ x ≠ y := by
  rcases h with ⟨a, b, hab, cov⟩
  rcases cov x with ex | ex <;> rcases cov y with ey | ey
  · exact Or.inl (ex.trans ey.symm)
  · exact Or.inr (fun e => hab (ex.symm.trans (e.trans ey)))
  · exact Or.inr (fun e => hab (ey.symm.trans (e.symm.trans ex)))
  · exact Or.inl (ex.trans ey.symm)

theorem uniform_eqb (u : UniqueChoiceBool) (I : Type) (F : I → Type)
    (h : ∀ i, Two (F i)) :
    ∃ eqb : (i : I) → F i → F i → Bool, ∀ i x y, eqb i x y = true ↔ x = y := by
  let D := Sigma (fun i => F i × F i)
  let P : D → Prop := fun z => z.2.1 = z.2.2
  have cut : ∀ z, P z ∨ ¬ P z := fun z => two_eq_cases (h z.1) z.2.1 z.2.2
  rcases bool_choice_iff_point_comp.mp u D P cut with ⟨f, hf⟩
  exact ⟨fun i x y => f ⟨i, (x, y)⟩, fun i x y => (hf ⟨i, (x, y)⟩).symm⟩

private def decEqOf {X : Type} (f : X → X → Bool)
    (hf : ∀ x y, f x y = true ↔ x = y) : DecidableEq X := fun x y =>
  match e : f x y with
  | true => isTrue ((hf x y).mp e)
  | false => isFalse (fun h => by
      have ee : false = true := e.symm.trans ((hf x y).mpr h)
      cases ee)

structure PtdRel where
  X : Type
  r : X → X → Prop
  a : X
  b : X
  link : r a b

def orient (p : U0) (a : p.H) : PtdRel :=
  ⟨p.H, fun x y => x = a ∧ y = p.ends.swap a, a, p.ends.swap a, ⟨rfl, rfl⟩⟩

def localBill (P : PtdRel) : Prop :=
  ∃ read : P.X → Bool,
    read P.a = false ∧ read P.b = true ∧
    (∀ x, x = if read x then P.b else P.a) ∧
    ∀ x y, P.r x y ↔ read x = false ∧ read y = true

def IsHom (P Q : PtdRel) (f : P.X → Q.X) : Prop :=
  f P.a = Q.a ∧ f P.b = Q.b ∧ ∀ x y, P.r x y → Q.r (f x) (f y)

def Initial (P : PtdRel) : Prop :=
  ∀ Q : PtdRel, ∃ f : P.X → Q.X, IsHom P Q f ∧
    ∀ g : P.X → Q.X, IsHom P Q g → g = f

theorem cover_at (p : U0) (a x : p.H) : x = a ∨ x = p.ends.swap a := by
  rcases p.ends.oneOrbit with ⟨b, cov⟩
  rcases cov a with e | e
  · subst a
    exact cov x
  · subst a
    rw [p.ends.invol b]
    exact (cov x).symm

private theorem local_of_read (p : U0) (a : p.H) (f : p.H → Bool)
    (ha : f a = false) (hb : f (p.ends.swap a) = true) : localBill (orient p a) := by
  refine ⟨f, ha, hb, ?_, ?_⟩
  · intro x
    change x = (if f x then p.ends.swap a else a)
    rcases cover_at p a x with e | e
    · rw [e, ha]
      rfl
    · rw [e, hb]
      rfl
  · intro x y
    change (x = a ∧ y = p.ends.swap a) ↔ (f x = false ∧ f y = true)
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨ha, hb⟩
    · rintro ⟨hx, hy⟩
      refine ⟨?_, ?_⟩
      · rcases cover_at p a x with e | e
        · exact e
        · have ee := hb.symm.trans ((congrArg f e).symm.trans hx)
          cases ee
      · rcases cover_at p a y with e | e
        · have ee := ha.symm.trans ((congrArg f e).symm.trans hy)
          cases ee
        · exact e

theorem oriented_price (p : U0) (a : p.H) :
    localBill (orient p a) ↔ Nonempty (DecidableEq p.H) := by
  constructor
  · rintro ⟨f, ha, hb, rec, hr⟩
    have inj : ∀ x y, f x = f y → x = y := by
      intro x y h
      calc
        x = (if f x then p.ends.swap a else a) := rec x
        _ = (if f y then p.ends.swap a else a) := by rw [h]
        _ = y := (rec y).symm
    refine ⟨fun x y => ?_⟩
    cases (inferInstance : Decidable (f x = f y)) with
    | isTrue e => exact isTrue (inj x y e)
    | isFalse n => exact isFalse (fun e => n (congrArg f e))
  · rintro ⟨d⟩
    letI : DecidableEq p.H := d
    let f (x : p.H) : Bool := if x = a then false else true
    exact local_of_read p a f (if_pos rfl) (if_neg (p.ends.free a))

theorem oriented_initial (p : U0) (a : p.H) :
    Initial (orient p a) ↔ localBill (orient p a) := by
  constructor
  · intro hi
    let B : PtdRel := ⟨Bool, fun x y => x = false ∧ y = true, false, true, ⟨rfl, rfl⟩⟩
    rcases hi B with ⟨f, hf, _⟩
    exact local_of_read p a f hf.1 hf.2.1
  · rintro ⟨read, ha, hb, rec, hr⟩ Q
    have hfa : read a = false := ha
    have hfb : read (p.ends.swap a) = true := hb
    let f (x : p.H) : Q.X := if read x then Q.b else Q.a
    have fa : f a = Q.a := by simp [f, hfa]
    have fb : f (p.ends.swap a) = Q.b := by simp [f, hfb]
    refine ⟨f, ⟨fa, fb, ?_⟩, ?_⟩
    · intro x y hxy
      change x = a ∧ y = p.ends.swap a at hxy
      rw [hxy.1, hxy.2, fa, fb]
      exact Q.link
    · intro g hg
      have ga : g a = Q.a := hg.1
      have gb : g (p.ends.swap a) = Q.b := hg.2.1
      funext x
      rcases cover_at p a x with e | e
      · rw [e, ga, fa]
      · rw [e, gb, fb]

def PerObject : Prop := ∀ p : U0, ∃ a : p.H, localBill (orient p a)
def FamilyOrient : Prop :=
  ∀ (I : Type) (p : I → U0), ∃ pick : (i : I) → (p i).H,
    ∀ i, localBill (orient (p i) (pick i))

private def Q {T : Type} (L : T → Prop) := Quot (fun x y => L x ↔ L y)
private def qmk {T : Type} (L : T → Prop) (t : T) : Q L := Quot.mk _ t
private def qprop {T : Type} (L : T → Prop) : Q L → Prop :=
  Quot.lift L (fun _ _ e => propext e)

private def qswap {T : Type} (L : T → Prop) (s : T → T)
    (opp : ∀ t, L (s t) ↔ ¬ L t) : Q L → Q L :=
  Quot.lift (fun t => qmk L (s t)) (fun x y e =>
    Quot.sound (show L (s x) ↔ L (s y) from
      ⟨fun hx => (opp y).mpr (fun hy => (opp x).mp hx (e.mpr hy)),
       fun hy => (opp x).mpr (fun hx => (opp y).mp hy (e.mp hx))⟩))

private def labelTorsor {T : Type} (L : T → Prop)
    (cut : ∀ t, L t ∨ ¬ L t) (s : T → T) (inv : ∀ t, s (s t) = t)
    (opp : ∀ t, L (s t) ↔ ¬ L t) (z : T) (hz : ¬ L z) : U0 := by
  refine ⟨Q L, ⟨qswap L s opp, ?_, ?_, ?_⟩⟩
  · intro q
    refine Quot.inductionOn q ?_
    intro t
    exact congrArg (qmk L) (inv t)
  · intro q
    refine Quot.inductionOn q ?_
    intro t he
    have e : L (s t) = L t := congrArg (qprop L) he
    have hn : ¬ L t := fun ht => (opp t).mp (Eq.mpr e ht) ht
    exact hn (Eq.mp e ((opp t).mpr hn))
  · refine ⟨qmk L z, ?_⟩
    intro q
    refine Quot.inductionOn q ?_
    intro t
    rcases cut t with ht | hn
    · right
      exact Quot.sound (show L t ↔ L (s z) from
        ⟨fun _ => (opp z).mpr hz, fun _ => ht⟩)
    · left
      exact Quot.sound (show L t ↔ L z from
        ⟨fun hp => False.elim (hn hp), fun hp => False.elim (hz hp)⟩)

private def tokenFlip {X : Type} (t : Option X × Bool) : Option X × Bool :=
  (t.1, !t.2)

private def tokenLabel {X : Type} (P : X → Prop) : Option X × Bool → Prop
  | (none, b) => b = true
  | (some x, false) => P x
  | (some x, true) => ¬ P x

private theorem token_cut {X : Type} (P : X → Prop) (cut : ∀ x, P x ∨ ¬ P x)
    (t : Option X × Bool) : tokenLabel P t ∨ ¬ tokenLabel P t := by
  rcases t with ⟨o, b⟩
  cases o with
  | none =>
    cases b
    · exact Or.inr (fun e => by cases e)
    · exact Or.inl rfl
  | some x =>
    cases b
    · exact cut x
    · exact (cut x).elim (fun hp => Or.inr (fun hn => hn hp)) Or.inl

private theorem token_opp {X : Type} (P : X → Prop) (cut : ∀ x, P x ∨ ¬ P x)
    (t : Option X × Bool) : tokenLabel P (tokenFlip t) ↔ ¬ tokenLabel P t := by
  rcases t with ⟨o, b⟩
  cases o with
  | none => cases b <;> simp [tokenLabel, tokenFlip]
  | some x =>
    cases b
    · exact Iff.rfl
    · change P x ↔ ¬ ¬ P x
      exact ⟨fun hp hn => hn hp,
        fun hh => (cut x).elim (fun hp => hp) (fun hn => False.elim (hh hn))⟩

private def bit {P : Prop} : Decidable P → Bool
  | .isTrue _ => true
  | .isFalse _ => false

private theorem bit_spec {P : Prop} (d : Decidable P) : P ↔ bit d = true := by
  cases d with
  | isTrue hp => exact ⟨fun _ => rfl, fun _ => hp⟩
  | isFalse hn => exact ⟨fun hp => False.elim (hn hp), fun e => by cases e⟩

theorem per_object_iff_bool_choice : PerObject ↔ UniqueChoiceBool := by
  constructor
  · intro h
    apply bool_choice_iff_point_comp.mpr
    intro X P cut
    let L := tokenLabel P
    have inv : ∀ t : Option X × Bool, tokenFlip (tokenFlip t) = t := by
      rintro ⟨o, b⟩
      cases b <;> rfl
    let p := labelTorsor L (token_cut P cut) tokenFlip inv (token_opp P cut)
      (none, false) (fun e => by cases e)
    rcases h p with ⟨a, ha⟩
    rcases (oriented_price p a).mp ha with ⟨d⟩
    let de : DecidableEq (Q L) := d
    let q (x : X) := qmk L (some x, false)
    let qt := qmk L (none, true)
    refine ⟨fun x => bit (de (q x) qt), ?_⟩
    intro x
    have spec : P x ↔ q x = qt := by
      constructor
      · intro hp
        exact Quot.sound (show L (some x, false) ↔ L (none, true) from
          ⟨fun _ => rfl, fun _ => hp⟩)
      · intro e
        have ee : P x = (true = true) := congrArg (qprop L) e
        exact Eq.mpr ee rfl
    exact spec.trans (bit_spec (de (q x) qt))
  · intro u p
    rcases ends_two p with ⟨a, b, hab, cov⟩
    have h : ∀ _ : Unit, Two p.H := fun _ => ⟨a, b, hab, cov⟩
    rcases uniform_eqb u Unit (fun _ => p.H) h with ⟨eqb, he⟩
    exact ⟨a, (oriented_price p a).mpr ⟨decEqOf (eqb ()) (he ())⟩⟩

theorem family_orientation_iff_binary : FamilyOrient ↔ BinarySelection := by
  constructor
  · intro h
    have po : PerObject := by
      intro p
      rcases h Unit (fun _ => p) with ⟨pick, hp⟩
      exact ⟨pick (), hp ()⟩
    have sec : U0FamilySection := by
      intro I p
      rcases h I p with ⟨pick, _⟩
      exact ⟨pick⟩
    -- The local bills are in Prop; the supplied family of points is the data.
    -- Reconstruct UniqueChoice by embedding a uniquely inhabited fibre into
    -- the two copies of that fibre, using its supplied flip.
    have uc : UniqueChoice := by
      intro X Y R ht hu
      let F (i : X) := {y : Y // R i y}
      let p (i : X) : U0 := by
        refine ⟨F i × Bool, ⟨fun z => (z.1, !z.2), ?_, ?_, ?_⟩⟩
        · rintro ⟨z, b⟩
          cases b <;> rfl
        · rintro ⟨z, b⟩ e
          have ee := congrArg (fun w : F i × Bool => w.2) e
          cases b <;> cases ee
        · rcases ht i with ⟨y, hy⟩
          refine ⟨(⟨y, hy⟩, false), ?_⟩
          rintro ⟨z, b⟩
          have ez : z = (⟨y, hy⟩ : F i) := Subtype.ext (hu i z.val y z.property hy)
          cases ez
          cases b
          · exact Or.inl rfl
          · exact Or.inr rfl
      rcases sec X p with ⟨pick⟩
      exact ⟨fun i => (pick i).1.val, fun i => (pick i).1.property⟩
    exact binary_factor.mpr ⟨uc, sec⟩
  · intro h I p
    rcases (binary_factor.mp h).2 I p with ⟨pick⟩
    have u := unique_to_bool (binary_to_unique h)
    rcases uniform_eqb u I (fun i => (p i).H) (fun i => ends_two (p i)) with ⟨eqb, he⟩
    exact ⟨pick, fun i => (oriented_price (p i) (pick i)).mpr
      ⟨decEqOf (eqb i) (he i)⟩⟩

theorem bool_comp_iff : BoolComp ↔ EM ∧ UniqueChoiceBool := by
  constructor
  · intro h
    refine ⟨?_, bool_choice_iff_point_comp.mpr (fun X P _ => h X P)⟩
    intro P
    rcases h Unit (fun _ => P) with ⟨f, hf⟩
    cases e : f () with
    | true => exact Or.inl ((hf ()).mpr e)
    | false =>
      exact Or.inr (fun hp => by
        have ee : false = true := e.symm.trans ((hf ()).mp hp)
        cases ee)
  · intro h X P
    exact bool_choice_iff_point_comp.mp h.2 X P (fun x => h.1 (P x))

theorem dne_iff_em : DNE ↔ EM := by
  constructor
  · intro d P
    exact d (P ∨ ¬ P) (fun h => h (Or.inr (fun hp => h (Or.inl hp))))
  · intro e P h
    exact (e P).elim (fun hp => hp) (fun hn => False.elim (h hn))

theorem em_to_wlem (e : EM) : WLEM :=
  fun P => (e P).elim (fun hp => Or.inr (fun hn => hn hp)) Or.inl

def ObserverCotrans : Prop :=
  ∀ (X Y : Type) (r : X → Y) (x y z : X),
    r x ≠ r z → r x ≠ r y ∨ r y ≠ r z

def ObserverZeroStable : Prop :=
  ∀ (X Y : Type) (r : X → Y) (x y : X), ¬ ¬ (r x = r y) → r x = r y

theorem cotrans_iff_wlem : ObserverCotrans ↔ WLEM := by
  constructor
  · intro h P
    let r : Option Bool → Prop
      | some false => False
      | some true => True
      | none => P
    have ne : r (some false) ≠ r (some true) := fun e => Eq.mpr e True.intro
    rcases h (Option Bool) Prop r (some false) none (some true) ne with hl | hr
    · exact Or.inr (fun hn => hl (propext ⟨False.elim, hn⟩))
    · exact Or.inl (fun hp => hr (propext ⟨fun _ => True.intro, fun _ => hp⟩))
  · intro h X Y r x y z ne
    rcases h (r x = r y) with hn | hnn
    · exact Or.inl hn
    · exact Or.inr (fun e => hnn (fun d => ne (d.trans e)))

theorem zero_stable_iff_dne : ObserverZeroStable ↔ DNE := by
  constructor
  · intro h P hp
    let r : Bool → Prop := fun b => if b then True else P
    have e : r false = r true := h Bool Prop r false true
      (fun hn => hp (fun pp => hn (propext ⟨fun _ => True.intro, fun _ => pp⟩)))
    exact Eq.mpr e True.intro
  · intro h X Y r x y
    exact h (r x = r y)

structure Z2Set where
  X : Type
  act : X → X
  invol : ∀ x, act (act x) = x

def EMap (A B : Z2Set) (f : A.X → B.X) : Prop :=
  ∀ x, f (A.act x) = B.act (f x)

def ERel (A B : Z2Set) (R : A.X → B.X → Prop) : Prop :=
  ∀ x y, R (A.act x) (B.act y) ↔ R x y

def EUnique (A B : Z2Set) : Prop :=
  ∀ R : A.X → B.X → Prop, ERel A B R →
    (∀ x, ∃ y, R x y) → (∀ x y z, R x y → R x z → y = z) →
    ∃ f : A.X → B.X, EMap A B f ∧ ∀ x, R x (f x)

theorem graph_equivariant (A B : Z2Set) (R : A.X → B.X → Prop)
    (e : ERel A B R) (u : ∀ x y z, R x y → R x z → y = z)
    (f : A.X → B.X) (hf : ∀ x, R x (f x)) : EMap A B f :=
  fun x => u (A.act x) _ _ (hf (A.act x)) ((e x (f x)).mpr (hf x))

theorem equiv_unique_of_unique (h : UniqueChoice) (A B : Z2Set) : EUnique A B := by
  intro R e ht hu
  rcases h A.X B.X R ht hu with ⟨f, hf⟩
  exact ⟨f, graph_equivariant A B R e hu f hf, hf⟩

private def search {Y : Type} (P : Y → Prop) (d : ∀ y, Decidable (P y))
    (l : List Y) (h : ∃ y, y ∈ l ∧ P y) : {y // P y} :=
  match l with
  | [] => False.elim (by
      rcases h with ⟨y, hy, _⟩
      simpa using hy)
  | z :: zs =>
    match d z with
    | .isTrue hz => ⟨z, hz⟩
    | .isFalse hz => search P d zs (by
        rcases h with ⟨y, hy, hp⟩
        rcases List.mem_cons.mp hy with e | e
        · exact False.elim (hz (e ▸ hp))
        · exact ⟨y, e, hp⟩)

theorem finite_equiv_unique (A B : Z2Set) (l : List B.X) (cover : ∀ y, y ∈ l)
    (R : A.X → B.X → Prop) (d : ∀ x y, Decidable (R x y))
    (e : ERel A B R) (ht : ∀ x, ∃ y, R x y)
    (hu : ∀ x y z, R x y → R x z → y = z) :
    ∃ f : A.X → B.X, EMap A B f ∧ (∀ x, R x (f x)) ∧
      ∀ g : A.X → B.X, (∀ x, R x (g x)) → g = f := by
  have hl : ∀ x, ∃ y, y ∈ l ∧ R x y := by
    intro x
    rcases ht x with ⟨y, hy⟩
    exact ⟨y, cover y, hy⟩
  let pick (x : A.X) := search (R x) (d x) l (hl x)
  let f (x : A.X) := (pick x).val
  have hf : ∀ x, R x (f x) := fun x => (pick x).property
  exact ⟨f, graph_equivariant A B R e hu f hf, hf,
    fun g hg => funext (fun x => hu x _ _ (hg x) (hf x))⟩

def triv (X : Type) : Z2Set := ⟨X, id, fun _ => rfl⟩
def flip : Z2Set := ⟨Bool, Bool.not, fun b => by cases b <;> rfl⟩

theorem equiv_bool_trivial (h : UniqueChoiceBool) (A : Z2Set) :
    EUnique A (triv Bool) := by
  intro R e ht hu
  rcases h A.X R ht hu with ⟨f, hf⟩
  exact ⟨f, graph_equivariant A (triv Bool) R e hu f hf, hf⟩

theorem equiv_trivial_bool_iff :
    (∀ X : Type, EUnique (triv X) (triv Bool)) ↔ UniqueChoiceBool := by
  constructor
  · intro h X R ht hu
    rcases h X R (fun _ _ => Iff.rfl) ht hu with ⟨f, _, hf⟩
    exact ⟨f, hf⟩
  · intro h X
    exact equiv_bool_trivial h (triv X)

def EBinary : Prop :=
  ∀ (A B : Z2Set) (R : A.X → B.X → Prop), ERel A B R →
    (∀ x, ∃ a b, a ≠ b ∧ ∀ y, R x y ↔ y = a ∨ y = b) →
    ∃ f : A.X → B.X, EMap A B f ∧ ∀ x, R x (f x)

theorem flip_no_fixed (b : Bool) : !b ≠ b := by
  cases b <;> intro h <;> cases h

theorem flip_no_equiv_map : ¬ ∃ f : Unit → Bool, EMap (triv Unit) flip f := by
  rintro ⟨f, hf⟩
  exact flip_no_fixed (f ()) (hf ()).symm

theorem not_equiv_binary : ¬ EBinary := by
  intro h
  have rows : ∀ _ : Unit, ∃ a b : Bool, a ≠ b ∧
      ∀ y, True ↔ y = a ∨ y = b := by
    intro _
    refine ⟨false, true, ?_, ?_⟩
    · intro e
      cases e
    · intro y
      exact ⟨fun _ => by cases y; exact Or.inl rfl; exact Or.inr rfl,
        fun _ => True.intro⟩
  rcases h (triv Unit) flip (fun _ _ => True) (fun _ _ => Iff.rfl) rows with
    ⟨f, hf, _⟩
  exact flip_no_equiv_map ⟨f, hf⟩

structure ZFamily (A : Z2Set) where
  p : A.X → U0
  act : Sigma (fun i => (p i).H) → Sigma (fun i => (p i).H)
  invol : ∀ z, act (act z) = z
  base : ∀ z, (act z).1 = A.act z.1
  partner : ∀ z,
    act ⟨z.1, (p z.1).ends.swap z.2⟩ =
      ⟨(act z).1, (p (act z).1).ends.swap (act z).2⟩

def EU0Section : Prop :=
  ∀ (A : Z2Set) (F : ZFamily A), ∃ f : (i : A.X) → (F.p i).H,
    ∀ i, F.act ⟨i, f i⟩ = ⟨A.act i, f (A.act i)⟩

def flipU0 : U0 := ⟨Bool, ⟨Bool.not, fun b => by cases b <;> rfl,
  flip_no_fixed, ⟨false, fun b => by
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl⟩⟩⟩

def flipBundle : ZFamily (triv Unit) where
  p := fun _ => flipU0
  act := fun z => ⟨z.1, !z.2⟩
  invol := by
    rintro ⟨i, b⟩
    cases b <;> rfl
  base := fun _ => rfl
  partner := fun _ => rfl

theorem not_equiv_u0_section : ¬ EU0Section := by
  intro h
  rcases h (triv Unit) flipBundle with ⟨f, hf⟩
  have e : !(f ()) = f () :=
    congrArg (fun z : Sigma (fun _ : Unit => Bool) => z.2) (hf ())
  exact flip_no_fixed (f ()) e

def SameFlip (x y : Bool) : Prop := y = x ∨ y = !x

theorem orbit_obstruction :
    (∀ q : Quot SameFlip, q = Quot.mk SameFlip false) ∧
    (∀ b : Bool, Quot.mk SameFlip (!b) = Quot.mk SameFlip b) ∧
    (∀ _ : Unit, ∃ b : Bool, True ∧ ∀ y : Bool, True → SameFlip b y) ∧
    ¬ (∃ f : Unit → Bool, EMap (triv Unit) flip f ∧ ∀ _ : Unit, True) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q
    refine Quot.inductionOn q ?_
    intro b
    cases b
    · rfl
    · exact Quot.sound (Or.inr rfl : SameFlip true false)
  · intro b
    exact Quot.sound (Or.inr (flip.invol b).symm : SameFlip (!b) b)
  · intro _
    refine ⟨false, True.intro, ?_⟩
    intro y _
    cases y
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro ⟨f, hf, _⟩
    exact flip_no_equiv_map ⟨f, hf⟩

end OWE200
```

**Terms and OWE-200 audit.** The direct arguments use the supplied Lean host, two-element coverage in Prop, and the explicitly named choice or logic hypotheses in each implication. The per-object quotient argument uses propositional extensionality and quotient soundness. No comparison-cost order is used, and no placement strictly left of `U0` is claimed. The equivariant obstruction uses equivariant functions and simultaneous-action relations; it is not a counterexample to an unrestricted Lean function claim. In particular, the classical reasoning about the category of \(Z/2\)-sets is external to the Lean declarations. It does not supply a sound interpretation of the whole stated Lean host or settle unqualified host non-implications. The Rust and Lean files are proposals for replay; neither compiler nor the Lean axiom audit was run here. No repository files were modified.

**statement500:** Binary selection factors into unique choice and U0 sections. Boolean unique choice gives uniform equality bits on two-element fibres and prices per-object orientation; family pointed orientation costs binary selection. Equivariant unique choice holds, but the flip torsor has no equivariant section even under internal classical logic. The labeled census gives 136 unique graphs and 50 blocked pair relations. Host independence is not established.

```json
{
  "verdict": "UNKNOWN",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "Direct LT7 implications and equivalences, explicit Z/2-equivariant obstruction, and labeled census for source sizes 1 through 2 and target sizes 2 through 4. The equivariant separation does not settle unqualified Lean-host non-implications.",
  "counterexample": "In the equivariant comparison class only: the full relation from the trivial Unit action to Bool with the flip action has a two-element fibre and no equivariant selector. Its orbit quotient is a singleton.",
  "lean_theorems": [
    "OWE200.binary_to_unique",
    "OWE200.unique_to_bool",
    "OWE200.dependent_unique",
    "OWE200.offdiag_unique",
    "OWE200.equip_two_family",
    "OWE200.ends_two",
    "OWE200.binary_factor",
    "OWE200.bool_choice_iff_point_comp",
    "OWE200.two_eq_cases",
    "OWE200.uniform_eqb",
    "OWE200.cover_at",
    "OWE200.oriented_price",
    "OWE200.oriented_initial",
    "OWE200.per_object_iff_bool_choice",
    "OWE200.family_orientation_iff_binary",
    "OWE200.bool_comp_iff",
    "OWE200.dne_iff_em",
    "OWE200.em_to_wlem",
    "OWE200.cotrans_iff_wlem",
    "OWE200.zero_stable_iff_dne",
    "OWE200.graph_equivariant",
    "OWE200.equiv_unique_of_unique",
    "OWE200.finite_equiv_unique",
    "OWE200.equiv_bool_trivial",
    "OWE200.equiv_trivial_bool_iff",
    "OWE200.flip_no_fixed",
    "OWE200.flip_no_equiv_map",
    "OWE200.not_equiv_binary",
    "OWE200.not_equiv_u0_section",
    "OWE200.orbit_obstruction"
  ],
  "terms": [
    "S0_lean_core_host",
    "U0_free_single_orbit",
    "propext and Quot.sound permitted",
    "Equivariant maps and simultaneous-action relations for the internal separation",
    "An exhaustive target list and a relation decision procedure for the constructive finite-search theorem",
    "Labeled action-relation triples for the finite census"
  ],
  "blockers": [
    "Lean 4.33.0 elaboration, axiom audit, and Rust replay not run",
    "No transfer from the external Z/2-set interpretation to the full stated Lean host is supplied",
    "An unqualified Lean-host non-implication from EM plus UniqueChoiceBool or UniqueChoice to BinarySelection is not established"
  ],
  "statement500": "Binary selection factors into unique choice and U0 sections. Boolean unique choice gives uniform equality bits on two-element fibres and prices per-object orientation; family pointed orientation costs binary selection. Equivariant unique choice holds, but the flip torsor has no equivariant section even under internal classical logic. The labeled census gives 136 unique graphs and 50 blocked pair relations. Host independence is not established."
}
```