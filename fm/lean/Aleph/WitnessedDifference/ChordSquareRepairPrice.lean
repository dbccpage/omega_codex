import WitnessedDifference.NaturalSectionHolonomy

/-!
# Chord square: sections iff both faces are flat, and the repair price

Core-only reconstruction of the legacy repository `19L57G1`, revision
`217130a61a1c591d42f746f7508ffa27b6f7b03b`, from
`research/natural_sections/lean/NaturalSections/TwoComplex.lean` (outer flux, the section
criterion, the outer-blind countermodel), `.../QuotientMass.lean` (gauge coboundary, support
mass, the price trichotomy) and `.../HopFixturePhase.lean` (flux on one edge). The Python
census (`two_complex.py`, `quotient_mass.py` and their receipts, the `Z_N` survey for
`N <= 4`) is not carried.

Layer: structural obstruction. DAG parents: DER-51 and DER-47 sit beside it (they are
Int-valued statements about `C^1 / im d0`; no bridge theorem to them is stated and their
integer tables are not imported). DER-50 is not used as a parent: its module is a different
primal-dual statement. The section machinery is the one of
`WitnessedDifference.NaturalSectionHolonomy` and `WitnessedDifference.FamilyClosureNaturality`:
the phase family here is an instance of `HFamily`, its sections are `HSec`, naturality is
`HIsNatural`, and the closed walks of the two faces are `Walk` values to which
`transport_of_natural` is applied. So "a natural section" means the same thing as there.

Content. A small group structure `Grp` (operation, identity, inverse, five laws as fields, no
commutativity field; the legacy called the same kind of structure `AbGroup`, a misnomer that is
not repeated). Four vertices `V4`, five edges `E5`, an edge assignment `w : E5 -> G`. The
carrier at every vertex is (label, register), the observer sees labels only, a hop adds the edge
phase to the register of the particle with label `true` and fixes the other. The two declared
faces are `T1 = v0 v1 v3` (back across the chord) and `T2 = v0 v3 v2`. Results:
`outer_flux_eq_sum` (outer flux is the face-1 flux composed with the face-2 flux, from the group
laws alone); `section_iff_faces_flat` (a natural section exists iff both face fluxes are the
identity; no commutativity); `outer_zero_but_obstructed` (for every `Phi` different from the
identity there is an assignment with outer flux the identity and no natural section), with a
decided fixture at `Z_3`; the repair price. `d0` is the gauge coboundary of a potential, the
repair of `w` by `theta` has residual `w - d0 theta`, the support mass counts the edges on which
the residual is not the identity. `repair_mass_zero_iff_faces_flat` and
`repair_mass_zero_iff_section` (no commutativity); and, for every `Grp`, commutative or not,
`repair_mass_le_one_iff` (price at most one iff `f1 = 0` or `f2 = 0` or `f2 = -f1`) and
`repair_mass_le_two` (price at most two, always), by two explicit tree potentials and a case
split on the support of the residual. One-edge flux square:
`square_section_iff_flux_zero`.

Minimum. Task: make the edge assignment a coboundary, that is change its values inside its
gauge class `{w - d0 theta}` until it is the identity everywhere (equivalently until it admits a
natural section). Comparison class: the gauge repairs `w - d0 theta`, `theta : V4 -> G`, of the
fixed five-edge chord square. Cost measure: the support mass of the residual (number of edges
whose residual value is not the identity). The price is 0 iff both fluxes vanish; at most 1 iff
the flux pair lies on an axis; at most 2 always. Attainment ("exact") is by decided fixtures at
`Z_3`: `z3_price_zero_exact`, `z3_price_one_exact` and `z3_price_two_exact` give an assignment
whose price is exactly 0, exactly 1 and exactly 2. The two upper-bound statements are bounds in
general; the price is exact only at these fixtures.

Admissions: chosen carriers `V4`, `E5` and `Bool` for the two labels; the register type `G` is
any type with a `Grp` structure (supplied, not finite, not decidable); `DecidableEq G` for the
support mass only; the hop rule (a declared adjacency of the five edges, phases supplied by
`w`, the register of the label-`true` particle moves, the other particle is frozen); the two
faces are declared; the support mass is a chosen cost measure. No commutativity is assumed
anywhere. The fixture group `zmod3` is `Fin 3` with addition.

Negative fixtures. `outer_zero_but_obstructed` needs `Phi` different from the identity:
`ctr_identity_has_section` shows that at `Phi` equal to the identity the same assignment has a
natural section. `z3_outer_zero_obstructed` is a decided instance with `Phi = 1` in `Z_3`.
`z3_price_one_exact` and `z3_price_two_exact` show that the price is not 0 in general and that
the axis condition of `repair_mass_le_one_iff` can fail. The bounds `repair_mass_le_one_iff` and `repair_mass_le_two` hold for every `Grp`, commutative
or not, so a commutativity hypothesis is not needed and none is carried.

Differences from the legacy. The group structure is `Grp` with differently named fields and no
claim of commutativity. The vertices and edges are inductive types (the legacy used `Fin 4`),
the observer is the label observer on `Bool x G` with readout `Bool x Bool` (the legacy had
`Fin 2` labels), and one generic family `family` over a `PhaseData` serves both the chord square
and the one-edge flux square. The one-edge flux square is the four-cycle with `Phi` on one edge
and no chord; the legacy `HopFixturePhase` family has an extra frozen particle on a separate
edge with two slots (eight objects), which is dropped, so `square_section_iff_flux_zero` is a
restatement on four objects. The legacy `fill_transfers` (with face 1 flat the criterion is face
2) is not carried as a separate statement. The finite `Z_4` instances of the legacy are replaced
by the `Z_3` fixtures. The legacy price bounds carried a commutativity hypothesis and the gauge-class lemmas
(`residual_flux1`, `residual_flux2`, `reaches_of_same_fluxes`); here the bounds are derived for
every `Grp` from two explicit tree potentials, and the gauge-class lemmas are not carried. The
price of non-existence is in terms of support mass only; no L1 or other cost measure is
considered, and nothing is stated about DER-51's integer quotient.

OPEN, not carried: the `Z_N` census; the gauge-class description by flux pairs (legacy `reaches_of_sameClass`); any other cost measure; a bridge to
the integer-valued quotient statements; a larger complex.
-/

namespace WitnessedDifference.ChordSquareRepairPrice

open WitnessedDifference.FamilyClosureNaturality
open WitnessedDifference.NaturalSectionHolonomy

/-! ## 1. A group structure without commutativity -/

/-- A group on `G`: operation, identity, inverse and the laws as fields. There is no field
saying that the operation is commutative. -/
structure Grp (G : Type) where
  op : G → G → G
  e : G
  inv : G → G
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  e_op : ∀ a, op e a = a
  op_e : ∀ a, op a e = a
  op_inv : ∀ a, op a (inv a) = e
  inv_op : ∀ a, op (inv a) a = e

namespace Grp

variable {G : Type} (P : Grp G)

theorem inv_e : P.inv P.e = P.e := by
  have h := P.inv_op P.e
  rw [P.op_e] at h
  exact h

theorem inv_inv (a : G) : P.inv (P.inv a) = a :=
  calc P.inv (P.inv a) = P.op (P.inv (P.inv a)) (P.op (P.inv a) a) := by
        rw [P.inv_op, P.op_e]
    _ = P.op (P.op (P.inv (P.inv a)) (P.inv a)) a := (P.assoc _ _ _).symm
    _ = a := by rw [P.inv_op, P.e_op]

theorem cancel_left {a x : G} (h : P.op a x = a) : x = P.e :=
  calc x = P.op (P.op (P.inv a) a) x := by rw [P.inv_op, P.e_op]
    _ = P.op (P.inv a) (P.op a x) := P.assoc _ _ _
    _ = P.op (P.inv a) a := by rw [h]
    _ = P.e := P.inv_op a

theorem eq_of_op_inv_eq_e {x y : G} (h : P.op x (P.inv y) = P.e) : x = y :=
  calc x = P.op (P.op x (P.inv y)) y := by rw [P.assoc, P.inv_op, P.op_e]
    _ = P.op P.e y := by rw [h]
    _ = y := P.e_op y

theorem eq_inv_of_op_eq_e {x y : G} (h : P.op x y = P.e) : x = P.inv y :=
  calc x = P.op (P.op x y) (P.inv y) := by rw [P.assoc, P.op_inv, P.op_e]
    _ = P.op P.e (P.inv y) := by rw [h]
    _ = P.inv y := P.e_op _

theorem op_inv_cancel (x y : G) : P.op (P.op x y) (P.inv y) = x := by
  rw [P.assoc, P.op_inv, P.op_e]

theorem eq_inv_of_op_eq_e_right {a c : G} (h : P.op a c = P.e) : c = P.inv a :=
  calc c = P.op P.e c := (P.e_op c).symm
    _ = P.op (P.op (P.inv a) a) c := by rw [P.inv_op]
    _ = P.op (P.inv a) (P.op a c) := P.assoc _ _ _
    _ = P.op (P.inv a) P.e := by rw [h]
    _ = P.inv a := P.op_e _

theorem inv_op_rev (x y : G) : P.inv (P.op x y) = P.op (P.inv y) (P.inv x) := by
  have h : P.op (P.op x y) (P.op (P.inv y) (P.inv x)) = P.e := by
    rw [P.assoc, ← P.assoc y, P.op_inv, P.e_op, P.op_inv]
  exact (eq_inv_of_op_eq_e_right P h).symm

theorem assoc3 (φ a b c : G) : P.op (P.op (P.op φ a) b) c = P.op φ (P.op (P.op a b) c) := by
  rw [P.assoc (P.op φ a) b c, P.assoc φ a (P.op b c), ← P.assoc a b c]

/-- Telescoping of potential differences. -/
theorem tele (a b c : G) :
    P.op (P.op (P.inv a) b) (P.op (P.inv b) c) = P.op (P.inv a) c := by
  rw [P.assoc (P.inv a) b, ← P.assoc b (P.inv b) c, P.op_inv, P.e_op]

end Grp

/-! ## 2. The chord square and its phase family -/

/-- The four vertices. -/
inductive V4 where
  | v0 | v1 | v2 | v3
  deriving DecidableEq

/-- The five edges of the chord square: the outer cycle `v0 v1 v3 v2` and the chord `v0 v3`. -/
inductive E5 where
  | e01 | e13 | e32 | e20 | e03
  deriving DecidableEq

/-- A hop structure over a group: a declared adjacency, a phase for each ordered pair of
vertices, antisymmetric (the reverse hop carries the inverse phase). -/
structure PhaseData {G : Type} (P : Grp G) where
  adj : V4 → V4 → Bool
  ph : V4 → V4 → G
  anti : ∀ a b, ph b a = P.inv (ph a b)

variable {G : Type}

/-- Carrier (label, register); the observer sees the labels only. -/
def labelObs (G : Type) : DiffObs (Bool × G) (Bool × Bool) where
  delta x y := (x.1, y.1)
  Zero r := r.1 = r.2
  zero_refl _ := rfl
  zero_symm := fun h => h.symm
  zero_trans := fun h1 h2 => h1.trans h2

section Family

variable {P : Grp G} (D : PhaseData P)

/-- A hop of `a` to `b`: the label-`true` particle's register gains the phase, the other
particle is frozen. -/
def tr (a b : V4) (x : Bool × G) : Bool × G :=
  (x.1, P.op x.2 (cond x.1 (D.ph a b) P.e))

theorem tr_back (a b : V4) (x : Bool × G) : tr D b a (tr D a b x) = x := by
  obtain ⟨l, r⟩ := x
  cases l
  · show (false, P.op (P.op r P.e) P.e) = (false, r)
    rw [P.op_e, P.op_e]
  · show (true, P.op (P.op r (D.ph a b)) (D.ph b a)) = (true, r)
    rw [D.anti a b, P.assoc, P.op_inv, P.op_e]

/-- The hop as a presentation isomorphism of the label observer. -/
def hopIso (a b : V4) : PresIso (labelObs G) (labelObs G) where
  car := ⟨tr D a b, tr D b a, tr_back D b a, tr_back D a b⟩
  res := Bij.rfl' _
  delta_transport _ _ := rfl
  zero_transport _ := Iff.rfl

/-- The phase family of a hop structure, an instance of `HFamily`. -/
def family : HFamily where
  Obj := V4
  car _ := Bool × G
  res _ := Bool × Bool
  obs _ := labelObs G
  Hom a b := PLift (D.adj a b = true)
  iso a b _ := hopIso D a b

/-- The arrow for a hop, with the adjacency decided. -/
def hop (a b : V4) (h : D.adj a b = true := by rfl) : (family D).Hom a b := ⟨h⟩

/-- The pair (label `true` at register `t`, label `false` at the identity). -/
def pairAt (t : G) : NonZeroPair (labelObs G) :=
  ⟨((true, t), (false, P.e)), fun (h : true = false) => Bool.noConfusion h⟩

/-- A potential whose differences are the hop phases gives a natural section. -/
theorem section_of_potential (θ : V4 → G)
    (h : ∀ a b, D.adj a b = true → P.op (θ a) (D.ph a b) = θ b) :
    ∃ s : HSec (family D), HIsNatural (family D) s := by
  refine ⟨fun v => pairAt (P := P) (θ v), fun a b hh => ?_⟩
  apply Subtype.ext
  show ((true, P.op (θ a) (D.ph a b)), (false, P.op P.e P.e)) = ((true, θ b), (false, P.e))
  rw [P.op_e, h a b hh.down]

/-- A closed walk composite that moves registers of label `true` by `F` can fix an admissible
pair only when `F` is the identity: one of the two labels of an admissible pair is `true`, and
what the composite does on label `false` is not used. -/
theorem flux_of_fixed (C : Bool × G → Bool × G) (F : G)
    (ht : ∀ φ, C (true, φ) = (true, P.op φ F))
    (p : NonZeroPair (labelObs G)) (hp : (C p.val.1, C p.val.2) = p.val) : F = P.e := by
  obtain ⟨⟨⟨l1, r1⟩, ⟨l2, r2⟩⟩, hne⟩ := p
  have h1 : C (l1, r1) = (l1, r1) := congrArg Prod.fst hp
  have h2 : C (l2, r2) = (l2, r2) := congrArg Prod.snd hp
  cases l1 <;> cases l2
  · exact absurd rfl hne
  · rw [ht] at h2
    exact P.cancel_left (congrArg Prod.snd h2)
  · rw [ht] at h1
    exact P.cancel_left (congrArg Prod.snd h1)
  · exact absurd rfl hne

end Family

/-- The chord square: five edges with phases `w`; the oriented phase of `a → b` is the edge
value along its orientation and the inverse against it. -/
def chord (P : Grp G) (w : E5 → G) : PhaseData P where
  adj a b := match a, b with
    | .v0, .v1 | .v1, .v0 | .v1, .v3 | .v3, .v1 | .v3, .v2 | .v2, .v3
    | .v2, .v0 | .v0, .v2 | .v0, .v3 | .v3, .v0 => true
    | _, _ => false
  ph a b := match a, b with
    | .v0, .v1 => w .e01
    | .v1, .v0 => P.inv (w .e01)
    | .v1, .v3 => w .e13
    | .v3, .v1 => P.inv (w .e13)
    | .v3, .v2 => w .e32
    | .v2, .v3 => P.inv (w .e32)
    | .v2, .v0 => w .e20
    | .v0, .v2 => P.inv (w .e20)
    | .v0, .v3 => w .e03
    | .v3, .v0 => P.inv (w .e03)
    | _, _ => P.e
  anti a b := by
    cases a <;> cases b <;> first
      | exact (P.inv_e).symm
      | exact (P.inv_inv _).symm
      | rfl

variable (P : Grp G) (w : E5 → G)

/-- The flux of face `T1 = v0 v1 v3 v0`. -/
def flux1 (w : E5 → G) : G := P.op (P.op (w .e01) (w .e13)) (P.inv (w .e03))

/-- The flux of face `T2 = v0 v3 v2 v0`. -/
def flux2 (w : E5 → G) : G := P.op (P.op (w .e03) (w .e32)) (w .e20)

/-- The flux of the outer cycle `v0 v1 v3 v2 v0`. -/
def fluxOuter (w : E5 → G) : G := P.op (P.op (P.op (w .e01) (w .e13)) (w .e32)) (w .e20)

/-- The outer flux is the face-1 flux followed by the face-2 flux: the chord cancels. Only the
group laws are used. -/
theorem outer_flux_eq_sum : fluxOuter P w = P.op (flux1 P w) (flux2 P w) := by
  have key : P.op (P.inv (w .e03)) (P.op (P.op (w .e03) (w .e32)) (w .e20)) =
      P.op (w .e32) (w .e20) := by
    rw [P.assoc (w .e03) (w .e32) (w .e20), ← P.assoc, P.inv_op, P.e_op]
  show P.op (P.op (P.op (w .e01) (w .e13)) (w .e32)) (w .e20) =
    P.op (P.op (P.op (w .e01) (w .e13)) (P.inv (w .e03)))
      (P.op (P.op (w .e03) (w .e32)) (w .e20))
  rw [P.assoc (P.op (w .e01) (w .e13)) (P.inv (w .e03)), key]
  exact P.assoc _ _ _

/-! ## 3. Walking the faces -/

/-- The boundary of face `T1`. -/
def wT1 : Walk (family (chord P w)) .v0 .v0 :=
  .fwd (hop (chord P w) .v0 .v1) (.fwd (hop (chord P w) .v1 .v3)
    (.fwd (hop (chord P w) .v3 .v0) (.nil _)))

/-- The boundary of face `T2`. -/
def wT2 : Walk (family (chord P w)) .v0 .v0 :=
  .fwd (hop (chord P w) .v0 .v3) (.fwd (hop (chord P w) .v3 .v2)
    (.fwd (hop (chord P w) .v2 .v0) (.nil _)))

/-- Registers after a round of face 1. -/
def compT1 (x : Bool × G) : Bool × G :=
  tr (chord P w) .v3 .v0 (tr (chord P w) .v1 .v3 (tr (chord P w) .v0 .v1 x))

/-- Registers after a round of face 2. -/
def compT2 (x : Bool × G) : Bool × G :=
  tr (chord P w) .v2 .v0 (tr (chord P w) .v3 .v2 (tr (chord P w) .v0 .v3 x))

theorem compT1_true (φ : G) : compT1 P w (true, φ) = (true, P.op φ (flux1 P w)) := by
  show (true, P.op (P.op (P.op φ (w .e01)) (w .e13)) (P.inv (w .e03))) = _
  rw [P.assoc3]
  rfl

theorem compT2_true (φ : G) : compT2 P w (true, φ) = (true, P.op φ (flux2 P w)) := by
  show (true, P.op (P.op (P.op φ (w .e03)) (w .e32)) (w .e20)) = _
  rw [P.assoc3]
  rfl

/-- A natural section forces both face fluxes to be the identity. -/
theorem section_fluxes_flat (s : HSec (family (chord P w)))
    (hs : HIsNatural (family (chord P w)) s) : flux1 P w = P.e ∧ flux2 P w = P.e :=
  ⟨flux_of_fixed (P := P) (compT1 P w) (flux1 P w) (compT1_true P w)
      (s .v0) (congrArg Subtype.val (transport_of_natural hs (wT1 P w))),
   flux_of_fixed (P := P) (compT2 P w) (flux2 P w) (compT2_true P w)
      (s .v0) (congrArg Subtype.val (transport_of_natural hs (wT2 P w)))⟩

/-- The potential: identity at `v0`, then along the tree `v0 v1 v3` and the edge `v2 v0`. -/
def thetaOf (w : E5 → G) : V4 → G
  | .v0 => P.e
  | .v1 => w .e01
  | .v2 => P.inv (w .e20)
  | .v3 => P.op (w .e01) (w .e13)

/-- Both faces flat: the potential has the hop phases as differences. -/
theorem potential_steps (h1 : flux1 P w = P.e) (h2 : flux2 P w = P.e) :
    ∀ a b, (chord P w).adj a b = true →
      P.op (thetaOf P w a) ((chord P w).ph a b) = thetaOf P w b := by
  have hc : P.op (w .e01) (w .e13) = w .e03 := P.eq_of_op_inv_eq_e h1
  have hd : P.op (w .e03) (w .e32) = P.inv (w .e20) := P.eq_inv_of_op_eq_e h2
  intro a b hab
  cases a <;> cases b <;> first | exact Bool.noConfusion hab | skip
  · exact P.e_op _
  · exact P.e_op _
  · show P.op P.e (w .e03) = P.op (w .e01) (w .e13)
    rw [P.e_op, hc]
  · exact P.op_inv _
  · rfl
  · exact P.inv_op _
  · show P.op (P.inv (w .e20)) (P.inv (w .e32)) = P.op (w .e01) (w .e13)
    rw [← hd, P.op_inv_cancel, hc]
  · exact h1
  · exact P.op_inv_cancel _ _
  · show P.op (P.op (w .e01) (w .e13)) (w .e32) = P.inv (w .e20)
    rw [hc]
    exact hd

/-- A natural section exists iff both face fluxes are the identity. No commutativity. -/
theorem section_iff_faces_flat :
    (∃ s : HSec (family (chord P w)), HIsNatural (family (chord P w)) s) ↔
      (flux1 P w = P.e ∧ flux2 P w = P.e) :=
  ⟨fun ⟨s, hs⟩ => section_fluxes_flat P w s hs,
   fun ⟨h1, h2⟩ => section_of_potential (chord P w) (thetaOf P w) (potential_steps P w h1 h2)⟩

/-! ## 4. The outer boundary does not see the faces -/

/-- The separating assignment: `Φ` on `v1 v3`, its inverse on `v3 v2`, the identity elsewhere. -/
def wCtr (Φ : G) : E5 → G
  | .e13 => Φ
  | .e32 => P.inv Φ
  | _ => P.e

theorem ctr_flux1 (Φ : G) : flux1 P (wCtr P Φ) = Φ := by
  show P.op (P.op P.e Φ) (P.inv P.e) = Φ
  rw [P.e_op, P.inv_e, P.op_e]

theorem ctr_fluxOuter (Φ : G) : fluxOuter P (wCtr P Φ) = P.e := by
  show P.op (P.op (P.op P.e Φ) (P.inv Φ)) P.e = P.e
  rw [P.op_e, P.e_op, P.op_inv]

/-- For every `Φ` different from the identity, the separating assignment has outer flux the
identity and no natural section. -/
theorem outer_zero_but_obstructed (Φ : G) (hΦ : Φ ≠ P.e) :
    fluxOuter P (wCtr P Φ) = P.e ∧
      ¬ ∃ s : HSec (family (chord P (wCtr P Φ))), HIsNatural (family (chord P (wCtr P Φ))) s :=
  ⟨ctr_fluxOuter P Φ, fun hex => hΦ (by
    rw [← ctr_flux1 P Φ]
    exact ((section_iff_faces_flat P (wCtr P Φ)).mp hex).1)⟩

/-- The hypothesis `Φ ≠ e` is needed: at the identity the same assignment has a natural
section. -/
theorem ctr_identity_has_section :
    ∃ s : HSec (family (chord P (wCtr P P.e))), HIsNatural (family (chord P (wCtr P P.e))) s :=
  (section_iff_faces_flat P (wCtr P P.e)).mpr
    ⟨ctr_flux1 P P.e, by
      show P.op (P.op P.e (P.inv P.e)) P.e = P.e
      rw [P.inv_e, P.op_e, P.op_e]⟩

/-! ## 5. The one-edge flux square -/

/-- The plain four-cycle `v0 v1 v3 v2` with the flux `Φ` on the edge `v0 → v1` and nothing
else. -/
def square (P : Grp G) (Φ : G) : PhaseData P where
  adj a b := match a, b with
    | .v0, .v1 | .v1, .v0 | .v1, .v3 | .v3, .v1 | .v3, .v2 | .v2, .v3
    | .v2, .v0 | .v0, .v2 => true
    | _, _ => false
  ph a b := match a, b with
    | .v0, .v1 => Φ
    | .v1, .v0 => P.inv Φ
    | _, _ => P.e
  anti a b := by
    cases a <;> cases b <;> first
      | exact (P.inv_e).symm
      | exact (P.inv_inv _).symm
      | rfl

/-- The closed walk `v0 v1 v3 v2 v0`. -/
def wSq (Φ : G) : Walk (family (square P Φ)) .v0 .v0 :=
  .fwd (hop (square P Φ) .v0 .v1) (.fwd (hop (square P Φ) .v1 .v3)
    (.fwd (hop (square P Φ) .v3 .v2) (.fwd (hop (square P Φ) .v2 .v0) (.nil _))))

/-- Registers after a round of the square. -/
def compSq (Φ : G) (x : Bool × G) : Bool × G :=
  tr (square P Φ) .v2 .v0 (tr (square P Φ) .v3 .v2
    (tr (square P Φ) .v1 .v3 (tr (square P Φ) .v0 .v1 x)))

theorem compSq_true (Φ φ : G) : compSq P Φ (true, φ) = (true, P.op φ Φ) := by
  show (true, P.op (P.op (P.op (P.op φ Φ) P.e) P.e) P.e) = _
  rw [P.op_e, P.op_e, P.op_e]

/-- Registers in a group, flux `Φ` on one edge of the square: a natural section exists iff
`Φ` is the identity. No decidability of `G`, no commutativity. -/
theorem square_section_iff_flux_zero (Φ : G) :
    (∃ s : HSec (family (square P Φ)), HIsNatural (family (square P Φ)) s) ↔ Φ = P.e := by
  constructor
  · rintro ⟨s, hs⟩
    exact flux_of_fixed (P := P) (compSq P Φ) Φ (compSq_true P Φ)
      (s .v0) (congrArg Subtype.val (transport_of_natural hs (wSq P Φ)))
  · intro h
    subst h
    refine section_of_potential (square P P.e) (fun _ => P.e) ?_
    intro a b _
    rw [P.e_op]
    cases a <;> cases b <;> first
      | rfl
      | exact P.inv_e

/-! ## 6. Gauge repair and the support mass -/

/-- Potential difference along `a → b`. -/
def pot (θ : V4 → G) (a b : V4) : G := P.op (P.inv (θ a)) (θ b)

/-- The gauge coboundary of a potential. -/
def d0 (θ : V4 → G) : E5 → G
  | .e01 => pot P θ .v0 .v1
  | .e13 => pot P θ .v1 .v3
  | .e32 => pot P θ .v3 .v2
  | .e20 => pot P θ .v2 .v0
  | .e03 => pot P θ .v0 .v3

/-- The residual of `w` after the gauge repair `θ`: `w - d0 θ` edge by edge. -/
def residual (w : E5 → G) (θ : V4 → G) : E5 → G := fun e => P.op (w e) (P.inv (d0 P θ e))

theorem flux1_d0 (θ : V4 → G) : flux1 P (d0 P θ) = P.e := by
  show P.op (P.op (P.op (P.inv (θ .v0)) (θ .v1)) (P.op (P.inv (θ .v1)) (θ .v3)))
    (P.inv (P.op (P.inv (θ .v0)) (θ .v3))) = P.e
  rw [P.tele, P.inv_op_rev, P.inv_inv, P.tele, P.inv_op]

theorem flux2_d0 (θ : V4 → G) : flux2 P (d0 P θ) = P.e := by
  show P.op (P.op (P.op (P.inv (θ .v0)) (θ .v3)) (P.op (P.inv (θ .v3)) (θ .v2)))
    (P.op (P.inv (θ .v2)) (θ .v0)) = P.e
  rw [P.tele, P.tele, P.inv_op]

/-- Both faces flat: the assignment is the coboundary of `thetaOf`. -/
theorem coboundary_of_flat (h1 : flux1 P w = P.e) (h2 : flux2 P w = P.e) :
    ∀ e, w e = d0 P (thetaOf P w) e := by
  have hc : P.op (w .e01) (w .e13) = w .e03 := P.eq_of_op_inv_eq_e h1
  have hd : P.op (w .e03) (w .e32) = P.inv (w .e20) := P.eq_inv_of_op_eq_e h2
  intro e
  cases e
  · show w .e01 = P.op (P.inv P.e) (w .e01)
    rw [P.inv_e, P.e_op]
  · show w .e13 = P.op (P.inv (w .e01)) (P.op (w .e01) (w .e13))
    rw [← P.assoc, P.inv_op, P.e_op]
  · show w .e32 = P.op (P.inv (P.op (w .e01) (w .e13))) (P.inv (w .e20))
    rw [hc, ← hd, ← P.assoc, P.inv_op, P.e_op]
  · show w .e20 = P.op (P.inv (P.inv (w .e20))) P.e
    rw [P.inv_inv, P.op_e]
  · show w .e03 = P.op (P.inv P.e) (P.op (w .e01) (w .e13))
    rw [P.inv_e, P.e_op, hc]

section Mass

variable [DecidableEq G]

/-- Support indicator: 0 at the identity, 1 elsewhere. -/
def ind (x : G) : Nat := if x = P.e then 0 else 1

theorem ind_zero_iff (x : G) : ind P x = 0 ↔ x = P.e := by
  unfold ind
  cases Decidable.em (x = P.e) with
  | inl h => rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  | inr h => rw [if_neg h]; exact ⟨fun e => absurd e (by decide), fun e => absurd e h⟩

theorem ind_le_one (x : G) : ind P x ≤ 1 := by
  unfold ind
  cases Decidable.em (x = P.e) with
  | inl h => rw [if_pos h]; exact Nat.zero_le 1
  | inr h => rw [if_neg h]; exact Nat.le_refl 1

theorem ind_one_of_ne {x : G} (h : x ≠ P.e) : ind P x = 1 := by
  unfold ind
  rw [if_neg h]

/-- The support mass: the number of edges carrying a value other than the identity. -/
def suppMass (v : E5 → G) : Nat :=
  ind P (v .e01) + ind P (v .e13) + ind P (v .e32) + ind P (v .e20) + ind P (v .e03)

theorem mass_zero_iff (v : E5 → G) : suppMass P v = 0 ↔ ∀ e, v e = P.e := by
  have a1 := ind_zero_iff P (v .e01)
  have a2 := ind_zero_iff P (v .e13)
  have a3 := ind_zero_iff P (v .e32)
  have a4 := ind_zero_iff P (v .e20)
  have a5 := ind_zero_iff P (v .e03)
  unfold suppMass
  constructor
  · intro h e
    cases e
    · exact a1.mp (by omega)
    · exact a2.mp (by omega)
    · exact a3.mp (by omega)
    · exact a4.mp (by omega)
    · exact a5.mp (by omega)
  · intro h
    rw [a1.mpr (h .e01), a2.mpr (h .e13), a3.mpr (h .e32), a4.mpr (h .e20), a5.mpr (h .e03)]

theorem mass_congr {u v : E5 → G} (h : ∀ e, u e = v e) : suppMass P u = suppMass P v := by
  unfold suppMass
  rw [h .e01, h .e13, h .e32, h .e20, h .e03]

/-- Some gauge repair has mass zero iff both face fluxes are the identity. No commutativity. -/
theorem repair_mass_zero_iff_faces_flat :
    (∃ θ : V4 → G, suppMass P (residual P w θ) = 0) ↔ (flux1 P w = P.e ∧ flux2 P w = P.e) := by
  constructor
  · rintro ⟨θ, hm⟩
    have hz := (mass_zero_iff P _).mp hm
    have hfun : w = d0 P θ := funext fun e => P.eq_of_op_inv_eq_e (hz e)
    rw [hfun]
    exact ⟨flux1_d0 P θ, flux2_d0 P θ⟩
  · rintro ⟨h1, h2⟩
    refine ⟨thetaOf P w, (mass_zero_iff P _).mpr fun e => ?_⟩
    show P.op (w e) (P.inv (d0 P (thetaOf P w) e)) = P.e
    rw [← coboundary_of_flat P w h1 h2 e, P.op_inv]

/-- Some gauge repair has mass zero iff a natural section exists. No commutativity. -/
theorem repair_mass_zero_iff_section :
    (∃ θ : V4 → G, suppMass P (residual P w θ) = 0) ↔
      (∃ s : HSec (family (chord P w)), HIsNatural (family (chord P w)) s) :=
  (repair_mass_zero_iff_faces_flat P w).trans (section_iff_faces_flat P w).symm

end Mass

/-! ## 7. Two tree potentials -/

/-- Potential along the path `v0 v1 v3 v2`: the residual vanishes on `v0 v1`, `v1 v3`, `v3 v2`. -/
def treeA (w : E5 → G) : V4 → G
  | .v0 => P.e
  | .v1 => w .e01
  | .v3 => P.op (w .e01) (w .e13)
  | .v2 => P.op (P.op (w .e01) (w .e13)) (w .e32)

/-- Potential along the path `v0 v1`, `v0 v3 v2`: the residual vanishes on `v0 v1`, `v0 v3`,
`v3 v2`. -/
def treeB (w : E5 → G) : V4 → G
  | .v0 => P.e
  | .v1 => w .e01
  | .v3 => w .e03
  | .v2 => P.op (w .e03) (w .e32)

theorem resA_e01 : residual P w (treeA P w) .e01 = P.e := by
  show P.op (w .e01) (P.inv (P.op (P.inv P.e) (w .e01))) = P.e
  rw [P.inv_e, P.e_op, P.op_inv]

theorem resA_e13 : residual P w (treeA P w) .e13 = P.e := by
  show P.op (w .e13) (P.inv (P.op (P.inv (w .e01)) (P.op (w .e01) (w .e13)))) = P.e
  rw [← P.assoc, P.inv_op, P.e_op, P.op_inv]

theorem resA_e32 : residual P w (treeA P w) .e32 = P.e := by
  show P.op (w .e32) (P.inv (P.op (P.inv (P.op (w .e01) (w .e13)))
    (P.op (P.op (w .e01) (w .e13)) (w .e32)))) = P.e
  rw [← P.assoc, P.inv_op, P.e_op, P.op_inv]

theorem resA_e20 : residual P w (treeA P w) .e20 =
    P.op (w .e20) (P.op (P.op (w .e01) (w .e13)) (w .e32)) := by
  show P.op (w .e20) (P.inv (P.op (P.inv (P.op (P.op (w .e01) (w .e13)) (w .e32))) P.e)) = _
  rw [P.op_e, P.inv_inv]

theorem resA_e03 : residual P w (treeA P w) .e03 =
    P.op (w .e03) (P.inv (P.op (w .e01) (w .e13))) := by
  show P.op (w .e03) (P.inv (P.op (P.inv P.e) (P.op (w .e01) (w .e13)))) = _
  rw [P.inv_e, P.e_op]

theorem resB_e01 : residual P w (treeB P w) .e01 = P.e := by
  show P.op (w .e01) (P.inv (P.op (P.inv P.e) (w .e01))) = P.e
  rw [P.inv_e, P.e_op, P.op_inv]

theorem resB_e03 : residual P w (treeB P w) .e03 = P.e := by
  show P.op (w .e03) (P.inv (P.op (P.inv P.e) (w .e03))) = P.e
  rw [P.inv_e, P.e_op, P.op_inv]

theorem resB_e32 : residual P w (treeB P w) .e32 = P.e := by
  show P.op (w .e32) (P.inv (P.op (P.inv (w .e03)) (P.op (w .e03) (w .e32)))) = P.e
  rw [← P.assoc, P.inv_op, P.e_op, P.op_inv]

theorem resB_e20 : residual P w (treeB P w) .e20 =
    P.op (w .e20) (P.op (w .e03) (w .e32)) := by
  show P.op (w .e20) (P.inv (P.op (P.inv (P.op (w .e03) (w .e32))) P.e)) = _
  rw [P.op_e, P.inv_inv]

/-! ## 8. The price: at most one, at most two (for every group, commutative or not) -/

section Price

variable [DecidableEq G]

/-- The price is at most two, for every assignment and every `Grp`. -/
theorem repair_mass_le_two : ∃ θ : V4 → G, suppMass P (residual P w θ) ≤ 2 := by
  have h0 : ind P P.e = 0 := (ind_zero_iff P _).mpr rfl
  have a := ind_le_one P (residual P w (treeA P w) .e20)
  have b := ind_le_one P (residual P w (treeA P w) .e03)
  refine ⟨treeA P w, ?_⟩
  unfold suppMass
  rw [resA_e01, resA_e13, resA_e32, h0]
  omega

/-- A residual of mass at most one on top of a coboundary `d` with both faces flat has its
total on an axis. -/
theorem axes_of_small_residual (d r : E5 → G) (hd1 : flux1 P d = P.e) (hd2 : flux2 P d = P.e)
    (h : suppMass P r ≤ 1) :
    flux1 P (fun e => P.op (r e) (d e)) = P.e ∨ flux2 P (fun e => P.op (r e) (d e)) = P.e ∨
    flux2 P (fun e => P.op (r e) (d e)) = P.inv (flux1 P (fun e => P.op (r e) (d e))) := by
  have l1 := ind_le_one P (r .e01)
  have l2 := ind_le_one P (r .e13)
  have l3 := ind_le_one P (r .e32)
  have l4 := ind_le_one P (r .e20)
  have l5 := ind_le_one P (r .e03)
  unfold suppMass at h
  unfold flux1 at hd1 ⊢
  unfold flux2 at hd2 ⊢
  cases Decidable.em (r .e03 = P.e) with
  | inr n5 =>
    have k5 := ind_one_of_ne P n5
    have z1 : r .e01 = P.e := (ind_zero_iff P _).mp (by omega)
    have z2 : r .e13 = P.e := (ind_zero_iff P _).mp (by omega)
    have z3 : r .e32 = P.e := (ind_zero_iff P _).mp (by omega)
    have z4 : r .e20 = P.e := (ind_zero_iff P _).mp (by omega)
    refine Or.inr (Or.inr ?_)
    have hc : P.op (d .e01) (d .e13) = d .e03 := P.eq_of_op_inv_eq_e hd1
    show P.op (P.op (P.op (r .e03) (d .e03)) (P.op (r .e32) (d .e32))) (P.op (r .e20) (d .e20)) =
      P.inv (P.op (P.op (P.op (r .e01) (d .e01)) (P.op (r .e13) (d .e13)))
        (P.inv (P.op (r .e03) (d .e03))))
    rw [z1, z2, z3, z4, P.e_op, P.e_op, P.e_op, P.e_op, hc, P.inv_op_rev, P.inv_inv,
      P.assoc3, hd2, P.op_e, P.assoc, P.op_inv, P.op_e]
  | inl z5 =>
    cases Decidable.em (r .e32 = P.e ∧ r .e20 = P.e) with
    | inl hz =>
      refine Or.inr (Or.inl ?_)
      show P.op (P.op (P.op (r .e03) (d .e03)) (P.op (r .e32) (d .e32)))
        (P.op (r .e20) (d .e20)) = P.e
      rw [z5, hz.1, hz.2, P.e_op, P.e_op, P.e_op]
      exact hd2
    | inr hn =>
      have z1 : r .e01 = P.e ∧ r .e13 = P.e := by
        cases Decidable.em (r .e32 = P.e) with
        | inl a32 =>
          have k := ind_one_of_ne P (fun a => hn ⟨a32, a⟩)
          exact ⟨(ind_zero_iff P _).mp (by omega), (ind_zero_iff P _).mp (by omega)⟩
        | inr a32 =>
          have k := ind_one_of_ne P a32
          exact ⟨(ind_zero_iff P _).mp (by omega), (ind_zero_iff P _).mp (by omega)⟩
      refine Or.inl ?_
      show P.op (P.op (P.op (r .e01) (d .e01)) (P.op (r .e13) (d .e13)))
        (P.inv (P.op (r .e03) (d .e03))) = P.e
      rw [z5, z1.1, z1.2, P.e_op, P.e_op, P.e_op]
      exact hd1

/-- The price is at most one iff the flux pair is on an axis: `f1 = 0`, `f2 = 0` or the chord's
anti-diagonal `f2 = -f1`. This holds for every `Grp`, commutative or not. -/
theorem repair_mass_le_one_iff :
    (∃ θ : V4 → G, suppMass P (residual P w θ) ≤ 1) ↔
      (flux1 P w = P.e ∨ flux2 P w = P.e ∨ flux2 P w = P.inv (flux1 P w)) := by
  have h0 : ind P P.e = 0 := (ind_zero_iff P _).mpr rfl
  constructor
  · rintro ⟨θ, hm⟩
    have hw : w = fun e => P.op (residual P w θ e) (d0 P θ e) := by
      funext e
      show w e = P.op (P.op (w e) (P.inv (d0 P θ e))) (d0 P θ e)
      rw [P.assoc, P.inv_op, P.op_e]
    have := axes_of_small_residual P (d0 P θ) (residual P w θ) (flux1_d0 P θ) (flux2_d0 P θ) hm
    rw [← hw] at this
    exact this
  · intro hax
    rcases hax with h1 | h2 | h3
    · refine ⟨treeA P w, ?_⟩
      have a := ind_le_one P (residual P w (treeA P w) .e20)
      have r03 : residual P w (treeA P w) .e03 = P.e := by
        rw [resA_e03, P.eq_of_op_inv_eq_e h1, P.op_inv]
      unfold suppMass
      rw [resA_e01, resA_e13, resA_e32, r03, h0]
      omega
    · refine ⟨treeB P w, ?_⟩
      have a := ind_le_one P (residual P w (treeB P w) .e13)
      have r20 : residual P w (treeB P w) .e20 = P.e := by
        rw [resB_e20, P.eq_inv_of_op_eq_e h2, P.op_inv]
      unfold suppMass
      rw [resB_e01, resB_e03, resB_e32, r20, h0]
      omega
    · refine ⟨treeA P w, ?_⟩
      have a := ind_le_one P (residual P w (treeA P w) .e03)
      have r20 : residual P w (treeA P w) .e20 = P.e := by
        have hout : P.op (P.op (P.op (w .e01) (w .e13)) (w .e32)) (w .e20) = P.e := by
          have := outer_flux_eq_sum P w
          rw [h3, P.op_inv] at this
          exact this
        rw [resA_e20, P.eq_inv_of_op_eq_e hout, P.op_inv]
      unfold suppMass
      rw [resA_e01, resA_e13, resA_e32, r20, h0]
      omega

end Price

/-! ## 9. Fixtures at the group Z_3 -/

/-- The two-edge assignment carrying the flux pair `(f1, f2)`: `f1` on `v0 v1`, `f2` on `v3 v2`. -/
def pairRep (f1 f2 : G) : E5 → G
  | .e01 => f1
  | .e32 => f2
  | _ => P.e

theorem pairRep_flux1 (f1 f2 : G) : flux1 P (pairRep P f1 f2) = f1 := by
  show P.op (P.op f1 P.e) (P.inv P.e) = f1
  rw [P.op_e, P.inv_e, P.op_e]

theorem pairRep_flux2 (f1 f2 : G) : flux2 P (pairRep P f1 f2) = f2 := by
  show P.op (P.op P.e f2) P.e = f2
  rw [P.e_op, P.op_e]


/-- The integers modulo 3 as a `Grp`. -/
def zmod3 : Grp (Fin 3) where
  op a b := a + b
  e := 0
  inv x := 0 - x
  assoc := by decide
  e_op := by decide
  op_e := by decide
  op_inv := by decide
  inv_op := by decide

/-- A decided instance of the outer-blind countermodel: in `Z_3` with `Φ = 1`, the outer flux is
the identity and there is no natural section. -/
theorem z3_outer_zero_obstructed :
    ∃ w : E5 → Fin 3, fluxOuter zmod3 w = zmod3.e ∧
      ¬ ∃ s : HSec (family (chord zmod3 w)), HIsNatural (family (chord zmod3 w)) s :=
  ⟨wCtr zmod3 1, outer_zero_but_obstructed zmod3 1 (by decide)⟩

/-- Price exactly 0: the identity assignment is repaired at mass 0. -/
theorem z3_price_zero_exact :
    ∃ θ : V4 → Fin 3, suppMass zmod3 (residual zmod3 (fun _ => zmod3.e) θ) = 0 :=
  (repair_mass_zero_iff_faces_flat zmod3 (fun _ => zmod3.e)).mpr (by decide)

/-- Price exactly 1: the pair `(1, 0)` has no repair of mass 0 and one of mass at most 1. -/
theorem z3_price_one_exact :
    (¬ ∃ θ : V4 → Fin 3, suppMass zmod3 (residual zmod3 (pairRep zmod3 1 0) θ) = 0) ∧
      ∃ θ : V4 → Fin 3, suppMass zmod3 (residual zmod3 (pairRep zmod3 1 0) θ) ≤ 1 :=
  ⟨fun h => absurd ((repair_mass_zero_iff_faces_flat zmod3 _).mp h).1 (by decide),
   (repair_mass_le_one_iff zmod3 (pairRep zmod3 1 0)).mpr (by decide)⟩

/-- Price exactly 2: the pair `(1, 1)` has a repair of mass at most 2 and none of mass at most
1, since `1 ≠ 0` and `1 ≠ -1` in `Z_3`. -/
theorem z3_price_two_exact :
    (∃ θ : V4 → Fin 3, suppMass zmod3 (residual zmod3 (pairRep zmod3 1 1) θ) ≤ 2) ∧
      ¬ ∃ θ : V4 → Fin 3, suppMass zmod3 (residual zmod3 (pairRep zmod3 1 1) θ) ≤ 1 :=
  ⟨repair_mass_le_two zmod3 (pairRep zmod3 1 1),
   fun h => absurd ((repair_mass_le_one_iff zmod3 (pairRep zmod3 1 1)).mp h)
     (by rw [pairRep_flux1, pairRep_flux2]; decide)⟩

end WitnessedDifference.ChordSquareRepairPrice
