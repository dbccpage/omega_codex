import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Statement

open Filter Topology Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype Obj

structure FormLaws : Prop where
  approx : ∀ {ι} [Fintype ι] (Q : Form ι), Q.PosDef → ∃ g : Matrix ι ι ℚ, Function.Injective g.mulVec ∧
    ∀ x, euc ι (re g *ᵥ x) ≤ Q x ∧ Q x ≤ 4 * euc ι (re g *ᵥ x)
  left : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq ι] (u : Matrix κ ι ℚ) (Q : Form κ), Q.PosDef →
    Function.Injective u.mulVec → ∃ p : Matrix ι κ ℚ, p * u = 1 ∧ ∀ y, Q (re u *ᵥ (re p *ᵥ y)) ≤ 4 * Q y
  heavy : ∀ {ι ρ} [Fintype ι] [Fintype ρ] (Q F : Form ι) (b : Matrix ρ ι ℝ), Q.PosDef →
    (∀ x, b *ᵥ x = 0 → F x ≤ Q x) → ∃ R : ℝ, 0 < R ∧ ∀ x, F x ≤ 2 * Q x + R * euc ρ (b *ᵥ x)
  small : ∀ {ι κ} [Fintype ι] [Fintype κ] (Q : Form ι) (Q' : Form κ) (ε : ℝ), Q.PosDef → 0 < ε →
    ∃ δ > 0, ∀ d : Matrix κ ι ℝ, (∀ k i, |d k i| ≤ δ) → ∀ x, Q' (d *ᵥ x) ≤ ε * Q x
  near : ∀ {ι κ} [Fintype ι] [Fintype κ] (a : Matrix κ ι ℝ) (Q : Form ι) (Q' : Form κ) (ε : ℝ), Q.PosDef → 0 < ε →
    ∃ φ : Matrix κ ι ℚ, ∀ x, Q' (a *ᵥ x - re φ *ᵥ x) ≤ ε * Q x
  inj : ∀ {ι κ} [Fintype ι] [Fintype κ] (u : Matrix κ ι ℚ),
    Function.Injective u.mulVec ↔ Function.Injective (re u).mulVec

open Classical in
structure MorLaws (A : Arith) : Prop where
  ok_add : ∀ {κ} [Fintype κ] {X Y : Obj A κ}, X.IsAdmissibleObject → Y.IsAdmissibleObject → (X.add Y).IsAdmissibleObject
  admissible_meet : ∀ {κ} [Fintype κ] {X Y : Obj A κ} r, X.IsAdmissibleObject → Y.IsAdmissibleObject → (X.meet r Y).IsAdmissibleObject
  admissible_plain : ∀ {κ} [Fintype κ] {S : A.M.Sub κ}, A.Word S → (plain S).IsAdmissibleObject
  ok_bot : ∀ κ [Fintype κ], (bot A κ).IsAdmissibleObject
  ok_map : ∀ {κ κ'} [Fintype κ] [Fintype κ'] {X : Obj A κ} (t : Matrix κ' κ ℝ), X.IsAdmissibleObject → (X.map t).IsAdmissibleObject
  admissible_comap : ∀ {κ κ'} [Fintype κ] [Fintype κ'] {Y : Obj A κ'} r (t : Matrix κ' κ ℝ), Y.IsAdmissibleObject → (Y.comap r t).IsAdmissibleObject
  mono : ∀ {κ} [Fintype κ] {X Y : Obj A κ} {r h h'}, X.IsAdmissibleObject → h ≤ h' → Mor r h X Y → Mor r h' X Y
  refl : ∀ {κ} [Fintype κ] {X : Obj A κ} r, X.IsAdmissibleObject → Mor r 0 X X
  on : ∀ {κ} [Fintype κ] {X : Obj A κ} r {S S'}, X.IsAdmissibleObject → S ≤ S' → Mor r 0 (X.on S) (X.on S')
  trans : ∀ {κ} [Fintype κ] {X Y Z : Obj A κ} {r h h'}, X.IsAdmissibleObject → 0 ≤ h → 0 ≤ h' → Mor r h X Y → Mor r h' Y Z →
    Mor r (h + h' + 1) X Z
  inl : ∀ {κ} [Fintype κ] {X Y : Obj A κ} r, X.IsAdmissibleObject → Mor r 1 X (X.add Y)
  inr : ∀ {κ} [Fintype κ] {X Y : Obj A κ} r, Y.IsAdmissibleObject → Mor r 1 Y (X.add Y)
  sup : ∀ {κ} [Fintype κ] {X Y Z : Obj A κ} {r h}, Z.IsAdmissibleObject → Mor r h X Z → Mor r h Y Z → Mor r h (X.add Y) Z
  fst : ∀ {κ} [Fintype κ] {X Y : Obj A κ} r, X.IsAdmissibleObject → Y.IsAdmissibleObject → Mor r 0 (X.meet r Y) X
  snd : ∀ {κ} [Fintype κ] {X Y : Obj A κ} r, X.IsAdmissibleObject → Y.IsAdmissibleObject → Mor r 0 (X.meet r Y) Y
  inf : ∀ {κ} [Fintype κ] {X Y Z : Obj A κ} {r h}, Z.IsAdmissibleObject → Mor r h Z X → Mor r h Z Y → Mor r (h + 1) Z (X.meet r Y)
  top : ∀ {κ} [Fintype κ] {X : Obj A κ} r, X.IsAdmissibleObject → Mor r 1 X (top A κ)
  bot : ∀ {κ} [Fintype κ] (X : Obj A κ) r, Mor r 0 (bot A κ) X
  ren : ∀ {κ} [Fintype κ] {X Y : Obj A κ} {r h} g, Mor r h X Y → Mor r h (X.ren g) (Y.ren g)

open Classical in
structure MapLaws (A : Arith) : Prop where
  map : ∀ {κ κ'} [Fintype κ] [Fintype κ'] {X Y : Obj A κ} {t : Matrix κ' κ ℝ} {r h h'}, X.IsAdmissibleObject → Y.IsAdmissibleObject → 0 ≤ h' →
    Bd h' t → Mor r h X Y → Mor r (h + h' + 1) (X.map t) (Y.map t)
  comap : ∀ {κ κ'} [Fintype κ] [Fintype κ'] {X Y : Obj A κ'} (t : Matrix κ' κ ℝ) {r h}, X.IsAdmissibleObject → 0 ≤ h →
    Mor r h X Y → Mor r (h + 1) (X.comap r t) (Y.comap r t)
  gc₁ : ∀ {κ κ'} [Fintype κ] [Fintype κ'] {X : Obj A κ} {Y : Obj A κ'} {t : Matrix κ' κ ℝ} {r h h'}, X.IsAdmissibleObject →
    0 ≤ h → 0 ≤ h' → Bd h' t → Mor r h (X.map t) Y → Mor r (h + h' + 2) X (Y.comap r t)
  gc₂ : ∀ {κ κ'} [Fintype κ] [Fintype κ'] {X : Obj A κ} {Y : Obj A κ'} {t : Matrix κ' κ ℝ} {r h h'}, X.IsAdmissibleObject → Y.IsAdmissibleObject →
    0 ≤ h' → Bd h' t → Mor r h X (Y.comap r t) → Mor r (h + h' + 1) (X.map t) Y
  close : ∀ {κ κ'} [Fintype κ] [Fintype κ'] {X : Obj A κ} {t t' : Matrix κ' κ ℝ} {r h}, X.IsAdmissibleObject → 0 ≤ r → 0 ≤ h →
    Bd (h - r) (t - t') → Mor r (h + 1) (X.map t) (X.map t')
  mul : ∀ {κ κ' κ''} [Fintype κ] [Fintype κ'] [Fintype κ''] {X : Obj A κ} (t' : Matrix κ'' κ' ℝ)
    {t : Matrix κ' κ ℝ} r {h}, X.IsAdmissibleObject → 0 ≤ h → Bd h t →
    Mor r 0 ((X.map t).map t') (X.map (t' * t)) ∧ Mor r (h + 1) (X.map (t' * t)) ((X.map t).map t')
  one : ∀ {κ} [Fintype κ] {X : Obj A κ} r, X.IsAdmissibleObject → Mor r 0 (X.map 1) X ∧ Mor r 1 X (X.map 1)
  add : ∀ {κ κ'} [Fintype κ] [Fintype κ'] {X : Obj A κ} {t t' : Matrix κ' κ ℝ} r {h}, X.IsAdmissibleObject → 0 ≤ h → Bd h t →
    Bd h t' → Mor r (h + 2) (X.map (t + t')) ((X.map t).add (X.map t'))
  smul : ∀ {κ κ'} [Fintype κ] [Fintype κ'] {X : Obj A κ} (t : Matrix κ' κ ℝ) (z : ℝ) r {h}, X.IsAdmissibleObject → 0 ≤ h →
    |z| ≤ Real.exp h → Mor r (h + 1) (X.map (z • t)) (X.map t)
  zero : ∀ {κ κ'} [Fintype κ] [Fintype κ'] {X : Obj A κ} r, X.IsAdmissibleObject → Mor r 0 (X.map (0 : Matrix κ' κ ℝ)) (bot A κ')

structure LenLaws {A : Arith} (dg : Degree A) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  nonneg : ∀ {κ} [Fintype κ] {X : Obj A κ} r, X.IsAdmissibleObject → 0 ≤ X.len dg r
  bot : ∀ κ [Fintype κ] r, (bot A κ).len dg r = 0
  plain : ∀ {κ} [Fintype κ] (S : A.M.Sub κ) {r}, 0 ≤ r → A.Word S →
    |(plain S).len dg r - r * lg S| ≤ C * mu (card κ)
  modular : ∀ {κ} [Fintype κ] {X Y : Obj A κ} r, X.IsAdmissibleObject → Y.IsAdmissibleObject →
    |(X.add Y).len dg r + (X.meet r Y).len dg r - X.len dg r - Y.len dg r| ≤ C * mu (X.n + Y.n)
  mono : ∀ {κ} [Fintype κ] {X Y : Obj A κ} {r h}, X.IsAdmissibleObject → Y.IsAdmissibleObject → 0 ≤ h → Mor r h X Y →
    X.len dg r ≤ Y.len dg r + C * er h (X.n + Y.n)
  rank : ∀ {κ κ'} [Fintype κ] [Fintype κ'] {X : Obj A κ} {Y : Obj A κ'} {t : Matrix κ' κ ℝ} {r h}, X.IsAdmissibleObject → Y.IsAdmissibleObject →
    0 ≤ r → 0 ≤ h → Bd h t → |((X.map t).add Y).len dg r + (X.meet r (Y.comap r t)).len dg r - X.len dg r -
      Y.len dg r| ≤ C * er h (X.n + Y.n + card κ)
  off : ∀ {κ ρ} [Fintype κ] [Fintype ρ] {X Y : Obj A κ} {b : Matrix ρ X.ι ℝ} {r h}, X.IsAdmissibleObject → Y.IsAdmissibleObject → 0 ≤ r → 0 ≤ h →
    MorOn r h X Y b → ∃ X' : Obj A κ, X'.IsAdmissibleObject ∧ X'.n = X.n ∧ Mor r 0 X' X ∧ Mor r (h + 1) X' Y ∧
      X.len dg r ≤ X'.len dg r + r * card ρ + C * mu (X.n + card ρ)
  defect : ∀ {κ} [Fintype κ] {X Y : Obj A κ} {φ : Matrix Y.ι X.ι ℚ} {r h}, X.IsAdmissibleObject → Y.IsAdmissibleObject → 0 ≤ h →
    X.S.map φ = Y.S → (∀ x, Near r h X Y φ x) → Y.len dg r ≤ X.len dg r +
      (HeightForForm dg X.S X.Q - HeightForForm dg Y.S Y.Q - HeightForForm dg (kerQ φ X.S) X.Q - tauQ φ X.S) + C * er h (X.n + Y.n)
  low : ∀ {κ} [Fintype κ] {X : Obj A κ} {S S' : A.M.Sub X.ι} r, X.IsAdmissibleObject → A.Word S → A.Word S' →
    (X.on (S ⊔ S')).len dg r ≤ ((X.on S).add (X.on S')).len dg r +
      (HeightForForm dg S X.Q + HeightForForm dg S' X.Q - HeightForForm dg (S ⊔ S') X.Q - HeightForForm dg (S ⊓ S') X.Q) + C * mu X.n
  ren : ∀ {κ} [Fintype κ] {X : Obj A κ} r g, X.IsAdmissibleObject → (X.ren g).len dg r = X.len dg r

end HeightLimitLattices
