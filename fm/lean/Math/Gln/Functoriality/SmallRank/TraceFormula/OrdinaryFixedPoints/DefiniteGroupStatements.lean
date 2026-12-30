import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.TowerCohomology
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMExtension.HermitianIdeles
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.FieldWithInvolution
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeOperators
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdConj k}
variable (k N) in
def IsTotallyPosDef (β : B) : Prop := ∀ (φ : k →+* ℂ) (ψ : B →+* Matrix (Fin N) (Fin N) ℂ), IsArch φ ψ → (ψ β).PosDef
def IsPositiveVectorSignature (I : Inf k B N) (β : B) (v : Fin N → ℂ) : Prop :=
  0 < (star v ⬝ᵥ (I.ψ β *ᵥ v)).re ∧
  (∀ y : Fin N → ℂ, y ≠ 0 → star v ⬝ᵥ (I.ψ β *ᵥ y) = 0 → (star y ⬝ᵥ (I.ψ β *ᵥ y)).re < 0) ∧
  ∀ (φ : k →+* ℂ) (ψ : B →+* Matrix (Fin N) (Fin N) ℂ), IsArch φ ψ →
    InfinitePlace.mk φ ≠ InfinitePlace.mk (I.φ.comp (algebraMap k Qb)) → (ψ β).PosDef
structure IsPositiveTwist (I : Inf k B N) (C : AdConj k) (γ : Bˣ) (lam : Qb) (t : Bˣ) (κ : UnitaryTraceComparison.FiniteAdelicUnits k B) : Prop where
  comm : ∀ c : Bˣ, c * γ = γ * c → c * t = t * c ∧ UnitaryTraceComparison.rationalToFiniteAdelicUnits c * κ = κ * UnitaryTraceComparison.rationalToFiniteAdelicUnits c
  tw : ∀ (β : Bˣ) (c : ℚ), 0 < c → star (β : B) = β → (β : B) = algebraMap k B c * (star (γ : B) * β * γ) →
    UnitaryTraceComparison.dgF C κ * UnitaryTraceComparison.rationalToFiniteAdelicUnits β * κ = UnitaryTraceComparison.rationalToFiniteAdelicUnits (β * t) ∧ star ((β * t : Bˣ) : B) = β * t ∧
    ∀ v : Fin N → ℂ, v ≠ 0 → I.ψ γ *ᵥ v = I.φ lam • v → (IsPositiveVectorSignature I (β : B) v ↔ IsTotallyPosDef k N ((β * t : Bˣ) : B))
def ForallUnitaryData₂ (P : ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
    [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k), Prop) : Prop :=
  ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
    [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (S : Finset (Pl k)),
    Hyp k E₀ B N C S → P k E₀ B N C
def Tw : Prop := ForallUnitaryData₂ fun k _ _ _ B _ _ _ _ _ N _ C => ∀ (I : Inf k B N) (γ : Bˣ) (lam : Qb),
  (minpoly k (γ : B)).natDegree = N → aeval lam (minpoly k (γ : B)) = 0 →
  (∃ (β : Bˣ) (c : ℚ), 0 < c ∧ star (β : B) = β ∧ (β : B) = algebraMap k B c * (star (γ : B) * β * γ) ∧
    (IsTotallyPosDef k N (β : B) ∨ ∃ v, v ≠ 0 ∧ I.ψ γ *ᵥ v = I.φ lam • v ∧ IsPositiveVectorSignature I (β : B) v)) →
  ∃ t κ, IsPositiveTwist I C γ lam t κ
def Eig : Prop := ForallUnitaryData₂ fun k _ _ _ B _ _ _ _ _ N _ _ => ∀ (I : Inf k B N) (γ : B),
  (minpoly k γ).natDegree = N →
  (∀ (z : ℂ) (v : Fin N → ℂ), v ≠ 0 → I.ψ γ *ᵥ v = z • v → ∃ lam : Qb, aeval lam (minpoly k γ) = 0 ∧ z = I.φ lam) ∧
  (∀ lam : Qb, aeval lam (minpoly k γ) = 0 → ∃ v : Fin N → ℂ, v ≠ 0 ∧ I.ψ γ *ᵥ v = I.φ lam • v) ∧
  ∀ (z : ℂ) (v v' : Fin N → ℂ), v ≠ 0 → I.ψ γ *ᵥ v = z • v → I.ψ γ *ᵥ v' = z • v' → ∃ a : ℂ, v' = a • v
def Root : Prop := ForallUnitaryData₂ fun k _ _ _ B _ _ _ _ _ N _ _ => ∀ (w : Pl k) (ψ : Spl B N w) (v : Over k w) (γ : B)
  (y d : Matrix (Fin N) (Fin N) (Ew k w)), IsUnit y.det → ψ ((1 : Ew k w) ⊗ₜ[k] γ) * y = y * d →
  (∀ i, i ≠ 0 → d i 0 = 0) → (∀ i j, i ≠ 0 → j ≠ 0 → Valued.v (d i j) < Valued.v (d 0 0)) →
  (minpoly k γ).natDegree = N ∧ ∃! lam : Qb, aeval lam (minpoly k γ) = 0 ∧ ∀ a : k,
    Valued.v (algebraMap k (Ew k w) a) = Valued.v (d 0 0) → ∃ u : (ClosureValuationRing v.P)ˣ, lam = a * ClosureValuationRing.toQ v.P u
def LandherrTotallyPositiveSimilitude : Prop := ForallUnitaryData₂ fun k _ _ _ B _ _ _ _ _ N _ C =>
  (∀ (β : Bˣ) (x : UnitaryTraceComparison.FiniteAdelicUnits k B) ν, star (β : B) = β → IsTotallyPosDef k N (β : B) → Sim C (β : B) x ν →
    ∃ (c : ℚ) (b : Bˣ), 0 < c ∧ (β : B) = algebraMap k B c * (star (b : B) * b)) ∧
  ∀ (b : Bˣ) ν, Sim C (1 : B) (UnitaryTraceComparison.rationalToFiniteAdelicUnits b) ν → ∃ c : ℚ, 0 < c ∧ star (b : B) * b = algebraMap k B c
def Loc : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (S : Finset (Pl k))
  (K : Subgroup (UnitarySimilitudeGroupType B C)) (w : Pl k) (ψ : Spl B N w), Hyp k E₀ B N C S → IsOpen (K : Set (UnitarySimilitudeGroupType B C)) →
  IsCompact (K : Set (UnitarySimilitudeGroupType B C)) → SplitE E₀ w → GoodAt E₀ K ψ →
  let G := UnitarySimilitudeGroupType B C
  let MMs := MM (C := C) ψ
  (∀ m : G, m ∈ MMs ↔ InP ψ m ∧ ∀ j, j ≠ 0 → cw ψ m 0 j = 0) ∧
  IsOpen (LineStabiliser K ψ : Set G) ∧ IsCompact (LineStabiliser K ψ : Set G) ∧
  ActsTriviallyOnIgusa ψ E₀ (1 : G) ∧ (∀ a b : G, ActsTriviallyOnIgusa ψ E₀ a → ActsTriviallyOnIgusa ψ E₀ b → ActsTriviallyOnIgusa ψ E₀ (a * b) ∧ ActsTriviallyOnIgusa ψ E₀ a⁻¹) ∧
  (∀ n m : G, ActsTriviallyOnIgusa ψ E₀ n → m ∈ MMs → ActsTriviallyOnIgusa ψ E₀ (m⁻¹ * n * m)) ∧
  (∀ b ∈ K, InP ψ b → ∃ u : G, ActsTriviallyOnIgusa ψ E₀ u ∧ u ∈ K ∧ b * u⁻¹ ∈ MMs) ∧
  (∀ n : G, ActsTriviallyOnIgusa ψ E₀ n → n ∈ MMs → n ∈ K ∧ ∀ m ∈ MMs, n * m = m * n) ∧
  (∀ δ n : G, δ ∈ MMs → Slope ψ δ → ActsTriviallyOnIgusa ψ E₀ n → ∃ u n₀ : G, ActsTriviallyOnIgusa ψ E₀ u ∧ ActsTriviallyOnIgusa ψ E₀ n₀ ∧ n₀ ∈ MMs ∧
    δ * n = u * (δ * n₀) * u⁻¹) ∧
  (∀ x : G, ActsTriviallyOnIgusa ψ E₀ x → ∃ g : G, g⁻¹ * x * g ∈ K) ∧
  (∀ δ m n : G, δ ∈ MMs → Slope ψ δ → ActsTriviallyOnIgusa ψ E₀ m → ActsTriviallyOnIgusa ψ E₀ n → n ∈ MMs → m * δ * n = δ * m →
    n = 1 ∧ m ∈ MMs) ∧
  (∀ a ∈ LineStabiliser K ψ, ∀ b ∈ LineStabiliser K ψ, ∀ m ∈ MMs, Slope ψ m → ∃ c ∈ LineStabiliser K ψ, ∃ m' ∈ MMs, Slope ψ m' ∧
    a * m * b = c * m' * c⁻¹) ∧
  ∀ c ∈ LineStabiliser K ψ, ∀ m m' : G, m ∈ MMs → m' ∈ MMs → Slope ψ m → Slope ψ m' → c * m = m' * c → c ∈ MMs
def TrCnt : Prop := ∀ (Γ : Type) [Group Γ] (K Δ : Subgroup Γ) (F : Γ → ℤ) (A : Type) (j : A → Γ × Γ),
  HFn K F → (∃ X : Finset Γ, ∀ x, ∃ γ ∈ Δ, ∃ a ∈ X, ∃ b ∈ K, x = γ * a * b) →
  (∀ x, {b | b ∈ K ∧ x * b * x⁻¹ ∈ Δ}.Finite) →
  (∀ α, (j α).1 * (j α).2 * (j α).1⁻¹ ∈ Δ ∧ F (j α).2 ≠ 0) →
  (∀ x g, x * g * x⁻¹ ∈ Δ → F g ≠ 0 → ∃ α, ∃ γ ∈ Δ, ∃ c ∈ K, x = γ * (j α).1 * c ∧ g = c⁻¹ * (j α).2 * c) →
  (∀ α α', ∀ γ ∈ Δ, ∀ c ∈ K, (j α').1 = γ * (j α).1 * c → (j α').2 = c⁻¹ * (j α).2 * c → α = α' ∧ c = 1) →
  Finite A ∧ trOn (DoubleCosetFunctions K Δ) (hk K (rt Γ) F) = ∑ᶠ α, ((F (j α).2 : ℤ) : ℂ)
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k}
variable (C) in
structure LL (E₀ : Fld) (K : Subgroup (UnitarySimilitudeGroupType B C)) {w : Pl k} (ψ : Spl B N w) : Prop where
  inP : ∀ m : UnitarySimilitudeGroupType B C, m ∈ MM (C := C) ψ → InP ψ m
  one : ActsTriviallyOnIgusa ψ E₀ (1 : UnitarySimilitudeGroupType B C)
  mul : ∀ a b : UnitarySimilitudeGroupType B C, ActsTriviallyOnIgusa ψ E₀ a → ActsTriviallyOnIgusa ψ E₀ b → ActsTriviallyOnIgusa ψ E₀ (a * b)
  inv : ∀ a : UnitarySimilitudeGroupType B C, ActsTriviallyOnIgusa ψ E₀ a → ActsTriviallyOnIgusa ψ E₀ a⁻¹
  conj : ∀ n m : UnitarySimilitudeGroupType B C, ActsTriviallyOnIgusa ψ E₀ n → m ∈ MM (C := C) ψ → ActsTriviallyOnIgusa ψ E₀ (m⁻¹ * n * m)
  dec : ∀ b ∈ K, InP ψ b → ∃ u : UnitarySimilitudeGroupType B C, ActsTriviallyOnIgusa ψ E₀ u ∧ u ∈ K ∧ b * u⁻¹ ∈ MM (C := C) ψ
  cen : ∀ n : UnitarySimilitudeGroupType B C, ActsTriviallyOnIgusa ψ E₀ n → n ∈ MM (C := C) ψ → n ∈ K ∧ ∀ m ∈ MM (C := C) ψ, n * m = m * n
  existsMove : ∀ δ n : UnitarySimilitudeGroupType B C, δ ∈ MM (C := C) ψ → Slope ψ δ → ActsTriviallyOnIgusa ψ E₀ n → ∃ u n₀ : UnitarySimilitudeGroupType B C, ActsTriviallyOnIgusa ψ E₀ u ∧
    ActsTriviallyOnIgusa ψ E₀ n₀ ∧ n₀ ∈ MM (C := C) ψ ∧ δ * n = u * (δ * n₀) * u⁻¹
  stab : ∀ x : UnitarySimilitudeGroupType B C, ActsTriviallyOnIgusa ψ E₀ x → ∃ g : UnitarySimilitudeGroupType B C, g⁻¹ * x * g ∈ K
  rig : ∀ δ m n : UnitarySimilitudeGroupType B C, δ ∈ MM (C := C) ψ → Slope ψ δ → ActsTriviallyOnIgusa ψ E₀ m → ActsTriviallyOnIgusa ψ E₀ n → n ∈ MM (C := C) ψ →
    m * δ * n = δ * m → n = 1 ∧ m ∈ MM (C := C) ψ

variable {I : Inf k B N} {T : Tower C I} {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  (M : Model T E₀ K ψ) (v : Over k w)

theorem igusa_refl_left₂ {p q : T.Pt} (h : M.Ig v p q) : M.Ig v p p := M.ig_trans v p q p h (M.ig_symm v p q h)
theorem igusa_refl_right₂ {p q : T.Pt} (h : M.Ig v p q) : M.Ig v q q := M.ig_trans v q p q (M.ig_symm v p q h) h
theorem igusa_act_of_actsTriviallyOnIgusa {p : T.Pt} {n : UnitarySimilitudeGroupType B C} (h : M.Ig v p p) (hn : ActsTriviallyOnIgusa ψ E₀ n) : M.Ig v p (T.act p n) :=
  M.ig_N v p n (M.igusa_standard_line v p p h).1 hn
theorem red_eq_of_igusa_of_level₂ (L : LL C E₀ K ψ) {p q : T.Pt} (h : M.Ig v p q) : M.red v p = M.red v q :=
  (M.ig_red v p q (igusa_refl_left₂ M v h) (igusa_refl_right₂ M v h)).2 ⟨1, K.one_mem, L.inP 1 (Subgroup.one_mem _), by rwa [T.act_one]⟩
theorem red_act (L : LL C E₀ K ψ) {p : T.Pt} {a : UnitarySimilitudeGroupType B C} (h : M.Ig v p p) (ha : a ∈ K) (hm : a ∈ MM (C := C) ψ) :
    M.red v (T.act p a) = M.red v p :=
  ((M.ig_red v p (T.act p a) h (M.ig_act v p p a h (L.inP a hm))).2
    ⟨a, ha, L.inP a hm, M.ig_act v p p a h (L.inP a hm)⟩).symm

theorem stab_one (L : LL C E₀ K ψ) (hs : T.sm K) {P : T.Pt} {x : UnitarySimilitudeGroupType B C} (hx : ActsTriviallyOnIgusa ψ E₀ x)
    (h : T.act P x = P) : x = 1 := by
  obtain ⟨g, hg⟩ := L.stab x hx
  have e : T.act (T.act P g) (g⁻¹ * x * g) = T.act P g := by
    rw [← T.act_mul, show g * (g⁻¹ * x * g) = x * g by group, T.act_mul, h]
  have := T.pt_free K _ _ hs hg e
  calc x = g * (g⁻¹ * x * g) * g⁻¹ := by group
    _ = 1 := by rw [this]; group

theorem uniq (L : LL C E₀ K ψ) (hs : T.sm K) {P1 P2 : T.Pt} {D1 D2 : UnitarySimilitudeGroupType B C} (h1 : M.Ig v P1 P2)
    (hD1 : D1 ∈ MM (C := C) ψ) (hs1 : Slope ψ D1) (hk : D1⁻¹ * D2 ∈ K) (hkM : D1⁻¹ * D2 ∈ MM (C := C) ψ)
    (e1 : T.act P1 D1 = P1) (e2 : T.act P2 D2 = P2) :
    ∃ c, c ∈ K ∧ c ∈ MM (C := C) ψ ∧ P2 = T.act P1 c ∧ D2 = D1 ∧ ∀ m ∈ MM (C := C) ψ, c * m = m * c := by
  set k0 := D1⁻¹ * D2 with hk0
  have hD2 : D2 = D1 * k0 := by rw [hk0]; group
  have a1 : T.act P2 k0⁻¹ = T.act P2 D1 := by
    conv_lhs => rw [← e2, hD2]
    rw [← T.act_mul]; congr 1; group
  have i1 : M.Ig v P1 (T.act P2 k0⁻¹) := by
    rw [a1]; have := M.ig_act v P1 P2 D1 h1 (L.inP _ hD1); rwa [e1] at this
  have i2 : M.Ig v P2 (T.act P2 k0⁻¹) := M.ig_trans v _ _ _ (M.ig_symm v _ _ h1) i1
  have n1 : ActsTriviallyOnIgusa ψ E₀ k0⁻¹ := M.ig_free v P2 _ (K.inv_mem hk) i2
  have n0 : ActsTriviallyOnIgusa ψ E₀ k0 := by simpa using L.inv _ n1
  obtain ⟨m', hm', e3⟩ := M.lift_uniq v P1 P2 D1 1 k0 hs1 h1 L.one n0 (by rwa [mul_one]) (by rwa [← hD2])
  have e4 : T.act P1 (m' * (D1 * k0)) = T.act P1 m' := by rw [T.act_mul, ← e3, ← hD2, e2]
  have ex : T.act P1 (m' * D1 * k0 * m'⁻¹ * D1⁻¹) = P1 := by
    calc T.act P1 (m' * D1 * k0 * m'⁻¹ * D1⁻¹) = T.act (T.act (T.act P1 (m' * (D1 * k0))) m'⁻¹) D1⁻¹ := by
          simp only [← T.act_mul]; congr 1; group
      _ = T.act P1 D1⁻¹ := by rw [e4]; simp only [← T.act_mul]; congr 1; group
      _ = P1 := by
        conv_lhs => rw [← e1]
        rw [← T.act_mul, mul_inv_cancel, T.act_one]
  have nx : ActsTriviallyOnIgusa ψ E₀ (m' * D1 * k0 * m'⁻¹ * D1⁻¹) := by
    have a := L.conj (k0 * m'⁻¹) D1⁻¹ (L.mul _ _ n0 (L.inv _ hm')) (Subgroup.inv_mem _ hD1)
    rw [inv_inv] at a
    have b := L.mul _ _ hm' a
    convert b using 1; group
  have x1 := stab_one L hs nx ex
  have e5 : m' * D1 * k0 = D1 * m' := by
    calc m' * D1 * k0 = (m' * D1 * k0 * m'⁻¹ * D1⁻¹) * (D1 * m') := by group
      _ = D1 * m' := by rw [x1, one_mul]
  obtain ⟨r1, r2⟩ := L.rig D1 m' k0 hD1 hs1 hm' n0 hkM e5
  obtain ⟨c1, c2⟩ := L.cen m' hm' r2
  exact ⟨m', c1, r2, e3, by rw [hD2, r1, mul_one], c2⟩
end
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k}
  {I : Inf k B N} {T : Tower C I} {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  (M : Model T E₀ K ψ) (v : Over k w) (f : MM (C := C) ψ → ℤ)

abbrev LeviLevelSubgroup (K : Subgroup (UnitarySimilitudeGroupType B C)) (ψ : Spl B N w) : Subgroup (MM (C := C) ψ) := K.subgroupOf (MM (C := C) ψ)
def IgusaFixedIndexSet : Set (Pts M.f v.toRes × (MM (C := C) ψ ⧸ LeviLevelSubgroup K ψ)) :=
  {α | ∃ h : (∃ p, M.Ig v p p ∧ M.red v p = α.1), M.red v (T.act h.choose α.2.out.1) = α.1 ∧ f α.2.out ≠ 0}
def RepresentsIgusaIndex₂ (α : Pts M.f v.toRes × (MM (C := C) ψ ⧸ LeviLevelSubgroup K ψ)) (p : T.Pt) (d : MM (C := C) ψ) : Prop :=
  ∃ h : (∃ p, M.Ig v p p ∧ M.red v p = α.1), M.Ig v h.choose p ∧ T.act p d = p ∧ (d : MM (C := C) ψ ⧸ LeviLevelSubgroup K ψ) = α.2

variable {f}
theorem heckeFunction_eq_of_coset_eq (hf : HFn (LeviLevelSubgroup K ψ) f) {d d' : MM (C := C) ψ} (h : (d : MM (C := C) ψ ⧸ LeviLevelSubgroup K ψ) = d') :
    f d = f d' := by
  have e := (hf.1 _ (QuotientGroup.eq.1 h) d).2
  rw [mul_inv_cancel_left] at e
  exact e.symm
theorem leviHeckeFunction_mul (hf : HFn (LeviLevelSubgroup K ψ) f) (d : MM (C := C) ψ) {m : MM (C := C) ψ} (hm : (m : UnitarySimilitudeGroupType B C) ∈ K) :
    f (d * m) = f d := (hf.1 m (Subgroup.mem_subgroupOf.2 hm) d).2
theorem heckeFunction_conj (hf : HFn (LeviLevelSubgroup K ψ) f) (d : MM (C := C) ψ) {m : MM (C := C) ψ} (hm : (m : UnitarySimilitudeGroupType B C) ∈ K) :
    f (m * d * m⁻¹) = f d := by
  rw [(hf.1 m⁻¹ (Subgroup.mem_subgroupOf.2 (by simpa using K.inv_mem hm)) _).2,
    (hf.1 m (Subgroup.mem_subgroupOf.2 hm) d).1]

theorem igusaCount_eq_finsum₂ (hfin : (IgusaFixedIndexSet M v f).Finite) : M.ordinaryFixedPointCount v f = ∑ᶠ α ∈ IgusaFixedIndexSet M v f, f α.2.out := by
  classical
  let g : Pts M.f v.toRes × (MM (C := C) ψ ⧸ LeviLevelSubgroup K ψ) → ℤ := fun α => if α ∈ IgusaFixedIndexSet M v f then f α.2.out else 0
  have hg : Function.HasFiniteSupport g := hfin.subset fun α h => by
    by_contra h'; exact h (by simp [g, h'])
  have e1 : ∑ᶠ α ∈ IgusaFixedIndexSet M v f, f α.2.out = ∑ᶠ α, g α := by
    rw [finsum_mem_def]; congr 1
  rw [e1, finsum_curry g hg]
  unfold Model.ordinaryFixedPointCount
  congr 1; ext z
  split_ifs with h
  · congr 1; ext a
    simp only [g, IgusaFixedIndexSet, Set.mem_ofPred_eq]
    by_cases r : M.red v (T.act h.choose a.out.1) = z
    · by_cases f0 : f a.out = 0
      · simp [r, f0]
      · rw [if_pos r, if_pos ⟨h, r, f0⟩]
    · rw [if_neg r, if_neg]; rintro ⟨h', r', -⟩; exact r r'
  · symm; refine finsum_eq_zero_of_forall_eq_zero fun a => ?_
    simp only [g, IgusaFixedIndexSet, Set.mem_ofPred_eq]
    rw [if_neg]; rintro ⟨h', -⟩; exact h h'

variable (L : LL C E₀ K ψ) (hs : T.sm K) (hf : HFn (LeviLevelSubgroup K ψ) f) (hsl : ∀ m, f m ≠ 0 → Slope ψ m.1)
include L hf hsl

theorem ex1 {α} (hα : α ∈ IgusaFixedIndexSet M v f) : ∃ p d, RepresentsIgusaIndex₂ M v α p d := by
  obtain ⟨hz, hr, hf0⟩ := hα
  set pz := hz.choose with hpzd
  have hpz : M.Ig v pz pz ∧ M.red v pz = α.1 := hz.choose_spec
  set a := α.2.out with had
  have i0 : M.Ig v (T.act pz a) (T.act pz a) := M.ig_act v pz pz a hpz.1 (L.inP _ a.2)
  obtain ⟨b, hbK, hbP, hb⟩ := (M.ig_red v (T.act pz a) pz i0 hpz.1).1 (hr.trans hpz.2.symm)
  obtain ⟨u, hu, huK, hm⟩ := L.dec b hbK hbP
  let m : MM (C := C) ψ := ⟨b * u⁻¹, hm⟩
  have hmK : (m : UnitarySimilitudeGroupType B C) ∈ K := K.mul_mem hbK (K.inv_mem huK)
  let δ : MM (C := C) ψ := a * m
  have iq : M.Ig v (T.act pz δ) (T.act pz δ) := M.ig_act v pz pz δ hpz.1 (L.inP _ δ.2)
  have e0 : T.act (T.act pz a) b = T.act (T.act pz δ) u := by
    simp only [← T.act_mul]; congr 1; simp only [δ, m, Subgroup.coe_mul]; group
  have iq2 : M.Ig v (T.act pz δ) pz := M.ig_trans v _ _ _ (igusa_act_of_actsTriviallyOnIgusa M v iq hu) (e0 ▸ hb)
  have fδ : f δ = f a := leviHeckeFunction_mul hf a hmK
  have sδ : Slope ψ (δ : UnitarySimilitudeGroupType B C) := hsl δ (by rw [fδ]; exact hf0)
  obtain ⟨p', n, h1, hn, h2⟩ := M.lift v pz δ sδ (M.ig_symm v _ _ iq2)
  obtain ⟨u', n0, hu', hn0, hn0M, e⟩ := L.existsMove δ n δ.2 sδ hn
  let d : MM (C := C) ψ := δ * ⟨n0, hn0M⟩
  refine ⟨T.act p' u', d, hz, M.ig_trans v _ _ _ h1 (igusa_act_of_actsTriviallyOnIgusa M v (igusa_refl_right₂ M v h1) hu'), ?_, ?_⟩
  · show T.act (T.act p' u') ((δ : UnitarySimilitudeGroupType B C) * n0) = T.act p' u'
    have : u' * ((δ : UnitarySimilitudeGroupType B C) * n0) = (δ : UnitarySimilitudeGroupType B C) * n * u' := by rw [e]; group
    rw [← T.act_mul, this, T.act_mul, h2]
  · rw [← QuotientGroup.out_eq' α.2, ← had, eq_comm, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have : ((a⁻¹ * d : MM (C := C) ψ) : UnitarySimilitudeGroupType B C) = (m : UnitarySimilitudeGroupType B C) * n0 := by simp only [d, δ, Subgroup.coe_mul, Subgroup.coe_inv]; group
    rw [this]; exact K.mul_mem hmK (L.cen n0 hn0 hn0M).1

theorem rep_f {α p d} (h : RepresentsIgusaIndex₂ M v α p d) : f d = f α.2.out := by
  obtain ⟨-, -, -, e⟩ := h
  exact heckeFunction_eq_of_coset_eq hf (e.trans (QuotientGroup.out_eq' α.2).symm)
end
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k}
  {I : Inf k B N} {T : Tower C I} {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  (M : Model T E₀ K ψ) (v : Over k w) {f : MM (C := C) ψ → ℤ}
  (L : LL C E₀ K ψ) (hs : T.sm K) (hf : HFn (LeviLevelSubgroup K ψ) f) (hsl : ∀ m, f m ≠ 0 → Slope ψ m.1)
include L hs hf hsl

theorem surj1 {p : T.Pt} {d : MM (C := C) ψ} (hp : M.Ig v p p) (hd : T.act p d = p) (h0 : f d ≠ 0) :
    ∃ α ∈ IgusaFixedIndexSet M v f, ∀ P D, RepresentsIgusaIndex₂ M v α P D → ∃ b : UnitarySimilitudeGroupType B C, b ∈ K ∧ b ∈ MM (C := C) ψ ∧ p = T.act P b ∧
      (d : UnitarySimilitudeGroupType B C) = b⁻¹ * D * b := by
  have hz : ∃ q, M.Ig v q q ∧ M.red v q = M.red v p := ⟨p, hp, rfl⟩
  set pz := hz.choose with hpzd
  have hpz : M.Ig v pz pz ∧ M.red v pz = M.red v p := hz.choose_spec
  obtain ⟨b, hbK, hbP, hb⟩ := (M.ig_red v pz p hpz.1 hp).1 hpz.2
  obtain ⟨u, hu, huK, hm⟩ := L.dec b hbK hbP
  set m : UnitarySimilitudeGroupType B C := b * u⁻¹ with hmd
  have hmK : m ∈ K := K.mul_mem hbK (K.inv_mem huK)
  have i1 : M.Ig v (T.act pz m) (T.act pz m) := M.ig_act v pz pz m hpz.1 (L.inP m hm)
  have e0 : T.act pz b = T.act (T.act pz m) u := by rw [← T.act_mul]; congr 1; rw [hmd]; group
  have i2 : M.Ig v (T.act pz m) p := M.ig_trans v _ _ _ (igusa_act_of_actsTriviallyOnIgusa M v i1 hu) (e0 ▸ hb)
  have i3 : M.Ig v pz (T.act p m⁻¹) := by
    have := M.ig_act v _ _ m⁻¹ i2 (L.inP _ (Subgroup.inv_mem _ hm))
    rwa [← T.act_mul, mul_inv_cancel, T.act_one] at this
  set q := T.act p m⁻¹ with hqd
  have hq : M.Ig v q q := igusa_refl_right₂ M v i3
  let mm : MM (C := C) ψ := ⟨m, hm⟩
  let d' : MM (C := C) ψ := mm * d * mm⁻¹
  have eq : T.act q d' = q := by
    calc T.act q d' = T.act (T.act p d) m⁻¹ := by
          simp only [hqd, ← T.act_mul]; congr 1; simp only [d', mm, Subgroup.coe_mul, Subgroup.coe_inv]; group
      _ = q := by rw [hd]
  have fd' : f d' = f d := heckeFunction_conj hf d hmK
  have rq : M.red v q = M.red v p := red_act M v L hp (K.inv_mem hmK) (Subgroup.inv_mem _ hm)
  refine ⟨(M.red v p, (d' : MM (C := C) ψ ⧸ LeviLevelSubgroup K ψ)), ⟨hz, ?_, ?_⟩, ?_⟩
  · set o := (d' : MM (C := C) ψ ⧸ LeviLevelSubgroup K ψ).out with hod
    have ho : (o : MM (C := C) ψ ⧸ LeviLevelSubgroup K ψ) = d' := QuotientGroup.out_eq' _
    have hk : ((d'⁻¹ * o : MM (C := C) ψ) : UnitarySimilitudeGroupType B C) ∈ K := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 ho.symm)
    let κ : UnitarySimilitudeGroupType B C := ((d'⁻¹ * o : MM (C := C) ψ) : UnitarySimilitudeGroupType B C)
    have hκM : κ ∈ MM (C := C) ψ := (d'⁻¹ * o).2
    have a1 : M.Ig v (T.act pz o) (T.act q o) := M.ig_act v _ _ o i3 (L.inP _ o.2)
    have a2 : T.act q o = T.act q κ := by
      have e6 : (o : UnitarySimilitudeGroupType B C) = (d' : UnitarySimilitudeGroupType B C) * κ := by
        show _ = (d' : UnitarySimilitudeGroupType B C) * ((d'⁻¹ * o : MM (C := C) ψ) : UnitarySimilitudeGroupType B C)
        rw [← Subgroup.coe_mul, mul_inv_cancel_left]
      rw [e6, T.act_mul, eq]
    show M.red v (T.act pz o.1) = M.red v p
    rw [red_eq_of_igusa_of_level₂ M v L a1, a2, red_act M v L hq hk hκM, rq]
  · rw [← heckeFunction_eq_of_coset_eq hf (QuotientGroup.out_eq' _).symm, fd']; exact h0
  · rintro P D ⟨hz', h1, h2, h3⟩
    have h1' : M.Ig v pz P := h1
    have iPq : M.Ig v P q := M.ig_trans v _ _ _ (M.ig_symm v _ _ h1') i3
    have fD : f D = f d' := heckeFunction_eq_of_coset_eq hf h3
    have hk : (D : UnitarySimilitudeGroupType B C)⁻¹ * (d' : UnitarySimilitudeGroupType B C) ∈ K := by
      have := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 h3)
      simpa using this
    obtain ⟨c, cK, cM, e1, e2, e3⟩ := uniq M v L hs iPq D.2 (hsl D (by rw [fD, fd']; exact h0)) hk
      (Subgroup.mul_mem _ (Subgroup.inv_mem _ D.2) d'.2) h2 eq
    refine ⟨c * m, K.mul_mem cK hmK, Subgroup.mul_mem _ cM hm, ?_, ?_⟩
    · rw [T.act_mul, ← e1, hqd, ← T.act_mul, inv_mul_cancel, T.act_one]
    · have e4 : (d : UnitarySimilitudeGroupType B C) = m⁻¹ * (d' : UnitarySimilitudeGroupType B C) * m := by
        simp only [d', mm, Subgroup.coe_mul, Subgroup.coe_inv]; group
      have e5 : c⁻¹ * (D : UnitarySimilitudeGroupType B C) * c = D := by rw [mul_assoc, ← e3 _ D.2]; group
      rw [e4, e2]
      calc m⁻¹ * (D : UnitarySimilitudeGroupType B C) * m = m⁻¹ * (c⁻¹ * D * c) * m := by rw [e5]
        _ = (c * m)⁻¹ * D * (c * m) := by group

omit hs hf hsl in
theorem eq_of_representsIgusaIndex {α α' : Pts M.f v.toRes × (MM (C := C) ψ ⧸ LeviLevelSubgroup K ψ)} {P P' : T.Pt} {D D' : MM (C := C) ψ}
    {b : UnitarySimilitudeGroupType B C} (hα : RepresentsIgusaIndex₂ M v α P D) (hα' : RepresentsIgusaIndex₂ M v α' P' D') (hbK : b ∈ K) (hbM : b ∈ MM (C := C) ψ)
    (e1 : P' = T.act P b) (e2 : (D' : UnitarySimilitudeGroupType B C) = b⁻¹ * D * b) : α = α' := by
  obtain ⟨z, a⟩ := α
  obtain ⟨z', a'⟩ := α'
  obtain ⟨hz, h1, -, h3⟩ := hα
  obtain ⟨hz', h1', -, h3'⟩ := hα'
  have r1 : z = M.red v P := hz.choose_spec.2.symm.trans (red_eq_of_igusa_of_level₂ M v L h1)
  have r2 : z' = M.red v P' := hz'.choose_spec.2.symm.trans (red_eq_of_igusa_of_level₂ M v L h1')
  have iP : M.Ig v P P := igusa_refl_right₂ M v h1
  have r3 : M.red v P' = M.red v P := e1 ▸ red_act M v L iP hbK hbM
  obtain rfl : z' = z := by rw [r1, r2, r3]
  have iPP : M.Ig v P P' := M.ig_trans v _ _ _ (M.ig_symm v _ _ h1) h1'
  have hbN : ActsTriviallyOnIgusa ψ E₀ b := M.ig_free v P b hbK (e1 ▸ iPP)
  have cb := (L.cen b hbN hbM).2 D D.2
  have eD : D' = D := Subtype.ext (by rw [e2, mul_assoc, ← cb]; group)
  simp only at h3 h3'
  rw [← h3, ← h3', eD]
end
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
end
end
section
open scoped Matrix
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.Tc
variable {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} {Z : Finset ℂ}

theorem aeval_vec {v : Fin N → ℂ} {z : ℂ} (h : M *ᵥ v = z • v) (P : ℂ[X]) :
    aeval M P *ᵥ v = P.eval z • v := by
  have hp : ∀ n : ℕ, (M ^ n) *ᵥ v = z ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  induction P using Polynomial.induction_on' with
  | add p q hp' hq' => simp [Matrix.add_mulVec, hp', hq', add_smul]
  | monomial n a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec,
      hp, eval_monomial, smul_smul]

theorem lin_a (h0 : aeval M (∏ s ∈ Z, (X - C s)) = 0) {v : Fin N → ℂ} {z : ℂ} (hv : v ≠ 0)
    (hM : M *ᵥ v = z • v) : z ∈ Z := by
  have h := aeval_vec hM (∏ s ∈ Z, (X - C s))
  rw [h0, Matrix.zero_mulVec, eval_prod] at h
  have h1 : ∏ s ∈ Z, eval z (X - C s) = 0 := by
    by_contra hne
    exact hv ((smul_eq_zero.1 h.symm).resolve_left hne)
  obtain ⟨s, hs, e⟩ := Finset.prod_eq_zero_iff.1 h1
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at e
  rw [e]; exact hs

theorem lin_b (hc : Z.card = N) (h0 : aeval M (∏ s ∈ Z, (X - C s)) = 0)
    (hi : ∀ q : ℂ[X], q.natDegree < N → aeval M q = 0 → q = 0) {z : ℂ} (hz : z ∈ Z) :
    ∃ v : Fin N → ℂ, v ≠ 0 ∧ M *ᵥ v = z • v := by
  set q := ∏ s ∈ Z.erase z, (X - C s) with hqd
  have hq : q.Monic := monic_prod_of_monic _ _ fun s _ => monic_X_sub_C s
  have hd : q.natDegree = N - 1 := by
    rw [hqd, natDegree_prod_of_monic _ _ fun s _ => monic_X_sub_C s]
    simp [Finset.card_erase_of_mem hz, hc]
  have hN : 0 < N := hc ▸ Finset.card_pos.2 ⟨z, hz⟩
  have hA : aeval M q ≠ 0 := fun h => hq.ne_zero (hi q (by omega) h)
  obtain ⟨e, he⟩ : ∃ e, aeval M q *ᵥ e ≠ 0 := by
    by_contra hc'
    push Not at hc'
    apply hA
    ext i j
    simpa using congrFun (hc' (Pi.single j 1)) i
  refine ⟨_, he, ?_⟩
  have h1 : (X - C z) * q = ∏ s ∈ Z, (X - C s) := Finset.mul_prod_erase Z _ hz
  have h2 := congrArg (aeval M) h1
  rw [h0, map_mul, map_sub, aeval_X, aeval_C] at h2
  have h3 : (M - algebraMap ℂ _ z) *ᵥ (aeval M q *ᵥ e) = 0 := by
    rw [Matrix.mulVec_mulVec, h2, Matrix.zero_mulVec]
  rw [Matrix.sub_mulVec, sub_eq_zero, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec] at h3
  exact h3

theorem lin_c (hc : Z.card = N) (h0 : aeval M (∏ s ∈ Z, (X - C s)) = 0)
    (hi : ∀ q : ℂ[X], q.natDegree < N → aeval M q = 0 → q = 0) {z : ℂ} {v v' : Fin N → ℂ}
    (hv : v ≠ 0) (h1 : M *ᵥ v = z • v) (h2 : M *ᵥ v' = z • v') : ∃ a : ℂ, v' = a • v := by
  classical
  have hz := lin_a h0 hv h1
  have : Nonempty Z := ⟨⟨z, hz⟩⟩
  have hb := fun s : Z => lin_b hc h0 hi s.2
  choose u hu0 hu using hb
  let f : Module.End ℂ (Fin N → ℂ) := Matrix.toLin' M
  have hf : ∀ w, f w = M *ᵥ w := fun w => rfl
  have hli : LinearIndependent ℂ u := Module.End.eigenvectors_linearIndependent' f
    (fun s : Z => (s : ℂ)) Subtype.val_injective u (fun s => Module.End.hasEigenvector_iff.2
      ⟨Module.End.mem_eigenspace_iff.2 (hu s), hu0 s⟩)
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hc])
  have hbu : ∀ s, b s = u s := fun s => by simp [b]
  have hco : ∀ s : Z, (b.coord s).comp f = (s : ℂ) • b.coord s := fun s => b.ext fun t => by
    have : f (b t) = (t : ℂ) • b t := by rw [hbu, hf, hu]
    by_cases e : s = t
    · subst e
      simp [this]
    · simp [this, Ne.symm e]
  have key : ∀ w, M *ᵥ w = z • w → ∃ c : ℂ, w = c • b ⟨z, hz⟩ := by
    intro w hw
    refine ⟨b.repr w ⟨z, hz⟩, b.ext_elem fun s => ?_⟩
    rw [map_smul, b.repr_self]
    have h3 := LinearMap.congr_fun (hco s) w
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hf, hw, map_smul, Module.Basis.coord_apply,
      smul_eq_mul] at h3
    by_cases e : s = ⟨z, hz⟩
    · subst e; simp
    · have hne : z ≠ (s : ℂ) := fun h => e (Subtype.ext h.symm)
      have h4 : b.repr w s = 0 := by
        have : (z - (s : ℂ)) * b.repr w s = 0 := by rw [sub_mul, h3, sub_self]
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
      simp [h4, Ne.symm e]
  obtain ⟨c, hc1⟩ := key v h1
  obtain ⟨c', hc2⟩ := key v' h2
  have hc0 : c ≠ 0 := fun h => hv (by rw [hc1, h, zero_smul])
  refine ⟨c' / c, ?_⟩
  rw [hc1, hc2, smul_smul, div_mul_cancel₀ _ hc0]
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.Tc
end
end
section
open scoped TensorProduct Matrix
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.Tc
variable {E B : Type} [Field E] [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
  [Algebra.IsCentral E B] {N : ℕ} [NeZero N]

theorem indep (φ : E →+* ℂ) (ψ : B →+* Matrix (Fin N) (Fin N) ℂ)
    (hψ : ∀ a, ψ (algebraMap E B a) = Matrix.scalar _ (φ a)) (γ : B) :
    LinearIndependent ℂ (fun i : Fin (minpoly E γ).natDegree => (ψ γ) ^ (i : ℕ)) := by
  let _ := φ.toAlgebra
  have := DefiniteUnitaryGroup.isSimpleRing_baseChange (E := E) (B := B) ℂ
  have hg : ∀ a, ψ (algebraMap E B a) = algebraMap E (Matrix (Fin N) (Fin N) ℂ) a := fun a => by
    rw [hψ]; rfl
  let g : B →ₐ[E] Matrix (Fin N) (Fin N) ℂ := { ψ with commutes' := hg }
  let T : ℂ ⊗[E] B →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ := Algebra.TensorProduct.lift
    (Algebra.ofId ℂ _) g (fun a b => Algebra.commutes a (g b))
  have hT : Function.Injective T := T.toRingHom.injective
  have h1 := Module.Flat.linearIndependent_one_tmul (S := ℂ) (linearIndependent_pow (K := E) γ)
  have h2 := h1.map' T.toLinearMap (LinearMap.ker_eq_bot.2 hT)
  have e : ∀ b : B, T ((1 : ℂ) ⊗ₜ[E] b) = ψ b := fun b => by
    have h3 := Algebra.TensorProduct.lift_tmul (Algebra.ofId ℂ (Matrix (Fin N) (Fin N) ℂ)) g
      (fun a b => Algebra.commutes a (g b)) (1 : ℂ) b
    rw [map_one, one_mul] at h3
    exact h3
  have e' : (fun i : Fin (minpoly E γ).natDegree => (ψ γ) ^ (i : ℕ)) =
      T.toLinearMap ∘ fun i : Fin (minpoly E γ).natDegree => (1 : ℂ) ⊗ₜ[E] (γ ^ (i : ℕ)) :=
    funext fun i => by
      change _ = T ((1 : ℂ) ⊗ₜ[E] (γ ^ (i : ℕ)))
      rw [e, map_pow]
  rw [e']; exact h2

theorem hind (φ : E →+* ℂ) (ψ : B →+* Matrix (Fin N) (Fin N) ℂ)
    (hψ : ∀ a, ψ (algebraMap E B a) = Matrix.scalar _ (φ a)) (γ : B)
    (hd : (minpoly E γ).natDegree = N) (q : ℂ[X]) (hq : q.natDegree < N)
    (h0 : aeval (ψ γ) q = 0) : q = 0 := by
  have hi := indep φ ψ hψ γ
  rw [hd] at hi
  rw [aeval_eq_sum_range' hq, Finset.sum_range] at h0
  have h1 := Fintype.linearIndependent_iff.1 hi (fun i => q.coeff i) h0
  ext n
  by_cases hn : n < N
  · simpa using h1 ⟨n, hn⟩
  · simpa using coeff_eq_zero_of_natDegree_lt (by omega)
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.Tc
end
end
section
open scoped Matrix
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
namespace Tc
variable {E B Ω : Type} [Field E] [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
  [Algebra.IsCentral E B] {N : ℕ} [NeZero N] [CharZero E] [Field Ω] [IsAlgClosed Ω] [Algebra E Ω]

theorem aeval_map_psi (φ : E →+* ℂ) (ψ : B →+* Matrix (Fin N) (Fin N) ℂ)
    (hψ : ∀ a, ψ (algebraMap E B a) = Matrix.scalar _ (φ a)) (γ : B) (p : E[X]) :
    aeval (ψ γ) (p.map φ) = ψ (aeval γ p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, map_mul, map_pow, hψ]; rfl

theorem eig_gen (φ₀ : Ω →+* ℂ) (ψ : B →+* Matrix (Fin N) (Fin N) ℂ)
    (hψ : ∀ a, ψ (algebraMap E B a) = Matrix.scalar _ (φ₀ (algebraMap E Ω a))) (γ : B)
    (hd : (minpoly E γ).natDegree = N) :
    (∀ (z : ℂ) (v : Fin N → ℂ), v ≠ 0 → ψ γ *ᵥ v = z • v →
      ∃ lam : Ω, aeval lam (minpoly E γ) = 0 ∧ z = φ₀ lam) ∧
    (∀ lam : Ω, aeval lam (minpoly E γ) = 0 → ∃ v : Fin N → ℂ, v ≠ 0 ∧ ψ γ *ᵥ v = φ₀ lam • v) ∧
    ∀ (z : ℂ) (v v' : Fin N → ℂ), v ≠ 0 → ψ γ *ᵥ v = z • v → ψ γ *ᵥ v' = z • v' →
      ∃ a : ℂ, v' = a • v := by
  classical
  have hint : IsIntegral E γ := Algebra.IsIntegral.isIntegral γ
  have hirr := minpoly.irreducible hint
  have hsep : (minpoly E γ).Separable := hirr.separable
  set q := (minpoly E γ).map (algebraMap E Ω) with hqd
  have hqs : q.Splits := IsAlgClosed.splits q
  have hqm : q.Monic := (minpoly.monic hint).map _
  have hnd : q.roots.Nodup := nodup_roots hsep.map
  set R := q.roots.toFinset with hRd
  have hRc : R.card = N := by
    rw [hRd, Multiset.toFinset_card_of_nodup hnd, ← hqs.natDegree_eq_card_roots, hqd, natDegree_map, hd]
  have hq : q = ∏ r ∈ R, (X - C r) := by
    conv_lhs => rw [hqs.eq_prod_roots_of_monic hqm]
    rw [Finset.prod_eq_multiset_prod, hRd, Multiset.toFinset_val, hnd.dedup]
  have hroot : ∀ lam, lam ∈ R ↔ aeval lam (minpoly E γ) = 0 := fun lam => by
    rw [hRd, Multiset.mem_toFinset, mem_roots hqm.ne_zero, IsRoot.def, hqd, eval_map_algebraMap]
  have hinj : Function.Injective φ₀ := φ₀.injective
  set Z := R.image φ₀ with hZd
  have hZc : Z.card = N := by rw [hZd, Finset.card_image_of_injective _ hinj, hRc]
  have hZ : ∏ z ∈ Z, (X - C z) = (minpoly E γ).map (φ₀.comp (algebraMap E Ω)) := by
    rw [← Polynomial.map_map, ← hqd, hq, Polynomial.map_prod, hZd, Finset.prod_image hinj.injOn]
    simp
  have h0 : aeval (ψ γ) (∏ z ∈ Z, (X - C z)) = 0 := by
    rw [hZ, aeval_map_psi _ ψ hψ, minpoly.aeval, map_zero]
  have hi := hind (φ₀.comp (algebraMap E Ω)) ψ hψ γ hd
  refine ⟨fun z v hv hM => ?_, fun lam hl => ?_, fun z v v' hv h1 h2 => lin_c hZc h0 hi hv h1 h2⟩
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 (lin_a h0 hv hM)
    exact ⟨r, (hroot r).1 hr, rfl⟩
  · exact lin_b hZc h0 hi (Finset.mem_image_of_mem _ ((hroot lam).2 hl))
end Tc
theorem eig : Eig := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S hyp I γ hd
  have := hyp.dat.central
  exact Tc.eig_gen I.φ I.ψ I.arch.1 γ hd
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdConj k}

def cj (g : Bˣ) : B ≃ₐ[k] B where
  toFun x := g * x * ↑g⁻¹
  invFun x := ↑g⁻¹ * x * g
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]
  commutes' c := by simp [Algebra.commutes, mul_assoc]
theorem minpoly_conj (g : Bˣ) (x : B) : minpoly k ((g : B) * x * ↑g⁻¹) = minpoly k x :=
  by have := minpoly.algEquiv_eq (cj (k := k) g) x; exact this

theorem form_conj {P Q A : Matrix (Fin N) (Fin N) ℂ} (h : Q * P = 1) (u y : Fin N → ℂ) :
    star (P *ᵥ u) ⬝ᵥ ((Qᴴ * A * Q) *ᵥ (P *ᵥ y)) = star u ⬝ᵥ (A *ᵥ y) := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, h, Matrix.mul_one, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, h,
    Matrix.conjTranspose_one, Matrix.one_mul]

theorem arch_conj {φ : k →+* ℂ} {ψ : B →+* Matrix (Fin N) (Fin N) ℂ} (h : IsArch φ ψ) (g : Bˣ) (X : B) :
    ψ (star (g : B) * X * g) = (ψ g)ᴴ * ψ X * ψ g := by rw [map_mul, map_mul, h.2]

theorem arch_unit {ψ : B →+* Matrix (Fin N) (Fin N) ℂ} (g : Bˣ) : ψ ↑g⁻¹ * ψ g = 1 ∧ ψ g * ψ ↑g⁻¹ = 1 :=
  ⟨by rw [← map_mul, Units.inv_mul, map_one], by rw [← map_mul, Units.mul_inv, map_one]⟩

theorem posDef_conj {φ : k →+* ℂ} {ψ : B →+* Matrix (Fin N) (Fin N) ℂ} (h : IsArch φ ψ) (g : Bˣ) (X : B) :
    (ψ (star (g : B) * X * g)).PosDef ↔ (ψ X).PosDef := by
  rw [arch_conj h]
  exact Matrix.IsUnit.posDef_star_left_conjugate_iff ⟨Units.map ψ.toMonoidHom g, rfl⟩

theorem TPos_star_mul_mul_iff (g : Bˣ) (X : B) : IsTotallyPosDef k N (star (g : B) * X * g) ↔ IsTotallyPosDef k N X :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h => posDef_conj h g X

theorem isPositiveVectorSignature_conj_iff (I : Inf k B N) (g : Bˣ) (β : B) (v : Fin N → ℂ) :
    IsPositiveVectorSignature I (star (g : B) * β * g) (I.ψ ↑g⁻¹ *ᵥ v) ↔ IsPositiveVectorSignature I β v := by
  have hQP := (arch_unit (ψ := I.ψ) g).2
  have hPQ := (arch_unit (ψ := I.ψ) g).1
  have key := fun u y => form_conj (A := I.ψ β) hQP u y
  unfold IsPositiveVectorSignature
  rw [arch_conj I.arch, key]
  refine and_congr Iff.rfl (and_congr ⟨fun h y hy e => ?_, fun h y hy e => ?_⟩
    (forall_congr' fun φ => forall_congr' fun ψ => forall_congr' fun ha => imp_congr_right fun _ =>
      posDef_conj ha g β))
  · have hy' : I.ψ ↑g⁻¹ *ᵥ y ≠ 0 := fun e' => hy (by
      rw [← Matrix.one_mulVec y, ← hQP, ← Matrix.mulVec_mulVec, e', Matrix.mulVec_zero])
    have := h _ hy' (by rw [key]; exact e)
    rwa [key] at this
  · have ey : y = I.ψ ↑g⁻¹ *ᵥ (I.ψ g *ᵥ y) := by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
    have hy' : I.ψ g *ᵥ y ≠ 0 := fun e' => hy (by rw [ey, e', Matrix.mulVec_zero])
    rw [ey, key] at e ⊢
    exact h _ hy' e
end
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdConj k}

theorem adelicDagger_mul (x y : UnitaryTraceComparison.FiniteAdelicUnits k B) : UnitaryTraceComparison.dgF C (x * y) = UnitaryTraceComparison.dgF C y * UnitaryTraceComparison.dgF C x := Units.ext (adjointInvolution_mul _ _ _ _)
theorem adelicDagger_rational (b : Bˣ) : UnitaryTraceComparison.dgF C (UnitaryTraceComparison.rationalToFiniteAdelicUnits b : UnitaryTraceComparison.FiniteAdelicUnits k B) = UnitaryTraceComparison.rationalToFiniteAdelicUnits (star b) := Units.ext (by
  show dag B (adc C) (1 ⊗ₜ b.val) = 1 ⊗ₜ star b.val
  rw [dagger_tmul₂, map_one])
theorem adelicDagger_inv (x : UnitaryTraceComparison.FiniteAdelicUnits k B) : UnitaryTraceComparison.dgF C x⁻¹ = (UnitaryTraceComparison.dgF C x)⁻¹ := rfl

theorem herm_conj (g β : Bˣ) (h : star (β : B) = β) : star ((star g * β * g : Bˣ) : B) = (star g * β * g : Bˣ) := by
  simp [Units.coe_star, star_mul, h, mul_assoc]

theorem star_mul_mul_eq_similitude_conj {g γ β : Bˣ} {c : ℚ} (hβ : (β : B) = algebraMap k B c * (star ((g * γ * g⁻¹ : Bˣ) : B) * β * (g * γ * g⁻¹ : Bˣ))) :
    ((star g * β * g : Bˣ) : B) = algebraMap k B c * (star (γ : B) * (star g * β * g : Bˣ) * γ) := by
  have h2 : (↑g⁻¹ : B) * g = 1 := Units.inv_mul g
  have h3 : star (g : B) * star (↑g⁻¹ : B) = 1 := by rw [← star_mul, Units.inv_mul, star_one]
  simp only [Units.val_mul, Units.coe_star, star_mul] at hβ ⊢
  conv_lhs => rw [hβ]
  simp only [mul_assoc]
  rw [← mul_assoc (star (g : B)) (algebraMap k B c), ← Algebra.commutes, mul_assoc, ← mul_assoc (star (g : B)) (star (↑g⁻¹ : B)), h3, one_mul]
  simp only [← mul_assoc (↑g⁻¹ : B) (g : B), h2, one_mul, mul_one]

theorem isPositiveTwist_conj {I : Inf k B N} {γ : Bˣ} {lam : Qb} {t : Bˣ} {κ : UnitaryTraceComparison.FiniteAdelicUnits k B} (h : IsPositiveTwist I C γ lam t κ) (g : Bˣ) :
    IsPositiveTwist I C (g * γ * g⁻¹) lam (g * t * g⁻¹) (UnitaryTraceComparison.rationalToFiniteAdelicUnits g * κ * UnitaryTraceComparison.rationalToFiniteAdelicUnits g⁻¹) := by
  refine ⟨fun c hc => ?_, fun β c hc herm hβ => ?_⟩
  · have hc' : (g⁻¹ * c * g) * γ = γ * (g⁻¹ * c * g) := by
      calc (g⁻¹ * c * g) * γ = g⁻¹ * (c * (g * γ * g⁻¹)) * g := by group
        _ = g⁻¹ * ((g * γ * g⁻¹) * c) * g := by rw [hc]
        _ = γ * (g⁻¹ * c * g) := by group
    obtain ⟨h1, h2⟩ := h.comm _ hc'
    refine ⟨?_, ?_⟩
    · calc c * (g * t * g⁻¹) = g * ((g⁻¹ * c * g) * t) * g⁻¹ := by group
        _ = g * (t * (g⁻¹ * c * g)) * g⁻¹ := by rw [h1]
        _ = (g * t * g⁻¹) * c := by group
    · simp only [map_mul, map_inv] at h2 ⊢
      calc UnitaryTraceComparison.rationalToFiniteAdelicUnits c * (UnitaryTraceComparison.rationalToFiniteAdelicUnits g * κ * (UnitaryTraceComparison.rationalToFiniteAdelicUnits g)⁻¹)
          = UnitaryTraceComparison.rationalToFiniteAdelicUnits g * (((UnitaryTraceComparison.rationalToFiniteAdelicUnits g)⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits c * UnitaryTraceComparison.rationalToFiniteAdelicUnits g) * κ) * (UnitaryTraceComparison.rationalToFiniteAdelicUnits g)⁻¹ := by group
        _ = UnitaryTraceComparison.rationalToFiniteAdelicUnits g * (κ * ((UnitaryTraceComparison.rationalToFiniteAdelicUnits g)⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits c * UnitaryTraceComparison.rationalToFiniteAdelicUnits g)) * (UnitaryTraceComparison.rationalToFiniteAdelicUnits g)⁻¹ := by rw [h2]
        _ = _ := by group
  · obtain ⟨e1, e2, e3⟩ := h.tw (star g * β * g) c hc (herm_conj g β herm) (star_mul_mul_eq_similitude_conj hβ)
    have U : β * (g * t * g⁻¹) = star g⁻¹ * (star g * β * g * t) * g⁻¹ := by
      rw [star_inv]; group
    refine ⟨?_, ?_, fun v hv ev => ?_⟩
    · have E : UnitaryTraceComparison.dgF C (UnitaryTraceComparison.rationalToFiniteAdelicUnits g * κ * UnitaryTraceComparison.rationalToFiniteAdelicUnits g⁻¹) * UnitaryTraceComparison.rationalToFiniteAdelicUnits β * (UnitaryTraceComparison.rationalToFiniteAdelicUnits g * κ * UnitaryTraceComparison.rationalToFiniteAdelicUnits g⁻¹) =
          UnitaryTraceComparison.rationalToFiniteAdelicUnits (star g⁻¹) * (UnitaryTraceComparison.dgF C κ * UnitaryTraceComparison.rationalToFiniteAdelicUnits (star g * β * g) * κ) * UnitaryTraceComparison.rationalToFiniteAdelicUnits g⁻¹ := by
        simp only [adelicDagger_mul, adelicDagger_rational, map_mul]; group
      rw [E, e1, ← map_mul, ← map_mul, U]
    · have : ((star g⁻¹ * (star g * β * g * t) * g⁻¹ : Bˣ) : B) =
          star (↑g⁻¹ : B) * ((star g * β * g * t : Bˣ) : B) * ↑g⁻¹ := by simp [Units.coe_star]
      rw [U, this, star_mul, star_mul, star_star, e2, mul_assoc]
      have hU := congrArg Units.val U
      simp only [Units.val_mul, Units.coe_star, mul_assoc] at hU ⊢
      exact hU.symm
    · have hQP := (arch_unit (ψ := I.ψ) g).1
      have hv' : I.ψ ↑g⁻¹ *ᵥ v ≠ 0 := fun e' => hv (by
        rw [← Matrix.one_mulVec v, ← (arch_unit (ψ := I.ψ) g).2, ← Matrix.mulVec_mulVec, e', Matrix.mulVec_zero])
      have ev' : I.ψ γ *ᵥ (I.ψ ↑g⁻¹ *ᵥ v) = I.φ lam • (I.ψ ↑g⁻¹ *ᵥ v) := by
        have : (γ : B) = ↑g⁻¹ * ((g * γ * g⁻¹ : Bˣ) : B) * g := by simp [mul_assoc]
        rw [Matrix.mulVec_mulVec, this, map_mul, map_mul, Matrix.mul_assoc, (arch_unit (ψ := I.ψ) g).2, Matrix.mul_one,
          ← Matrix.mulVec_mulVec, ev, Matrix.mulVec_smul]
      have := e3 _ hv' ev'
      rw [show ((star g * β * g : Bˣ) : B) = star (g : B) * β * g by simp [Units.coe_star], isPositiveVectorSignature_conj_iff] at this
      rw [this, show ((star g * β * g * t : Bˣ) : B) = star (g : B) * ((β * (g * t * g⁻¹) : Bˣ) : B) * g by
        simp [Units.coe_star, mul_assoc], TPos_star_mul_mul_iff]

theorem exists_equivariant_twist_choice (I : Inf k B N) (C : AdConj k) : ∃ ch : Bˣ → Qb → Bˣ × UnitaryTraceComparison.FiniteAdelicUnits k B,
    (∀ γ lam, (∃ t κ, IsPositiveTwist I C γ lam t κ) → IsPositiveTwist I C γ lam (ch γ lam).1 (ch γ lam).2) ∧
    ∀ g γ lam, (∃ t κ, IsPositiveTwist I C γ lam t κ) →
      ch (g * γ * g⁻¹) lam = (g * (ch γ lam).1 * g⁻¹, UnitaryTraceComparison.rationalToFiniteAdelicUnits g * (ch γ lam).2 * UnitaryTraceComparison.rationalToFiniteAdelicUnits g⁻¹) := by
  let Y := {y : Bˣ × Qb // ∃ t κ, IsPositiveTwist I C y.1 y.2 t κ}
  letI iY : MulAction Bˣ Y :=
    { smul := fun g y => ⟨(g * y.1.1 * g⁻¹, y.1.2), by
        obtain ⟨t, κ, h⟩ := y.2; exact ⟨_, _, isPositiveTwist_conj h g⟩⟩
      one_smul := fun y => Subtype.ext (Prod.ext (by show (1 : Bˣ) * y.1.1 * 1⁻¹ = y.1.1; group) rfl)
      mul_smul := fun g h y => Subtype.ext (Prod.ext (by
        show (g * h) * y.1.1 * (g * h)⁻¹ = g * (h * y.1.1 * h⁻¹) * g⁻¹; group) rfl) }
  letI iZ : MulAction Bˣ (Bˣ × UnitaryTraceComparison.FiniteAdelicUnits k B) :=
    { smul := fun g z => (g * z.1 * g⁻¹, UnitaryTraceComparison.rationalToFiniteAdelicUnits g * z.2 * UnitaryTraceComparison.rationalToFiniteAdelicUnits g⁻¹)
      one_smul := fun z => Prod.ext (by show (1 : Bˣ) * z.1 * 1⁻¹ = z.1; group)
        (by show UnitaryTraceComparison.rationalToFiniteAdelicUnits 1 * z.2 * UnitaryTraceComparison.rationalToFiniteAdelicUnits 1⁻¹ = z.2; simp)
      mul_smul := fun g h z => Prod.ext (by show (g * h) * z.1 * (g * h)⁻¹ = g * (h * z.1 * h⁻¹) * g⁻¹; group)
        (by show UnitaryTraceComparison.rationalToFiniteAdelicUnits (g * h) * z.2 * UnitaryTraceComparison.rationalToFiniteAdelicUnits (g * h)⁻¹ = UnitaryTraceComparison.rationalToFiniteAdelicUnits g * (UnitaryTraceComparison.rationalToFiniteAdelicUnits h * z.2 * UnitaryTraceComparison.rationalToFiniteAdelicUnits h⁻¹) * UnitaryTraceComparison.rationalToFiniteAdelicUnits g⁻¹
            simp only [map_mul, map_inv]; group) }
  obtain ⟨c, hc1, hc2⟩ := UnitaryTraceComparison.G1.equivChoice (Γ := Bˣ) (Y := Y) (Z := Bˣ × UnitaryTraceComparison.FiniteAdelicUnits k B)
    (fun y z => IsPositiveTwist I C y.1.1 y.1.2 z.1 z.2) (fun y => by obtain ⟨t, κ, h⟩ := y.2; exact ⟨(t, κ), h⟩)
    (fun g y z h => isPositiveTwist_conj h g) (fun g y z h e => by
      have e' : g * y.1.1 * g⁻¹ = y.1.1 := congrArg (fun y : Y => y.1.1) e
      have hg : g * y.1.1 = y.1.1 * g := by
        calc g * y.1.1 = (g * y.1.1 * g⁻¹) * g := by group
          _ = y.1.1 * g := by rw [e']
      obtain ⟨h1, h2⟩ := h.comm g hg
      refine Prod.ext ?_ ?_
      · show g * z.1 * g⁻¹ = z.1
        rw [h1]; group
      · show UnitaryTraceComparison.rationalToFiniteAdelicUnits g * z.2 * UnitaryTraceComparison.rationalToFiniteAdelicUnits g⁻¹ = z.2
        rw [h2, map_inv]; group)
  refine ⟨fun γ lam => if h : ∃ t κ, IsPositiveTwist I C γ lam t κ then c ⟨(γ, lam), h⟩ else (1, 1),
    fun γ lam h => by simp only [dif_pos h]; exact hc1 ⟨(γ, lam), h⟩, fun g γ lam h => ?_⟩
  have h' : ∃ t κ, IsPositiveTwist I C (g * γ * g⁻¹) lam t κ := by obtain ⟨t, κ, e⟩ := h; exact ⟨_, _, isPositiveTwist_conj e g⟩
  simp only [dif_pos h, dif_pos h']
  exact hc2 g ⟨(γ, lam), h⟩
end
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdConj k}

theorem sim_u (β : Bˣ) (x : UnitaryTraceComparison.FiniteAdelicUnits k B) (ν : (RationalFiniteAdeles k)ˣ) :
    Sim C (β : B) x ν ↔ (UnitaryTraceComparison.dgF C x * UnitaryTraceComparison.rationalToFiniteAdelicUnits β * x).val = ((ν : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B) := Iff.rfl

theorem sim_tw {β β' : Bˣ} {x κ : UnitaryTraceComparison.FiniteAdelicUnits k B} {ν} (hs : Sim C (β : B) x ν)
    (h : UnitaryTraceComparison.dgF C κ * UnitaryTraceComparison.rationalToFiniteAdelicUnits β * κ = UnitaryTraceComparison.rationalToFiniteAdelicUnits β') : Sim C (β' : B) (κ⁻¹ * x) ν := by
  have : UnitaryTraceComparison.dgF C (κ⁻¹ * x) * UnitaryTraceComparison.rationalToFiniteAdelicUnits β' * (κ⁻¹ * x) = UnitaryTraceComparison.dgF C x * UnitaryTraceComparison.rationalToFiniteAdelicUnits β * x := by
    rw [adelicDagger_mul, adelicDagger_inv, ← h]; group
  rw [sim_u, this]; exact hs

theorem sim_right {β : B} {x a : UnitaryTraceComparison.FiniteAdelicUnits k B} {ν ν'} (h : Sim C β x ν) (h' : Sim C (1 : B) a ν') :
    Sim C β (x * a) (ν * ν') := by
  unfold Sim at *
  rw [← Algebra.TensorProduct.one_def, mul_one] at h'
  rw [Units.val_mul, adjointInvolution_mul]
  calc dag B (adc C) a.val * dag B (adc C) x.val * ((1 : Ad k) ⊗ₜ[k] β) * (x.val * a.val)
      = dag B (adc C) a.val * (dag B (adc C) x.val * ((1 : Ad k) ⊗ₜ[k] β) * x.val) * a.val := by
        simp only [mul_assoc]
    _ = ((((ν : RationalFiniteAdeles k) : Ad k)) ⊗ₜ[k] (1 : B)) * (dag B (adc C) a.val * a.val) := by
        rw [h, ← cen, mul_assoc]
    _ = _ := by rw [h', Algebra.TensorProduct.tmul_mul_tmul, mul_one]; rfl

def qU (c : ℚ) (hc : c ≠ 0) : (RationalFiniteAdeles k)ˣ where
  val := ⟨algebraMap k (Ad k) (c : k), Subring.le_topologicalClosure _ ⟨c, rfl⟩⟩
  inv := ⟨algebraMap k (Ad k) ((c⁻¹ : ℚ) : k), Subring.le_topologicalClosure _ ⟨c⁻¹, rfl⟩⟩
  val_inv := Subtype.ext (by simp [← map_mul, hc])
  inv_val := Subtype.ext (by simp [← map_mul, hc])

theorem sim_rat {β : Bˣ} {x : UnitaryTraceComparison.FiniteAdelicUnits k B} {ν} (hs : Sim C (β : B) x ν) {b : Bˣ} {c : ℚ} (hc : 0 < c)
    (hb : (β : B) = algebraMap k B c * (star (b : B) * b)) :
    Sim C (1 : B) (UnitaryTraceComparison.rationalToFiniteAdelicUnits b * x) (qU c⁻¹ (inv_ne_zero hc.ne') * ν) := by
  have hb' : star (b : B) * b = algebraMap k B ((c⁻¹ : ℚ) : k) * β := by
    rw [hb, ← mul_assoc, ← map_mul]; simp [hc.ne']
  unfold Sim at *
  rw [Units.val_mul, adjointInvolution_mul]
  have e1 : dag B (adc C) (UnitaryTraceComparison.rationalToFiniteAdelicUnits b : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 ⊗ₜ[k] star (b : B) := by
    show dag B (adc C) (1 ⊗ₜ (b : B)) = _; rw [dagger_tmul₂, map_one]
  have e2 : (1 : Ad k) ⊗ₜ[k] (algebraMap k B ((c⁻¹ : ℚ) : k) * β) =
      (algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) ⊗ₜ[k] (1 : B)) * ((1 : Ad k) ⊗ₜ[k] (β : B)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  calc dag B (adc C) x.val * dag B (adc C) (UnitaryTraceComparison.rationalToFiniteAdelicUnits b : UnitaryTraceComparison.FiniteAdelicUnits k B).val * ((1 : Ad k) ⊗ₜ[k] (1 : B)) *
        ((UnitaryTraceComparison.rationalToFiniteAdelicUnits b : UnitaryTraceComparison.FiniteAdelicUnits k B).val * x.val)
      = dag B (adc C) x.val * ((1 : Ad k) ⊗ₜ[k] (star (b : B) * b)) * x.val := by
        rw [e1, ← Algebra.TensorProduct.one_def, mul_one]
        show _ * _ * (((1 : Ad k) ⊗ₜ[k] (b : B)) * x.val) = _
        rw [← mul_assoc, mul_assoc (dag B (adc C) x.val), Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    _ = (algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) ⊗ₜ[k] (1 : B)) *
          (dag B (adc C) x.val * ((1 : Ad k) ⊗ₜ[k] (β : B)) * x.val) := by
        rw [hb', e2, ← mul_assoc, ← cen, mul_assoc, mul_assoc, mul_assoc]
    _ = _ := by rw [hs, Algebra.TensorProduct.tmul_mul_tmul, mul_one]; rfl

theorem TPos_one : IsTotallyPosDef k N (1 : B) := fun _ ψ _ => by rw [map_one]; exact Matrix.PosDef.one
end
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)} {E₀ : Fld}
  {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  (M : Model T E₀ K ψ) (v : Over k w) (ch : Bˣ → Qb → Bˣ × UnitaryTraceComparison.FiniteAdelicUnits k B)

def Rel (δ : UnitarySimilitudeGroupType B C) (p : T.Pt) (x : UnitarySimilitudeGroupType B C) : Prop :=
  M.Ig v p p ∧ ∃ (τ : Tri C I) (γ : Bˣ) (lam : Qb), T.Un p τ ∧ τ.Hom τ γ (I.φ lam) δ.1 ∧
    IsPositiveTwist I C γ lam (ch γ lam).1 (ch γ lam).2 ∧ ∃ (b : Bˣ) (c : ℚ), 0 < c ∧
      ((τ.β * (ch γ lam).1 : Bˣ) : B) = algebraMap k B c * (star (b : B) * b) ∧
      x.1 = UnitaryTraceComparison.rationalToFiniteAdelicUnits b * ((ch γ lam).2)⁻¹ * τ.x

omit [NeZero N] in
theorem localProj_rational_eq_one_tmul (γ : Bˣ) : pr B w ((UnitaryTraceComparison.rationalToFiniteAdelicUnits γ : UnitaryTraceComparison.FiniteAdelicUnits k B).val) = (1 : Ew k w) ⊗ₜ[k] (γ : B) := by
  show pr B w (1 ⊗ₜ (γ : B)) = _
  simp [pr, ev]

theorem root_of (hH : Hyp k E₀ B N C S) (hR : Root) {γ : Bˣ} {X : UnitaryTraceComparison.FiniteAdelicUnits k B} {δ : UnitarySimilitudeGroupType B C}
    (e : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * X = X * δ.1) (hsl : Slope ψ δ) : (minpoly k (γ : B)).natDegree = N ∧
    ∃! lam : Qb, aeval lam (minpoly k (γ : B)) = 0 ∧ ∀ a : k,
      Valued.v (algebraMap k (Ew k w) a) = Valued.v (cw ψ δ 0 0) → ∃ u : (ClosureValuationRing v.P)ˣ, lam = a * ClosureValuationRing.toQ v.P u := by
  have e' := congrArg (fun z : UnitaryTraceComparison.FiniteAdelicUnits k B => ψ (pr B w z.val)) e
  simp only [Units.val_mul, map_mul, localProj_rational_eq_one_tmul] at e'
  refine hR k E₀ B N C S hH w ψ v γ (ψ (pr B w X.val)) (cw ψ δ) ?_ e' hsl.1 hsl.2
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact (Units.map ((ψ : LocalAlgebraAt B w ≃ₐ[Ew k w] _).toRingEquiv.toRingHom.comp (pr B w).toRingHom).toMonoidHom X).isUnit

variable {M v ch}
theorem rel_act (hinP : ∀ m : UnitarySimilitudeGroupType B C, m ∈ MM (C := C) ψ → InP ψ m) {δ : UnitarySimilitudeGroupType B C} {p : T.Pt} {x : UnitarySimilitudeGroupType B C}
    (h : Rel M v ch δ p x) {a : UnitarySimilitudeGroupType B C} (ha : a ∈ MM (C := C) ψ) :
    Rel M v ch (a⁻¹ * δ * a) (T.act p a) (x * a) := by
  obtain ⟨hp, τ, γ, lam, hU, hh, hR, b, c, hc, hb, hx⟩ := h
  have hsa : ∃ ν, Sim C (τ.β : B) (τ.x * a.1) ν := by
    obtain ⟨ν, h1⟩ := τ.sim
    obtain ⟨ν', h2⟩ := a.2
    exact ⟨ν * ν', sim_right h1 h2⟩
  let τa : Tri C I := { τ with x := τ.x * a.1, sim := hsa }
  obtain ⟨τ'', hu⟩ := T.un_ex (T.act p a)
  obtain ⟨g, μ, hg⟩ := (T.un_iff (T.act p a) τ'' p τ a hu hU).1 rfl
  have hUa : T.Un (T.act p a) τa := T.hom_property (T.act p a) τ'' τa g μ hu
    ⟨hg.1, hg.2.1, by rw [hg.2.2]; show τ.x * a.1 = τ.x * a.1 * 1; rw [mul_one]⟩
  refine ⟨M.ig_act v p p a hp (hinP a ha), τa, γ, lam, hUa, ⟨hh.1, hh.2.1, ?_⟩, hR, b, c, hc, hb, ?_⟩
  · show UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * (τ.x * a.1) = τ.x * a.1 * (a⁻¹ * δ * a).1
    rw [← mul_assoc, hh.2.2]; simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
  · show (x * a).1 = UnitaryTraceComparison.rationalToFiniteAdelicUnits b * ((ch γ lam).2)⁻¹ * (τ.x * a.1)
    rw [Subgroup.coe_mul, hx]; group

variable (M v ch)
theorem rel_ex (hH : Hyp k E₀ B N C S) (hTw : Tw) (hEig : Eig) (hRt : Root) (hKer : LandherrTotallyPositiveSimilitude)
    (hch : ∀ γ lam, (∃ t κ, IsPositiveTwist I C γ lam t κ) → IsPositiveTwist I C γ lam (ch γ lam).1 (ch γ lam).2)
    {p : T.Pt} {δ : UnitarySimilitudeGroupType B C} (hp : M.Ig v p p) (hδ : T.act p δ = p) (hsl : Slope ψ δ) :
    ∃ x, Rel M v ch δ p x := by
  obtain ⟨τ, hU⟩ := T.un_ex p
  obtain ⟨γ, lam', hh⟩ := (T.un_iff p τ p τ δ hU hU).1 hδ.symm
  have hv0 : τ.v ≠ 0 := fun e => by have := τ.line; rw [e] at this; simp at this
  obtain ⟨hdeg, -⟩ := root_of v hH hRt hh.2.2 hsl
  obtain ⟨lam, hroot, rfl⟩ := (hEig k E₀ B N C S hH I γ hdeg).1 lam' τ.v hv0 hh.2.1
  obtain ⟨c, hc, hβ⟩ := hh.1
  have hR := hch γ lam (hTw k E₀ B N C S hH I γ lam hdeg hroot
    ⟨τ.β, c, hc, τ.herm, hβ, Or.inr ⟨τ.v, hv0, hh.2.1, τ.line, τ.perp, τ.defn⟩⟩)
  obtain ⟨e1, e2, e3⟩ := hR.tw τ.β c hc τ.herm hβ
  have pos := (e3 τ.v hv0 hh.2.1).1 ⟨τ.line, τ.perp, τ.defn⟩
  obtain ⟨ν, hν⟩ := τ.sim
  have s1 := sim_tw hν e1
  obtain ⟨c', b, hc', hb⟩ := (hKer k E₀ B N C S hH).1 _ _ ν e2 pos s1
  have s2 := sim_rat s1 hc' hb
  exact ⟨⟨_, _, s2⟩, hp, τ, γ, lam, hU, hh, hR, b, c', hc', hb, by simp only [mul_assoc]⟩
end
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)} {E₀ : Fld}
  {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  (M : Model T E₀ K ψ) (v : Over k w) (ch : Bˣ → Qb → Bˣ × UnitaryTraceComparison.FiniteAdelicUnits k B)

theorem rel_back (hH : Hyp k E₀ B N C S) (hTw : Tw) (hEig : Eig) (hRt : Root) (hKer : LandherrTotallyPositiveSimilitude)
    (hch : ∀ γ lam, (∃ t κ, IsPositiveTwist I C γ lam t κ) → IsPositiveTwist I C γ lam (ch γ lam).1 (ch γ lam).2)
    (h1 : ActsTriviallyOnIgusa ψ E₀ (1 : UnitarySimilitudeGroupType B C)) {x δ : UnitarySimilitudeGroupType B C} (hx : x * δ * x⁻¹ ∈ Del B C) (hsl : Slope ψ δ) :
    ∃ p, T.act p δ = p ∧ Rel M v ch δ p x := by
  obtain ⟨γ, hγ⟩ := (Subgroup.mem_subgroupOf.1 hx)
  have e : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x.1 = x.1 * δ.1 := by
    rw [hγ]; simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
  obtain ⟨ν0, hν0⟩ := (x * δ * x⁻¹).2
  rw [← hγ] at hν0
  obtain ⟨c0, hc0, hγγ⟩ := (hKer k E₀ B N C S hH).2 γ ν0 hν0
  obtain ⟨hdeg, lam, ⟨hroot, hok⟩, -⟩ := root_of v hH hRt e hsl
  have c00 : (c0 : k) ≠ 0 := by exact_mod_cast hc0.ne'
  have hb1 : ((1 : Bˣ) : B) = algebraMap k B ((c0⁻¹ : ℚ) : k) * (star (γ : B) * ((1 : Bˣ) : B) * γ) := by
    rw [Units.val_one, mul_one, hγγ, ← map_mul, show ((c0⁻¹ : ℚ) : k) * (c0 : k) = 1 by push_cast; field_simp,
      map_one]
  have hR := hch γ lam (hTw k E₀ B N C S hH I γ lam hdeg hroot
    ⟨1, c0⁻¹, inv_pos.2 hc0, by simp, hb1, Or.inl (by rw [Units.val_one]; exact TPos_one)⟩)
  set t := (ch γ lam).1
  set κ := (ch γ lam).2
  obtain ⟨-, e2, -⟩ := hR.tw 1 c0⁻¹ (inv_pos.2 hc0) (by simp) hb1
  simp only [one_mul, Units.val_one] at e2
  have ht : star t = t := Units.ext (by rw [Units.coe_star]; exact e2)
  have herm : star ((t⁻¹ : Bˣ) : B) = (t⁻¹ : Bˣ) := by rw [← Units.coe_star, star_inv, ht]
  have cγ := (hR.comm γ rfl)
  have hbt : ((t⁻¹ : Bˣ) : B) = algebraMap k B ((c0⁻¹ : ℚ) : k) * (star (γ : B) * (t⁻¹ : Bˣ) * γ) := by
    have : (γ : B) * (t⁻¹ : Bˣ) = (t⁻¹ : Bˣ) * γ := by
      have := congrArg Units.val (show γ * t⁻¹ = t⁻¹ * γ by
        rw [mul_inv_eq_iff_eq_mul, mul_assoc, cγ.1, ← mul_assoc, inv_mul_cancel, one_mul])
      simpa using this
    rw [mul_assoc (star (γ : B)), ← this, ← mul_assoc (star (γ : B)), hγγ, ← mul_assoc, ← map_mul,
      show ((c0⁻¹ : ℚ) : k) * (c0 : k) = 1 by push_cast; field_simp, map_one, one_mul]
  obtain ⟨f1, -, f3⟩ := hR.tw t⁻¹ c0⁻¹ (inv_pos.2 hc0) herm hbt
  obtain ⟨vv, hvv, hev⟩ := (hEig k E₀ B N C S hH I γ hdeg).2.1 lam hroot
  have tri := (f3 vv hvv hev).2 (by rw [inv_mul_cancel, Units.val_one]; exact TPos_one)
  obtain ⟨ν, hν⟩ := x.2
  have sx : Sim C ((t⁻¹ : Bˣ) : B) (κ⁻¹⁻¹ * x.1) ν := by
    refine sim_tw (β := 1) hν ?_
    rw [inv_mul_cancel, map_one] at f1
    rw [map_one, mul_one, adelicDagger_inv, map_inv]
    calc (UnitaryTraceComparison.dgF C κ)⁻¹ * κ⁻¹ = (UnitaryTraceComparison.dgF C κ)⁻¹ * (UnitaryTraceComparison.dgF C κ * UnitaryTraceComparison.rationalToFiniteAdelicUnits t⁻¹ * κ) * κ⁻¹ := by rw [f1]; group
      _ = (UnitaryTraceComparison.rationalToFiniteAdelicUnits t)⁻¹ := by rw [map_inv]; group
  rw [inv_inv] at sx
  let τ : Tri C I := ⟨t⁻¹, vv, κ * x.1, herm, tri.1, tri.2.1, tri.2.2, ⟨ν, sx⟩⟩
  have hom : τ.Hom τ γ (I.φ lam) δ.1 := ⟨⟨c0⁻¹, inv_pos.2 hc0, hbt⟩, hev, by
    show UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * (κ * x.1) = κ * x.1 * δ.1
    rw [← mul_assoc, cγ.2, mul_assoc, e, mul_assoc]⟩
  obtain ⟨p, hUp⟩ := T.cmPoint_algebraic τ γ (I.φ lam) δ.1 hom hdeg
  have hfix : p = T.act p δ := (T.un_iff p τ p τ δ hUp hUp).2 ⟨γ, _, hom⟩
  have hW := (M.lie v p τ γ lam δ hUp hom hsl).2 hok
  have hIg : M.Ig v p p := by have := M.ig_N v p 1 hW h1; rwa [T.act_one] at this
  refine ⟨p, hfix.symm, hIg, τ, γ, lam, hUp, hom, hR, 1, 1, one_pos, ?_, ?_⟩
  · show ((t⁻¹ * t : Bˣ) : B) = _; simp
  · show x.1 = UnitaryTraceComparison.rationalToFiniteAdelicUnits 1 * κ⁻¹ * (κ * x.1); simp

theorem lam_eq (hH : Hyp k E₀ B N C S) (hEig : Eig) (hRt : Root) {δ : UnitarySimilitudeGroupType B C} (hsl : Slope ψ δ)
    {p p' : T.Pt} {τ τ' : Tri C I} {γ γ' : Bˣ} {lam lam' : Qb} (hp : M.Ig v p p) (hp' : M.Ig v p' p')
    (hU : T.Un p τ) (hU' : T.Un p' τ') (hh : τ.Hom τ γ (I.φ lam) δ.1) (hh' : τ'.Hom τ' γ' (I.φ lam') δ.1)
    {g : Bˣ} (hg : γ' = g * γ * g⁻¹) : lam' = lam := by
  obtain ⟨hdeg', hex⟩ := root_of v hH hRt hh'.2.2 hsl
  have ok := (M.lie v p τ γ lam δ hU hh hsl).1 (M.igusa_standard_line v p p hp).1
  have ok' := (M.lie v p' τ' γ' lam' δ hU' hh' hsl).1 (M.igusa_standard_line v p' p' hp').1
  have hm : minpoly k (γ' : B) = minpoly k (γ : B) := by rw [hg]; simpa using minpoly_conj (k := k) g γ
  have hv0 : τ'.v ≠ 0 := fun e => by have := τ'.line; rw [e] at this; simp at this
  have hv1 : τ.v ≠ 0 := fun e => by have := τ.line; rw [e] at this; simp at this
  obtain ⟨l1, r1, e1⟩ := (hEig k E₀ B N C S hH I γ' hdeg').1 _ τ'.v hv0 hh'.2.1
  obtain ⟨l2, r2, e2⟩ := (hEig k E₀ B N C S hH I γ (hm ▸ hdeg')).1 _ τ.v hv1 hh.2.1
  obtain rfl := I.φ.injective e1
  obtain rfl := I.φ.injective e2
  exact hex.unique ⟨r1, ok'⟩ ⟨hm ▸ r2, ok⟩
end
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B]

variable (k B) in
def cu (r : ℚ) (hr : r ≠ 0) : Bˣ := Units.mk0 (algebraMap k B (r : k))
  ((map_ne_zero_iff _ (algebraMap k B).injective).2 (by exact_mod_cast hr))
theorem ratCentralUnit_val (r : ℚ) (hr : r ≠ 0) : ((cu k B r hr : Bˣ) : B) = algebraMap k B (r : k) := rfl
theorem ratCentralUnit_comm (r : ℚ) (hr : r ≠ 0) (y : Bˣ) : cu k B r hr * y = y * cu k B r hr := Units.ext (Algebra.commutes _ _)
theorem ratCentralUnit_mul (r s : ℚ) (hr : r ≠ 0) (hs : s ≠ 0) : cu k B r hr * cu k B s hs = cu k B (r * s) (mul_ne_zero hr hs) :=
  Units.ext (by
    show algebraMap k B (r : k) * algebraMap k B (s : k) = algebraMap k B ((r * s : ℚ) : k)
    rw [← map_mul]; push_cast; rfl)
theorem eq_ratCentralUnit_mul {r : ℚ} (hr : r ≠ 0) {x y : Bˣ} (h : (x : B) = algebraMap k B (r : k) * y) : x = cu k B r hr * y :=
  Units.ext h

theorem beta_part {β β' t b b' d0 g : Bˣ} {c c' e0 : ℚ} (hc : 0 < c) (hc' : 0 < c') (he : 0 < e0)
    (U1 : ((β * t : Bˣ) : B) = algebraMap k B (c : k) * (star (b : B) * b))
    (U2 : ((β' * (g * t * g⁻¹) : Bˣ) : B) = algebraMap k B (c' : k) * (star (b' : B) * b'))
    (U3 : star (d0 : B) * d0 = algebraMap k B (e0 : k)) (hg : b' * g = d0 * b) :
    ∃ e : ℚ, 0 < e ∧ (β : B) = algebraMap k B (e : k) * (star (g : B) * β' * g) := by
  obtain ⟨C1, e1, c1, V1⟩ : ∃ C1 : Bˣ, C1 = cu k B c hc.ne' ∧ (∀ y, C1 * y = y * C1) ∧ β * t = C1 * (star b * b) :=
    ⟨_, rfl, ratCentralUnit_comm _ _, eq_ratCentralUnit_mul _ (by rw [U1, Units.val_mul, Units.coe_star])⟩
  obtain ⟨C2, e2, c2, V2⟩ : ∃ C2 : Bˣ, C2 = cu k B c' hc'.ne' ∧ (∀ y, C2 * y = y * C2) ∧
      β' * (g * t * g⁻¹) = C2 * (star b' * b') :=
    ⟨_, rfl, ratCentralUnit_comm _ _, eq_ratCentralUnit_mul _ (by rw [U2, Units.val_mul, Units.coe_star])⟩
  obtain ⟨C3, e3, c3, V3⟩ : ∃ C3 : Bˣ, C3 = cu k B e0 he.ne' ∧ (∀ y, C3 * y = y * C3) ∧ star d0 * d0 = C3 :=
    ⟨_, rfl, ratCentralUnit_comm _ _, Units.ext (by rw [Units.val_mul, Units.coe_star]; exact U3)⟩
  have A1 : β' = C2 * (star b' * b') * (g * t⁻¹ * g⁻¹) := by
    calc β' = β' * (g * t * g⁻¹) * (g * t * g⁻¹)⁻¹ := by group
      _ = _ := by rw [V2]; group
  have A4 : star b * b = C1⁻¹ * (β * t) := by rw [V1]; group
  have key : star g * β' * g = C2 * C3 * C1⁻¹ * β := by
    calc star g * β' * g = star g * C2 * (star b' * b') * (g * t⁻¹ * g⁻¹) * g := by rw [A1]; group
      _ = C2 * (star g * star b' * b' * g * t⁻¹) := by rw [(c2 (star g)).symm]; group
      _ = C2 * (star (b' * g) * (b' * g) * t⁻¹) := by rw [star_mul]; group
      _ = C2 * (star b * (star d0 * d0) * b * t⁻¹) := by rw [hg, star_mul]; group
      _ = C2 * (C3 * (star b * b) * t⁻¹) := by rw [V3, (c3 (star b)).symm]; group
      _ = C2 * (C3 * (C1⁻¹ * (β * t)) * t⁻¹) := by rw [A4]
      _ = C2 * C3 * C1⁻¹ * β := by group
  have hβ : β = C1 * (C2 * C3)⁻¹ * (star g * β' * g) := by
    rw [key]
    calc β = C1 * (C2 * C3)⁻¹ * (C2 * C3) * C1⁻¹ * β := by group
      _ = _ := by group
  refine ⟨c * (c' * e0)⁻¹, by positivity, ?_⟩
  have h5 : ((C1 * (C2 * C3)⁻¹ : Bˣ) : B) = algebraMap k B ((c * (c' * e0)⁻¹ : ℚ) : k) := by
    rw [e1, e2, e3, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mul, ratCentralUnit_val, ratCentralUnit_val, ratCentralUnit_val]
    push_cast; simp only [map_mul]
  have := congrArg Units.val hβ
  rw [Units.val_mul, h5] at this
  simpa [Units.coe_star] using this
end
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)} {E₀ : Fld}
  {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  (M : Model T E₀ K ψ) (v : Over k w) (ch : Bˣ → Qb → Bˣ × UnitaryTraceComparison.FiniteAdelicUnits k B)

theorem rel_conj {δ : UnitarySimilitudeGroupType B C} {x : UnitarySimilitudeGroupType B C} {τ : Tri C I} {γ : Bˣ} {lam : Qb} {b : Bˣ}
    (hh : τ.Hom τ γ (I.φ lam) δ.1) (hR : IsPositiveTwist I C γ lam (ch γ lam).1 (ch γ lam).2)
    (hx : x.1 = UnitaryTraceComparison.rationalToFiniteAdelicUnits b * ((ch γ lam).2)⁻¹ * τ.x) : x.1 * δ.1 = UnitaryTraceComparison.rationalToFiniteAdelicUnits (b * γ * b⁻¹) * x.1 := by
  have cγ := hR.comm γ rfl
  have hk : (ch γ lam).2⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ = UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * (ch γ lam).2⁻¹ := by
    calc _ = (ch γ lam).2⁻¹ * (UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * (ch γ lam).2) * (ch γ lam).2⁻¹ := by group
      _ = (ch γ lam).2⁻¹ * ((ch γ lam).2 * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ) * (ch γ lam).2⁻¹ := by rw [cγ.2]
      _ = _ := by group
  rw [hx, mul_assoc _ τ.x, ← hh.2.2, ← mul_assoc, mul_assoc (UnitaryTraceComparison.rationalToFiniteAdelicUnits b), hk]
  simp only [map_mul, map_inv]; group

theorem rel_iff (hH : Hyp k E₀ B N C S) (hEig : Eig) (hRt : Root) (hKer : LandherrTotallyPositiveSimilitude)
    (hch2 : ∀ g γ lam, (∃ t κ, IsPositiveTwist I C γ lam t κ) →
      ch (g * γ * g⁻¹) lam = (g * (ch γ lam).1 * g⁻¹, UnitaryTraceComparison.rationalToFiniteAdelicUnits g * (ch γ lam).2 * UnitaryTraceComparison.rationalToFiniteAdelicUnits g⁻¹))
    {δ : UnitarySimilitudeGroupType B C} (hsl : Slope ψ δ) {p q : T.Pt} {x y : UnitarySimilitudeGroupType B C} (hp : Rel M v ch δ p x)
    (hq : Rel M v ch δ q y) : p = q ↔ ∃ d ∈ Del B C, y = d * x := by
  obtain ⟨hIp, τ, γ, lam, hU, hh, hR, b, c, hc, hb, hx⟩ := hp
  obtain ⟨hIq, τ', γ', lam', hU', hh', hR', b', c', hc', hb', hy⟩ := hq
  have key : ∀ g, γ' = g * γ * g⁻¹ → lam' = lam ∧
      ch γ' lam' = (g * (ch γ lam).1 * g⁻¹, UnitaryTraceComparison.rationalToFiniteAdelicUnits g * (ch γ lam).2 * UnitaryTraceComparison.rationalToFiniteAdelicUnits g⁻¹) := fun g hg => by
    have e := lam_eq M v hH hEig hRt hsl hIp hIq hU hU' hh hh' hg
    refine ⟨e, ?_⟩; rw [e, hg]; exact hch2 g γ lam ⟨_, _, hR⟩
  have ex := rel_conj ch hh hR hx
  constructor
  · rintro rfl
    obtain ⟨g, μ, hg⟩ := (T.un_iff p τ p τ' 1 hU hU').1 (T.act_one p).symm
    have hx' : τ'.x = UnitaryTraceComparison.rationalToFiniteAdelicUnits g * τ.x := by
      have := hg.2.2; rw [OneMemClass.coe_one, mul_one] at this; exact this.symm
    have hγ' : γ' = g * γ * g⁻¹ := UnitaryTraceComparison.G1.rat_inj (by
      have e1 := hh'.2.2; rw [hx'] at e1
      rw [map_mul, map_mul, map_inv]
      calc UnitaryTraceComparison.rationalToFiniteAdelicUnits γ' = UnitaryTraceComparison.rationalToFiniteAdelicUnits γ' * (UnitaryTraceComparison.rationalToFiniteAdelicUnits g * τ.x) * (UnitaryTraceComparison.rationalToFiniteAdelicUnits g * τ.x)⁻¹ := by group
        _ = UnitaryTraceComparison.rationalToFiniteAdelicUnits g * τ.x * δ.1 * (UnitaryTraceComparison.rationalToFiniteAdelicUnits g * τ.x)⁻¹ := by rw [e1]
        _ = UnitaryTraceComparison.rationalToFiniteAdelicUnits g * (UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * τ.x) * (UnitaryTraceComparison.rationalToFiniteAdelicUnits g * τ.x)⁻¹ := by rw [mul_assoc (UnitaryTraceComparison.rationalToFiniteAdelicUnits g), ← hh.2.2]
        _ = _ := by group)
    obtain ⟨rfl, hch⟩ := key g hγ'
    simp only [hch] at hy
    refine ⟨y * x⁻¹, Subgroup.mem_subgroupOf.2 ⟨b' * g * b⁻¹, ?_⟩, by group⟩
    show UnitaryTraceComparison.rationalToFiniteAdelicUnits (b' * g * b⁻¹) = (y * x⁻¹).1
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hy, hx, hx']; simp only [map_mul, map_inv]; group
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨d0, hd0⟩ := Subgroup.mem_subgroupOf.1 hd
    obtain ⟨ν, hν⟩ := d.2
    rw [← hd0] at hν
    obtain ⟨e0, he0, hdd⟩ := (hKer k E₀ B N C S hH).2 d0 ν hν
    have ey := rel_conj ch hh' hR' hy
    have e3 : UnitaryTraceComparison.rationalToFiniteAdelicUnits (E := k) (b' * γ' * b'⁻¹) = UnitaryTraceComparison.rationalToFiniteAdelicUnits (d0 * (b * γ * b⁻¹) * d0⁻¹) := by
      have e4 : (d * x).1 * δ.1 = UnitaryTraceComparison.rationalToFiniteAdelicUnits d0 * UnitaryTraceComparison.rationalToFiniteAdelicUnits (b * γ * b⁻¹) * x.1 := by
        rw [Subgroup.coe_mul, mul_assoc, ex, ← hd0, ← mul_assoc]
      rw [ey, Subgroup.coe_mul, ← hd0] at e4
      calc UnitaryTraceComparison.rationalToFiniteAdelicUnits (b' * γ' * b'⁻¹)
          = UnitaryTraceComparison.rationalToFiniteAdelicUnits (b' * γ' * b'⁻¹) * (UnitaryTraceComparison.rationalToFiniteAdelicUnits d0 * x.1) * (UnitaryTraceComparison.rationalToFiniteAdelicUnits d0 * x.1)⁻¹ := by group
        _ = UnitaryTraceComparison.rationalToFiniteAdelicUnits d0 * UnitaryTraceComparison.rationalToFiniteAdelicUnits (b * γ * b⁻¹) * x.1 * (UnitaryTraceComparison.rationalToFiniteAdelicUnits d0 * x.1)⁻¹ := by rw [e4]
        _ = _ := by simp only [map_mul, map_inv]; group
    have hγ' : γ' = (b'⁻¹ * d0 * b) * γ * (b'⁻¹ * d0 * b)⁻¹ := by
      have := UnitaryTraceComparison.G1.rat_inj e3
      calc γ' = b'⁻¹ * (b' * γ' * b'⁻¹) * b' := by group
        _ = _ := by rw [this]; group
    obtain ⟨rfl, hch⟩ := key _ hγ'
    simp only [hch] at hb' hy
    have hx' : τ'.x = UnitaryTraceComparison.rationalToFiniteAdelicUnits (b'⁻¹ * d0 * b) * τ.x := by
      calc τ'.x = (UnitaryTraceComparison.rationalToFiniteAdelicUnits (b'⁻¹ * d0 * b) * (ch γ lam').2 * UnitaryTraceComparison.rationalToFiniteAdelicUnits (b'⁻¹ * d0 * b)⁻¹) * (UnitaryTraceComparison.rationalToFiniteAdelicUnits b')⁻¹ *
            (UnitaryTraceComparison.rationalToFiniteAdelicUnits b' * (UnitaryTraceComparison.rationalToFiniteAdelicUnits (b'⁻¹ * d0 * b) * (ch γ lam').2 * UnitaryTraceComparison.rationalToFiniteAdelicUnits (b'⁻¹ * d0 * b)⁻¹)⁻¹ * τ'.x) := by
            group
        _ = (UnitaryTraceComparison.rationalToFiniteAdelicUnits (b'⁻¹ * d0 * b) * (ch γ lam').2 * UnitaryTraceComparison.rationalToFiniteAdelicUnits (b'⁻¹ * d0 * b)⁻¹) * (UnitaryTraceComparison.rationalToFiniteAdelicUnits b')⁻¹ *
            (d * x).1 := by rw [← hy]
        _ = _ := by rw [Subgroup.coe_mul, ← hd0, hx]; simp only [map_mul, map_inv]; group
    obtain ⟨e, he, hβ⟩ := beta_part hc hc' he0 hb hb' hdd (show b' * (b'⁻¹ * d0 * b) = d0 * b by group)
    obtain ⟨hdeg', -⟩ := root_of v hH hRt hh'.2.2 hsl
    have hv0 : τ'.v ≠ 0 := fun e => by have := τ'.line; rw [e] at this; simp at this
    have hev : I.ψ γ' *ᵥ (I.ψ (b'⁻¹ * d0 * b : Bˣ) *ᵥ τ.v) = I.φ lam' • (I.ψ (b'⁻¹ * d0 * b : Bˣ) *ᵥ τ.v) := by
      rw [Matrix.mulVec_mulVec, ← map_mul, hγ',
        show ((((b'⁻¹ * d0 * b) * γ * (b'⁻¹ * d0 * b)⁻¹ : Bˣ) : B) * ((b'⁻¹ * d0 * b : Bˣ) : B)) =
          ((b'⁻¹ * d0 * b : Bˣ) : B) * γ by
          rw [← Units.val_mul, ← Units.val_mul]; congr 1; group,
        map_mul, ← Matrix.mulVec_mulVec, hh.2.1, Matrix.mulVec_smul]
    obtain ⟨μ, hμ⟩ := (hEig k E₀ B N C S hH I γ' hdeg').2.2 _ τ'.v _ hv0 hh'.2.1 hev
    have hom : τ.Hom τ' (b'⁻¹ * d0 * b) μ (1 : UnitarySimilitudeGroupType B C).1 :=
      ⟨⟨e, he, hβ⟩, hμ, by rw [hx', OneMemClass.coe_one, mul_one]⟩
    have := (T.un_iff p τ q τ' 1 hU hU').2 ⟨_, μ, hom⟩
    rwa [T.act_one] at this
end
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)} {E₀ : Fld}
  {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {M : Model T E₀ K ψ} {v : Over k w} {ch : Bˣ → Qb → Bˣ × UnitaryTraceComparison.FiniteAdelicUnits k B}

theorem rel_del {δ : UnitarySimilitudeGroupType B C} {p : T.Pt} {x : UnitarySimilitudeGroupType B C} (h : Rel M v ch δ p x) : x * δ * x⁻¹ ∈ Del B C := by
  obtain ⟨-, τ, γ, lam, -, hh, hR, b, -, -, -, hx⟩ := h
  refine Subgroup.mem_subgroupOf.2 ⟨b * γ * b⁻¹, ?_⟩
  have := rel_conj ch hh hR hx
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, this]; group

omit [FiniteDimensional k B] in
theorem lineStabiliser_le : LineStabiliser K ψ ≤ K := (Subgroup.closure_le _).2 fun _ h => h.1
omit [FiniteDimensional k B] in
theorem mem_parahoricLevel_of_level_of_mem_levi (L : LL C E₀ K ψ) {a : UnitarySimilitudeGroupType B C} (ha : a ∈ K) (hm : a ∈ MM (C := C) ψ) : a ∈ LineStabiliser K ψ :=
  Subgroup.subset_closure ⟨ha, fun i hi => by rw [L.inP a hm i hi, map_zero]; exact zero_lt_one⟩
end

theorem stB2' (hS : StSoft) (hTw : Tw) (hEig : Eig) (hRt : Root) (hKer : LandherrTotallyPositiveSimilitude) (hLoc : Loc)
    (hTr : TrCnt) : OrdinaryFixedPointsDefiniteComparison := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S I T K w ψ M v hH hsm hsplit hgood f F hE
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ :=
    hLoc k E₀ B N C S K w ψ hH (T.small_isOpen_isCompact K hsm).1 (T.small_isOpen_isCompact K hsm).2 hsplit hgood
  have L : LL C E₀ K ψ := ⟨fun m hm => ((l1 m).1 hm).1, l4, fun a b ha hb => (l5 a b ha hb).1,
    fun a ha => (l5 a a ha ha).2, l6, l7, l8, l9, l10, l11⟩
  obtain ⟨fin1, fin2, -, -⟩ := (hS k E₀ B N C S hH).2.2.2.2 (LineStabiliser K ψ) l2 l3
  obtain ⟨ch, hch1, hch2⟩ := exists_equivariant_twist_choice I C
  have hf : HFn (LeviLevelSubgroup K ψ) f := hE.hf
  have hsl : ∀ m, f m ≠ 0 → Slope ψ m.1 := hE.sl
  choose P D hPD using fun α : ↥(IgusaFixedIndexSet M v f) => ex1 M v L hf hsl α.2
  have hfD : ∀ α, f (D α) = f α.1.2.out := fun α => rep_f M v L hf hsl (hPD α)
  have hfD0 : ∀ α, f (D α) ≠ 0 := fun α => by rw [hfD]; exact α.2.choose_spec.2
  have hIg : ∀ α, M.Ig v (P α) (P α) := fun α => by
    obtain ⟨hz, h1, -, -⟩ := hPD α; exact igusa_refl_right₂ M v h1
  have hfix : ∀ α, T.act (P α) (D α) = P α := fun α => (hPD α).choose_spec.2.1
  choose X hX using fun α => rel_ex M v ch hH hTw hEig hRt hKer hch1 (hIg α) (hfix α) (hsl _ (hfD0 α))
  have hFD : ∀ α, F (D α) = f (D α) := fun α => hE.res (D α) (hsl _ (hfD0 α))
  have H2 : ∀ x g, x * g * x⁻¹ ∈ Del B C → F g ≠ 0 → ∃ α, ∃ γ ∈ Del B C, ∃ c ∈ LineStabiliser K ψ,
      x = γ * (X α, (D α : UnitarySimilitudeGroupType B C)).1 * c ∧ g = c⁻¹ * (X α, (D α : UnitarySimilitudeGroupType B C)).2 * c := by
    intro x g hx hg
    obtain ⟨a, ha, b, hb, m, hm, rfl⟩ := hE.supp g hg
    obtain ⟨c, hc, m', hm', hsm', e⟩ := l12 a ha b hb m m.2 hm
    have hFm : F m' = f ⟨m', hm'⟩ := hE.res ⟨m', hm'⟩ hsm'
    have hFc : F (c * m' * c⁻¹) = F m' := by
      rw [(hE.hF.1 _ (Subgroup.inv_mem _ hc) _).2, (hE.hF.1 _ hc _).1]
    have hF0 : f ⟨m', hm'⟩ ≠ 0 := by
      rw [← hFm, ← hFc, ← e]; exact hg
    rw [e] at hx ⊢
    have hx' : (x * c) * m' * (x * c)⁻¹ ∈ Del B C := by
      convert hx using 1; group
    obtain ⟨p, hp, hR⟩ := rel_back M v ch hH hTw hEig hRt hKer hch1 L.one hx' hsm'
    obtain ⟨α, hα, hrep⟩ := surj1 M v L hsm hf hsl hR.1 (d := ⟨m', hm'⟩) hp hF0
    obtain ⟨b', hbK, hbM, e1, e2⟩ := hrep (P ⟨α, hα⟩) (D ⟨α, hα⟩) (hPD ⟨α, hα⟩)
    have hR2 := rel_act L.inP (hX ⟨α, hα⟩) hbM
    rw [← e1, show b'⁻¹ * ((D ⟨α, hα⟩ : MM (C := C) ψ) : UnitarySimilitudeGroupType B C) * b' = m' from e2.symm] at hR2
    obtain ⟨d, hd, hd'⟩ := (rel_iff M v ch hH hEig hRt hKer hch2 hsm' hR hR2).1 rfl
    refine ⟨⟨α, hα⟩, d⁻¹, Subgroup.inv_mem _ hd, b' * c⁻¹,
      Subgroup.mul_mem _ (mem_parahoricLevel_of_level_of_mem_levi L hbK hbM) (Subgroup.inv_mem _ hc), ?_, ?_⟩
    · show x = d⁻¹ * X ⟨α, hα⟩ * (b' * c⁻¹)
      calc x = d⁻¹ * (d * (x * c)) * c⁻¹ := by group
        _ = _ := by rw [← hd']; group
    · show c * m' * c⁻¹ = (b' * c⁻¹)⁻¹ * (D ⟨α, hα⟩ : UnitarySimilitudeGroupType B C) * (b' * c⁻¹)
      rw [show m' = b'⁻¹ * ((D ⟨α, hα⟩ : MM (C := C) ψ) : UnitarySimilitudeGroupType B C) * b' from e2]; group
  have H3 : ∀ α α', ∀ γ ∈ Del B C, ∀ c ∈ LineStabiliser K ψ, (X α', (D α' : UnitarySimilitudeGroupType B C)).1 = γ * (X α, (D α : UnitarySimilitudeGroupType B C)).1 * c →
      (X α', (D α' : UnitarySimilitudeGroupType B C)).2 = c⁻¹ * (X α, (D α : UnitarySimilitudeGroupType B C)).2 * c → α = α' ∧ c = 1 := by
    intro α α' γ hγ c hc e1 e2
    have e2' : c * (D α' : UnitarySimilitudeGroupType B C) = (D α : UnitarySimilitudeGroupType B C) * c := by
      simp only at e2; rw [e2]; group
    have hcM := l13 c hc (D α') (D α) (D α').2 (D α).2 (hsl _ (hfD0 α')) (hsl _ (hfD0 α)) e2'
    have hcK := lineStabiliser_le hc
    have hR1 := rel_act L.inP (hX α) hcM
    simp only at e1 e2
    rw [← e2] at hR1
    have e3 : T.act (P α) c = P α' :=
      (rel_iff M v ch hH hEig hRt hKer hch2 (hsl _ (hfD0 α')) hR1 (hX α')).2 ⟨γ, hγ, by rw [e1]; group⟩
    have hαα : α.1 = α'.1 := eq_of_representsIgusaIndex M v L (hPD α) (hPD α') hcK hcM e3.symm e2
    obtain rfl : α = α' := Subtype.ext hαα
    exact ⟨rfl, T.pt_free K (P α) c hsm hcK e3⟩
  obtain ⟨hfinA, htr⟩ := hTr (UnitarySimilitudeGroupType B C) (LineStabiliser K ψ) (Del B C) F (↥(IgusaFixedIndexSet M v f)) (fun α => (X α, (D α : UnitarySimilitudeGroupType B C)))
    hE.hF fin1 fin2 (fun α => ⟨rel_del (hX α), by rw [hFD]; exact hfD0 α⟩) H2 H3
  have hc := AddMonoidHom.map_finsum (f := fun j : ↥(IgusaFixedIndexSet M v f) => f j.1.2.out) (Int.castAddHom ℂ)
    (Set.toFinite _)
  simp only [Int.coe_castAddHom] at hc
  rw [htr, igusaCount_eq_finsum₂ M v (Set.finite_coe_iff.1 hfinA), ← finsum_set_coe_eq_finsum_mem, hc]
  congr 1; ext α
  simp only [hFD, hfD]
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.Tc
variable {Γ : Type} [Group Γ] {K Δ : Subgroup Γ} {F : Γ → ℤ} {A : Type} {j : A → Γ × Γ}

theorem rel_sum {ι τ : Type} (P : Finset ι) (T : Finset τ) (R : ι → τ → Prop) (f : ι → ℤ)
    (w : τ → ℤ) (n : ℕ) (h1 : ∀ g ∈ P, ∃! t, t ∈ T ∧ R g t)
    (h2 : ∀ t ∈ T, (P.filter (R · t)).card = n)
    (h3 : ∀ g ∈ P, ∀ t ∈ T, R g t → f g = w t) : ∑ g ∈ P, f g = n * ∑ t ∈ T, w t := by
  have e : ∀ g ∈ P, f g = ∑ t ∈ T, if R g t then f g else 0 := by
    intro g hg
    obtain ⟨t, ⟨ht, hr⟩, hu⟩ := h1 g hg
    rw [Finset.sum_eq_single t (fun b hb hne => if_neg fun h => hne (hu b ⟨hb, h⟩))
      (fun h => absurd ht h), if_pos hr]
  rw [Finset.sum_congr rfl e, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← Finset.sum_filter, Finset.sum_congr rfl (fun g hg => h3 g (Finset.mem_filter.1 hg).1 t ht
    (Finset.mem_filter.1 hg).2), Finset.sum_const, h2 t ht, nsmul_eq_mul]

structure TraceCountHypotheses (K Δ : Subgroup Γ) (F : Γ → ℤ) (j : A → Γ × Γ) : Prop where
  hF : HFn K F
  fin : ∀ x, {b | b ∈ K ∧ x * b * x⁻¹ ∈ Δ}.Finite
  jm : ∀ α, (j α).1 * (j α).2 * (j α).1⁻¹ ∈ Δ ∧ F (j α).2 ≠ 0
  cov : ∀ x g, x * g * x⁻¹ ∈ Δ → F g ≠ 0 →
    ∃ α, ∃ γ ∈ Δ, ∃ c ∈ K, x = γ * (j α).1 * c ∧ g = c⁻¹ * (j α).2 * c
  free : ∀ α α', ∀ γ ∈ Δ, ∀ c ∈ K, (j α').1 = γ * (j α).1 * c → (j α').2 = c⁻¹ * (j α).2 * c →
    α = α' ∧ c = 1

def IsInPairOrbit (K Δ : Subgroup Γ) (j : A → Γ × Γ) (x g : Γ) (α : A) : Prop :=
  ∃ γ ∈ Δ, ∃ c ∈ K, x = γ * (j α).1 * c ∧ g = c⁻¹ * (j α).2 * c
def Pd (Δ : Subgroup Γ) (F : Γ → ℤ) (x : Γ) : Set Γ := {g | x * g * x⁻¹ ∈ Δ ∧ F g ≠ 0}
def ConjugateInterSet (K Δ : Subgroup Γ) (x : Γ) : Set Γ := {b | b ∈ K ∧ x * b * x⁻¹ ∈ Δ}

theorem F_conj (h : HFn K F) {c : Γ} (hc : c ∈ K) (g : Γ) : F (c⁻¹ * g * c) = F g := by
  rw [(h.1 c hc _).2, (h.1 c⁻¹ (inv_mem hc) _).1]

theorem F_out (h : HFn K F) (g : Γ) : F (g : Γ ⧸ K).out = F g := by
  simpa using Hk.phi_out h 1 g

theorem Hs_mul {x a b : Γ} (ha : a ∈ ConjugateInterSet K Δ x) (hb : b ∈ ConjugateInterSet K Δ x) : a * b ∈ ConjugateInterSet K Δ x := by
  refine ⟨mul_mem ha.1 hb.1, ?_⟩
  have : x * (a * b) * x⁻¹ = (x * a * x⁻¹) * (x * b * x⁻¹) := by group
  rw [this]; exact mul_mem ha.2 hb.2

theorem Hs_inv {x a : Γ} (ha : a ∈ ConjugateInterSet K Δ x) : a⁻¹ ∈ ConjugateInterSet K Δ x := by
  refine ⟨inv_mem ha.1, ?_⟩
  have : x * a⁻¹ * x⁻¹ = (x * a * x⁻¹)⁻¹ := by group
  rw [this]; exact inv_mem ha.2

theorem Hs_one {x : Γ} : (1 : Γ) ∈ ConjugateInterSet K Δ x := ⟨one_mem _, by simp [one_mem]⟩

theorem mul_mem_Pd (hF : HFn K F) {x g b : Γ} (hg : g ∈ Pd Δ F x) (hb : b ∈ ConjugateInterSet K Δ x) :
    g * b ∈ Pd Δ F x := by
  refine ⟨?_, by rw [(hF.1 b hb.1 _).2]; exact hg.2⟩
  have : x * (g * b) * x⁻¹ = (x * g * x⁻¹) * (x * b * x⁻¹) := by group
  rw [this]; exact mul_mem hg.1 hb.2

theorem conj_mem_Pd (hF : HFn K F) {x g b : Γ} (hg : g ∈ Pd Δ F x) (hb : b ∈ ConjugateInterSet K Δ x) :
    b⁻¹ * g * b ∈ Pd Δ F x := by
  refine ⟨?_, by rw [F_conj hF hb.1]; exact hg.2⟩
  have : x * (b⁻¹ * g * b) * x⁻¹ = (x * b⁻¹ * x⁻¹) * (x * g * x⁻¹) * (x * b * x⁻¹) := by group
  rw [this]; exact mul_mem (mul_mem (Hs_inv hb).2 hg.1) hb.2

theorem mem_Pd_of_Rl (h : TraceCountHypotheses K Δ F j) {x g : Γ} {α : A} (r : IsInPairOrbit K Δ j x g α) : g ∈ Pd Δ F x := by
  obtain ⟨γ, hγ, c, hc, rfl, rfl⟩ := r
  refine ⟨?_, by rw [F_conj h.hF hc]; exact (h.jm α).2⟩
  have : γ * (j α).1 * c * (c⁻¹ * (j α).2 * c) * (γ * (j α).1 * c)⁻¹ =
      γ * ((j α).1 * (j α).2 * (j α).1⁻¹) * γ⁻¹ := by group
  rw [this]; exact mul_mem (mul_mem hγ (h.jm α).1) (inv_mem hγ)

theorem Rl_unique₂ (h : TraceCountHypotheses K Δ F j) {x g : Γ} {α α' : A} (r : IsInPairOrbit K Δ j x g α)
    (r' : IsInPairOrbit K Δ j x g α') : α = α' := by
  obtain ⟨γ, hγ, c, hc, e1, e2⟩ := r
  obtain ⟨γ', hγ', c', hc', e3, e4⟩ := r'
  refine (h.free α α' (γ'⁻¹ * γ) (mul_mem (inv_mem hγ') hγ) (c * c'⁻¹)
    (mul_mem hc (inv_mem hc')) ?_ ?_).1
  · have t : (j α').1 = γ'⁻¹ * x * c'⁻¹ := by rw [e3]; group
    rw [t, e1]; group
  · have t : (j α').2 = c' * g * c'⁻¹ := by rw [e4]; group
    rw [t, e2]; group

theorem Rl_conj {x g b : Γ} {α : A} (hb : b ∈ ConjugateInterSet K Δ x) (r : IsInPairOrbit K Δ j x g α) :
    IsInPairOrbit K Δ j x (b⁻¹ * g * b) α := by
  obtain ⟨γ, hγ, c, hc, e1, e2⟩ := r
  refine ⟨x * b⁻¹ * x⁻¹ * γ, mul_mem (Hs_inv hb).2 hγ, c * b, mul_mem hc hb.1, ?_, ?_⟩
  · have t : γ * (j α).1 = x * c⁻¹ := by rw [e1]; group
    calc x = x * b⁻¹ * x⁻¹ * (x * c⁻¹) * (c * b) := by group
      _ = x * b⁻¹ * x⁻¹ * (γ * (j α).1) * (c * b) := by rw [t]
      _ = _ := by group
  · rw [e2]; group

theorem exists_conj_of_Rl {x g g' : Γ} {α : A} (r : IsInPairOrbit K Δ j x g α) (r' : IsInPairOrbit K Δ j x g' α) :
    ∃ b ∈ ConjugateInterSet K Δ x, g' = b⁻¹ * g * b := by
  obtain ⟨γ, hγ, c, hc, e1, e2⟩ := r
  obtain ⟨γ', hγ', c', hc', e3, e4⟩ := r'
  refine ⟨c⁻¹ * c', ⟨mul_mem (inv_mem hc) hc', ?_⟩, by rw [e2, e4]; group⟩
  have e5 : x * (c⁻¹ * c') = γ * γ'⁻¹ * x := by
    calc x * (c⁻¹ * c') = (γ * (j α).1 * c) * (c⁻¹ * c') := by rw [← e1]
      _ = γ * γ'⁻¹ * (γ' * (j α).1 * c') := by group
      _ = _ := by rw [← e3]
  have : x * (c⁻¹ * c') * x⁻¹ = γ * γ'⁻¹ := by rw [e5]; group
  rw [this]; exact mul_mem hγ (inv_mem hγ')

theorem free_e (h : TraceCountHypotheses K Δ F j) {x g e : Γ} (hg : g ∈ Pd Δ F x) (he : e ∈ ConjugateInterSet K Δ x)
    (hc' : e⁻¹ * g * e = g) : e = 1 := by
  obtain ⟨α, γ, hγ, c, hc, e1, e2⟩ := h.cov x g hg.1 hg.2
  have y1 : (j α).1 = γ⁻¹ * x * c⁻¹ := by rw [e1]; group
  have g1 : (j α).2 = c * g * c⁻¹ := by rw [e2]; group
  have := (h.free α α (γ⁻¹ * (x * e⁻¹ * x⁻¹) * γ)
    (mul_mem (mul_mem (inv_mem hγ) (Hs_inv he).2) hγ) (c * e * c⁻¹)
    (mul_mem (mul_mem hc he.1) (inv_mem hc)) ?_ ?_).2
  · calc e = c⁻¹ * (c * e * c⁻¹) * c := by group
      _ = 1 := by rw [this]; group
  · have t : γ⁻¹ * (x * e⁻¹ * x⁻¹) * γ * (j α).1 * (c * e * c⁻¹) = γ⁻¹ * x * c⁻¹ := by
      rw [y1]; group
    rw [t]; exact y1
  · have t : (c * e * c⁻¹)⁻¹ * (j α).2 * (c * e * c⁻¹) = c * (e⁻¹ * g * e) * c⁻¹ := by
      rw [g1]; group
    rw [t, hc']; exact g1

theorem finite_Pd (h : TraceCountHypotheses K Δ F j) (x : Γ) : (Pd Δ F x).Finite := by
  refine Set.Finite.of_finite_fibers (fun g : Γ => (g : Γ ⧸ K)) ?_ ?_
  · refine (Hk.sup h.hF).finite_toSet.subset ?_
    rintro _ ⟨g, hg, rfl⟩
    exact (Hk.mem_sup h.hF).2 (by rw [F_out h.hF]; exact hg.2)
  · rintro _ ⟨g0, hg0, rfl⟩
    refine ((h.fin x).image (g0 * ·)).subset ?_
    rintro g ⟨hg, he⟩
    have h1 : g0⁻¹ * g ∈ K := QuotientGroup.eq.1 (Eq.symm he)
    refine ⟨g0⁻¹ * g, ⟨h1, ?_⟩, by simp⟩
    have : x * (g0⁻¹ * g) * x⁻¹ = (x * g0 * x⁻¹)⁻¹ * (x * g * x⁻¹) := by group
    rw [this]; exact mul_mem (inv_mem hg0.1) hg.1

def OrbitsOverDoubleCoset (K Δ : Subgroup Γ) (j : A → Γ × Γ) (x : Γ) : Set A := {α | ∃ g, IsInPairOrbit K Δ j x g α}

theorem Ax_fin (h : TraceCountHypotheses K Δ F j) (x : Γ) : (OrbitsOverDoubleCoset K Δ j x).Finite := by
  have t : ∀ a : OrbitsOverDoubleCoset K Δ j x, ∃ g, IsInPairOrbit K Δ j x g a := fun a => a.2
  choose σ hσ using t
  have := (finite_Pd h x).to_subtype
  have : Finite (OrbitsOverDoubleCoset K Δ j x) := Finite.of_injective
    (fun a => (⟨σ a, mem_Pd_of_Rl h (hσ a)⟩ : Pd Δ F x)) (fun a b e => by
      have e' : σ a = σ b := congrArg Subtype.val e
      have r := hσ b
      rw [← e'] at r
      exact Subtype.ext (Rl_unique₂ h (hσ a) r))
  exact Set.toFinite _

theorem A_fin (h : TraceCountHypotheses K Δ F j) {X : Finset Γ} (hX : ∀ x, ∃ γ ∈ Δ, ∃ a ∈ X, ∃ b ∈ K, x = γ * a * b) :
    Finite A := by
  have : (Set.univ : Set A).Finite := by
    refine (X.finite_toSet.biUnion fun a _ => Ax_fin h a).subset fun α _ => ?_
    obtain ⟨γ, hγ, a, ha, b, hb, e⟩ := hX (j α).1
    refine Set.mem_biUnion ha ⟨b * (j α).2 * b⁻¹, γ⁻¹, inv_mem hγ, b⁻¹, inv_mem hb, ?_, by group⟩
    rw [e]; group
  exact Set.finite_univ_iff.1 this
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.Tc
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.Tc
variable {Γ : Type} [Group Γ] {K Δ : Subgroup Γ} {F : Γ → ℤ} {A : Type} {j : A → Γ × Γ}

theorem fib1 (h : TraceCountHypotheses K Δ F j) (x : Γ) {g0 : Γ} (hg0 : g0 ∈ Pd Δ F x) :
    ((finite_Pd h x).toFinset.filter (fun g : Γ => (g : Γ ⧸ K) = g0)).card = (h.fin x).toFinset.card := by
  have : (finite_Pd h x).toFinset.filter (fun g : Γ => (g : Γ ⧸ K) = g0) =
      (h.fin x).toFinset.image (g0 * ·) := by
    ext g
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨hg, he⟩
      have h1 : g0⁻¹ * g ∈ K := QuotientGroup.eq.1 (Eq.symm he)
      refine ⟨g0⁻¹ * g, ⟨h1, ?_⟩, by simp⟩
      have : x * (g0⁻¹ * g) * x⁻¹ = (x * g0 * x⁻¹)⁻¹ * (x * g * x⁻¹) := by group
      rw [this]; exact mul_mem (inv_mem hg0.1) hg.1
    · rintro ⟨b, hb, rfl⟩
      exact ⟨mul_mem_Pd h.hF hg0 hb, QuotientGroup.mk_mul_of_mem _ hb.1⟩
  rw [this, Finset.card_image_of_injective _ (mul_right_injective g0)]

theorem card_filter_isInPairOrbit (h : TraceCountHypotheses K Δ F j) (x : Γ) {g0 : Γ} {α : A} (r : IsInPairOrbit K Δ j x g0 α) :
    ((finite_Pd h x).toFinset.filter (fun g => IsInPairOrbit K Δ j x g α)).card = (h.fin x).toFinset.card := by
  have hg0 := mem_Pd_of_Rl h r
  have : (finite_Pd h x).toFinset.filter (fun g => IsInPairOrbit K Δ j x g α) =
      (h.fin x).toFinset.image (fun b => b⁻¹ * g0 * b) := by
    ext g
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨-, hr⟩
      obtain ⟨b, hb, e⟩ := exists_conj_of_Rl r hr
      exact ⟨b, hb, e.symm⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨conj_mem_Pd h.hF hg0 hb, Rl_conj hb r⟩
  rw [this, Finset.card_image_of_injOn]
  intro a ha b hb e
  simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at ha hb
  have e1 : b * a⁻¹ = 1 := free_e h hg0 (Hs_mul hb (Hs_inv ha)) (by
    have e' : a⁻¹ * g0 * a = b⁻¹ * g0 * b := e
    calc (b * a⁻¹)⁻¹ * g0 * (b * a⁻¹) = a * (b⁻¹ * g0 * b) * a⁻¹ := by group
      _ = a * (a⁻¹ * g0 * a) * a⁻¹ := by rw [e']
      _ = g0 := by group)
  exact (mul_inv_eq_one.1 e1).symm

theorem per_x (h : TraceCountHypotheses K Δ F j) (x : Γ) :
    ∑ δ ∈ Hk.sup h.hF, (if ∃ γ ∈ Δ, ∃ c ∈ K, x * δ.out = γ * x * c then F δ.out else 0) =
      ∑ α ∈ (Ax_fin h x).toFinset, F (j α).2 := by
  set P := (finite_Pd h x).toFinset with hP
  set Hf := (h.fin x).toFinset with hHf
  set Q : Finset (Γ ⧸ K) := P.image (fun g : Γ => (g : Γ ⧸ K)) with hQ
  have hmP : ∀ g, g ∈ P ↔ g ∈ Pd Δ F x := fun g => Set.Finite.mem_toFinset _
  have hn : Hf.card ≠ 0 := Finset.card_ne_zero.2 ⟨1, (Set.Finite.mem_toFinset _).2 Hs_one⟩
  have a1 := rel_sum P Q (fun g q => (g : Γ ⧸ K) = q) F (fun q => F q.out) Hf.card
    (fun g hg => ⟨(g : Γ ⧸ K), ⟨Finset.mem_image_of_mem _ hg, rfl⟩, fun t ht => ht.2.symm⟩)
    (fun q hq => by
      obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.1 hq
      convert fib1 h x ((hmP g0).1 hg0))
    (fun g _ q _ e => by rw [← e, F_out h.hF])
  have a2 := rel_sum P (Ax_fin h x).toFinset (fun g α => IsInPairOrbit K Δ j x g α) F (fun α => F (j α).2)
    Hf.card
    (fun g hg => by
      have hg' := (hmP g).1 hg
      obtain ⟨α, r⟩ := h.cov x g hg'.1 hg'.2
      exact ⟨α, ⟨(Set.Finite.mem_toFinset _).2 ⟨g, r⟩, r⟩, fun t ht => Rl_unique₂ h ht.2 r⟩)
    (fun α hα => by
      obtain ⟨g0, r⟩ := (Set.Finite.mem_toFinset _).1 hα
      exact card_filter_isInPairOrbit h x r)
    (fun g _ α _ r => by
      obtain ⟨γ, -, c, hc, -, e⟩ := r
      rw [e, F_conj h.hF hc])
  have e : ∑ δ ∈ Hk.sup h.hF, (if ∃ γ ∈ Δ, ∃ c ∈ K, x * δ.out = γ * x * c then F δ.out else 0) =
      ∑ q ∈ Q, F q.out := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext δ
    simp only [Finset.mem_filter, hQ, Finset.mem_image]
    constructor
    · rintro ⟨hδ, γ, hγ, c, hc, e⟩
      refine ⟨δ.out * c⁻¹, (hmP _).2 ⟨?_, ?_⟩, ?_⟩
      · have : x * (δ.out * c⁻¹) * x⁻¹ = γ := by
          calc x * (δ.out * c⁻¹) * x⁻¹ = (x * δ.out) * c⁻¹ * x⁻¹ := by group
            _ = γ := by rw [e]; group
        rw [this]; exact hγ
      · rw [(h.hF.1 _ (inv_mem hc) _).2]; exact (Hk.mem_sup h.hF).1 hδ
      · rw [QuotientGroup.mk_mul_of_mem _ (inv_mem hc)]; exact QuotientGroup.out_eq' δ
    · rintro ⟨g, hg, rfl⟩
      have hg' := (hmP g).1 hg
      refine ⟨(Hk.mem_sup h.hF).2 (by rw [F_out h.hF]; exact hg'.2), ?_⟩
      obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul K g
      refine ⟨x * g * x⁻¹, hg'.1, a, a.2, ?_⟩
      rw [ha]; group
  rw [e]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hn : (Hf.card : ℤ) ≠ 0) (a1.symm.trans a2)
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.Tc
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
namespace Tc
variable {Γ : Type} [Group Γ] {K Δ : Subgroup Γ} {F : Γ → ℤ} {A : Type} {j : A → Γ × Γ}

def dc (K Δ : Subgroup Γ) : Setoid Γ where
  r x y := ∃ γ ∈ Δ, ∃ c ∈ K, x = γ * y * c
  iseqv := ⟨fun x => ⟨1, one_mem _, 1, one_mem _, by simp⟩,
    fun ⟨γ, hγ, c, hc, e⟩ => ⟨γ⁻¹, inv_mem hγ, c⁻¹, inv_mem hc, by rw [e]; group⟩,
    fun ⟨γ, hγ, c, hc, e⟩ ⟨γ', hγ', c', hc', e'⟩ =>
      ⟨γ * γ', mul_mem hγ hγ', c' * c, mul_mem hc' hc, by rw [e, e']; group⟩⟩

abbrev DoubleCosetQuotient₂ (K Δ : Subgroup Γ) : Type := Quotient (dc K Δ)

theorem mem_doubleCosetFunctions_iff {f : Γ → ℂ} : f ∈ DoubleCosetFunctions K Δ ↔
    (∀ a ∈ K, ∀ x, f (x * a) = f x) ∧ ∀ γ ∈ Δ, ∀ x, f (γ * x) = f x := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 h
    exact ⟨fun a ha x => congrFun (Hk.mem_subgroupFixedVectors₂.1 h1 a ha) x, h2⟩
  · rintro ⟨h1, h2⟩
    exact Submodule.mem_inf.2 ⟨Hk.mem_subgroupFixedVectors₂.2 fun a ha => funext fun x => h1 a ha x, h2⟩

theorem apply_eq_of_mem_AF_of_rel {f : Γ → ℂ} (hf : f ∈ DoubleCosetFunctions K Δ) {x y : Γ} (h : (dc K Δ).r x y) : f x = f y := by
  obtain ⟨γ, hγ, c, hc, rfl⟩ := h
  obtain ⟨h1, h2⟩ := mem_doubleCosetFunctions_iff.1 hf
  rw [h1 c hc, h2 γ hγ]

def eqv (K Δ : Subgroup Γ) : DoubleCosetFunctions K Δ ≃ₗ[ℂ] (DoubleCosetQuotient₂ K Δ → ℂ) where
  toFun f d := f.1 d.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := ⟨fun x => φ (Quotient.mk _ x), mem_doubleCosetFunctions_iff.2
    ⟨fun a ha x => congrArg φ (Quotient.sound ⟨1, one_mem _, a, ha, by simp⟩),
      fun γ hγ x => congrArg φ (Quotient.sound ⟨γ, hγ, 1, one_mem _, by simp⟩)⟩⟩
  left_inv f := Subtype.ext (funext fun x => apply_eq_of_mem_AF_of_rel f.2 (Quotient.mk_out x))
  right_inv φ := funext fun d => by simp [Quotient.out_eq]

theorem hk_mem_AF (hF : HFn K F) : ∀ f ∈ DoubleCosetFunctions K Δ, hk K (rt Γ) F f ∈ DoubleCosetFunctions K Δ := by
  intro f hf
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hf
  refine Submodule.mem_inf.2 ⟨Hk.heckeOperator_mem_fixedVectors₃ hF h1, fun γ hγ x => ?_⟩
  have hS : ∀ δ ∉ Hk.sup hF, F δ.out = 0 := fun δ h => by
    by_contra h'; exact h ((Hk.mem_sup hF).2 h')
  rw [Hk.hk_apply_eq_sum_of_support_subset F _ hS, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun δ _ => ?_
  simp only [Pi.smul_apply]
  congr 1
  change f (γ * x * δ.out) = f (x * δ.out)
  rw [mul_assoc]; exact h2 γ hγ _

theorem tr_eq [Fintype (DoubleCosetQuotient₂ K Δ)] (hF : HFn K F) :
    LinearMap.trace ℂ (DoubleCosetFunctions K Δ) ((hk K (rt Γ) F).restrict (hk_mem_AF hF)) = ∑ d : DoubleCosetQuotient₂ K Δ,
      ((∑ δ ∈ Hk.sup hF, (if ∃ γ ∈ Δ, ∃ c ∈ K, d.out * δ.out = γ * d.out * c then F δ.out else 0) : ℤ) : ℂ) := by
  rw [← LinearMap.trace_conj' _ (eqv K Δ), LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (DoubleCosetQuotient₂ K Δ))]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [LinearMap.toMatrix_apply]
  simp only [Pi.basisFun_repr, Pi.basisFun_apply]
  have hS : ∀ δ ∉ Hk.sup hF, F δ.out = 0 := fun δ h => by
    by_contra h'; exact h ((Hk.mem_sup hF).2 h')
  have key : ∀ y, Quotient.mk (dc K Δ) (d.out * y) = d ↔ ∃ γ ∈ Δ, ∃ c ∈ K, d.out * y = γ * d.out * c :=
    fun y => ⟨fun h => Quotient.exact (h.trans (Quotient.out_eq d).symm),
      fun h => (Quotient.sound h).trans (Quotient.out_eq d)⟩
  change (hk K (rt Γ) F (fun x => (Pi.single d 1 : DoubleCosetQuotient₂ K Δ → ℂ) (Quotient.mk _ x))) d.out = _
  rw [Hk.hk_apply_eq_sum_of_support_subset F _ hS, Finset.sum_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  simp only [Pi.smul_apply]
  change F δ.out • (Pi.single d 1 : DoubleCosetQuotient₂ K Δ → ℂ) (Quotient.mk _ (d.out * δ.out)) = _
  rw [Pi.single_apply]
  by_cases hc : Quotient.mk (dc K Δ) (d.out * δ.out) = d
  · rw [if_pos hc, if_pos ((key _).1 hc)]; simp
  · rw [if_neg hc, if_neg (fun h => hc ((key _).2 h))]; simp
end Tc
open Tc in
theorem trCnt : TrCnt := by
  intro Γ _ K Δ F A j hF ⟨X, hX⟩ hfin jm cov free
  have h : TraceCountHypotheses K Δ F j := ⟨hF, hfin, jm, cov, free⟩
  have hA := A_fin h hX
  refine ⟨hA, ?_⟩
  have := Fintype.ofFinite A
  have : Finite (DoubleCosetQuotient₂ K Δ) := Finite.of_surjective (fun a : X => Quotient.mk (dc K Δ) (a : Γ)) (by
    intro d
    induction d using Quotient.inductionOn with
    | h x =>
      obtain ⟨γ, hγ, a, ha, b, hb, e⟩ := hX x
      exact ⟨⟨a, ha⟩, Quotient.sound ⟨γ⁻¹, inv_mem hγ, b⁻¹, inv_mem hb, by rw [e]; group⟩⟩)
  have := Fintype.ofFinite (DoubleCosetQuotient₂ K Δ)
  rw [trOn, dif_pos (hk_mem_AF hF), tr_eq hF, finsum_eq_sum_of_fintype]
  simp_rw [per_x h]
  rw [← Finset.sum_fiberwise Finset.univ (fun α => Quotient.mk (dc K Δ) (j α).1)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Int.cast_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext α
  simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, γ, hγ, c, hc, e, -⟩
    exact (Quotient.sound (s := dc K Δ) ⟨γ⁻¹, inv_mem hγ, c⁻¹, inv_mem hc, by rw [e]; group⟩).trans
      (Quotient.out_eq d)
  · intro hd
    obtain ⟨γ, hγ, c, hc, e⟩ := Quotient.exact ((Quotient.out_eq d).trans hd.symm)
    exact ⟨c⁻¹ * (j α).2 * c, γ, hγ, c, hc, e, rfl⟩
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
end
end
