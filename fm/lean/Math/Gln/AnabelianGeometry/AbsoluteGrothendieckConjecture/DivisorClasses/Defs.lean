import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Defs

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus)
noncomputable section

section Tate
variable (l : ℕ) [Fact l.Prime] (A : Type) [AddCommGroup A]
def VlS : AddSubgroup (ℚ_[l] →+ A) where
  carrier := {φ | ∃ r : ℝ, 0 < r ∧ ∀ x : ℚ_[l], ‖x‖ ≤ r → φ x = 0}
  zero_mem' := ⟨1, one_pos, fun _ _ => rfl⟩
  add_mem' := fun {a b} ⟨r, hr, ha⟩ ⟨s, hs, hb⟩ => ⟨min r s, lt_min hr hs, fun x hx => by
    rw [AddMonoidHom.add_apply, ha x (hx.trans (min_le_left _ _)), hb x (hx.trans (min_le_right _ _)), add_zero]⟩
  neg_mem' := fun {a} ⟨r, hr, ha⟩ => ⟨r, hr, fun x hx => by rw [AddMonoidHom.neg_apply, ha x hx, neg_zero]⟩
def RationalTateModule : Type := VlS l A
instance : AddCommGroup (RationalTateModule l A) := inferInstanceAs (AddCommGroup (VlS l A))
variable {l A}
def RationalTateModule.at (φ : RationalTateModule l A) (x : ℚ_[l]) : A := (φ : VlS l A).1 x
theorem RationalTateModule.ext {φ ψ : RationalTateModule l A} (h : ∀ x : ℚ_[l], φ.at x = ψ.at x) : φ = ψ := Subtype.ext (AddMonoidHom.ext h)
instance : SMul ℚ_[l] (RationalTateModule l A) := ⟨fun c φ => (⟨(φ : VlS l A).1.comp (AddMonoidHom.mulLeft c), by
  obtain ⟨r, hr, h⟩ := (φ : VlS l A).2
  refine ⟨r / (‖c‖ + 1), by positivity, fun x hx => h (c * x) ?_⟩
  rw [norm_mul]
  have h1 : 0 < ‖c‖ + 1 := by positivity
  rw [le_div_iff₀ h1] at hx
  nlinarith [norm_nonneg x, norm_nonneg c]⟩ : VlS l A)⟩
theorem RationalTateModule.smul_at (c : ℚ_[l]) (φ : RationalTateModule l A) (x : ℚ_[l]) : (c • φ).at x = φ.at (c * x) := rfl
theorem RationalTateModule.add_at (φ ψ : RationalTateModule l A) (x : ℚ_[l]) : (φ + ψ).at x = φ.at x + ψ.at x := rfl
theorem RationalTateModule.zero_at (x : ℚ_[l]) : (0 : RationalTateModule l A).at x = 0 := rfl
theorem RationalTateModule.at_add (φ : RationalTateModule l A) (x y : ℚ_[l]) : φ.at (x + y) = φ.at x + φ.at y := map_add (φ : VlS l A).1 x y
theorem RationalTateModule.at_zero (φ : RationalTateModule l A) : φ.at 0 = 0 := map_zero (φ : VlS l A).1
instance : Module ℚ_[l] (RationalTateModule l A) where
  one_smul φ := RationalTateModule.ext fun x => by rw [RationalTateModule.smul_at, one_mul]
  mul_smul a b φ := RationalTateModule.ext fun x => by rw [RationalTateModule.smul_at, RationalTateModule.smul_at, RationalTateModule.smul_at, mul_left_comm, mul_assoc]
  smul_zero _ := RationalTateModule.ext fun _ => rfl
  smul_add _ _ _ := RationalTateModule.ext fun _ => rfl
  add_smul a b φ := RationalTateModule.ext fun x => by rw [RationalTateModule.add_at, RationalTateModule.smul_at, RationalTateModule.smul_at, RationalTateModule.smul_at, add_mul, RationalTateModule.at_add]
  zero_smul φ := RationalTateModule.ext fun x => by rw [RationalTateModule.smul_at, zero_mul, RationalTateModule.at_zero, RationalTateModule.zero_at]
variable (l A)
def IntegralTateLattice : Set (RationalTateModule l A) := {φ | ∀ x : ℚ_[l], ‖x‖ ≤ 1 → φ.at x = 0}
variable {A} {B : Type} [AddCommGroup B]
def RationalTateModuleMap (f : A →+ B) : RationalTateModule l A →ₗ[ℚ_[l]] RationalTateModule l B where
  toFun φ := (⟨f.comp (φ : VlS l A).1, by
    obtain ⟨r, hr, h⟩ := (φ : VlS l A).2
    exact ⟨r, hr, fun x hx => by rw [AddMonoidHom.comp_apply, h x hx, map_zero]⟩⟩ : VlS l B)
  map_add' φ ψ := RationalTateModule.ext fun x => map_add f (φ.at x) (ψ.at x)
  map_smul' _ _ := RationalTateModule.ext fun _ => rfl
end Tate

structure Cv (k : Type) [Field k] where
  F : Type
  [i1 : Field F]
  [i2 : Algebra (RatFunc k) F]
  [i3 : FiniteDimensional (RatFunc k) F]
  [i4 : Algebra k F]
  [i5 : IsScalarTower k (RatFunc k) F]
attribute [instance] Cv.i1 Cv.i2 Cv.i3 Cv.i4 Cv.i5

section Pic
variable {k : Type} [Field k] {k' : Type} [Field k']
def IsDiv (X : Cv k) (f : X.F) (D : Dv k X.F) : Prop := f ≠ 0 ∧ ∀ V : Place k X.F, D V = ord V f
def DegreeZeroDivisors₂ (X : Cv k) : AddSubgroup (Dv k X.F) := (Finsupp.liftAddHom fun _ : Place k X.F => AddMonoidHom.id ℤ).ker
def PrincipalDivisors₂ (X : Cv k) : AddSubgroup (Dv k X.F) := AddSubgroup.closure {D | ∃ f : X.F, IsDiv X f D}
def J (X : Cv k) : Type := DegreeZeroDivisors₂ X ⧸ (PrincipalDivisors₂ X).addSubgroupOf (DegreeZeroDivisors₂ X)
instance (X : Cv k) : AddCommGroup (J X) := inferInstanceAs (AddCommGroup (DegreeZeroDivisors₂ X ⧸ (PrincipalDivisors₂ X).addSubgroupOf (DegreeZeroDivisors₂ X)))
def Rep {X : Cv k} (x : J X) (D : Dv k X.F) : Prop :=
  ∃ h : D ∈ DegreeZeroDivisors₂ X, x = (QuotientAddGroup.mk (⟨D, h⟩ : DegreeZeroDivisors₂ X) : DegreeZeroDivisors₂ X ⧸ (PrincipalDivisors₂ X).addSubgroupOf (DegreeZeroDivisors₂ X))
def Pull {X : Cv k} {Z : Cv k'} (a : X.F →+* Z.F) (E : Dv k X.F) (D : Dv k' Z.F) : Prop := ∀ W : Place k' Z.F,
  (∀ (V : Place k X.F) (t : X.F), W.1.comap a = V.1 → IsUnif V t → D W = ord W (a t) * E V) ∧
    ((∀ V : Place k X.F, W.1.comap a ≠ V.1) → D W = 0)
open Classical in
def Push {X Z : Cv k} (a : X.F →+* Z.F) (D : Dv k Z.F) (E : Dv k X.F) : Prop := ∀ V : Place k X.F,
  E V = D.sum fun (W : Place k Z.F) (n : ℤ) => if W.1.comap a = V.1 then n else 0
def IsPull {X : Cv k} {Z : Cv k'} (a : X.F →+* Z.F) (φ : J X →+ J Z) : Prop :=
  ∀ (x : J X) (E : Dv k X.F) (D : Dv k' Z.F), Rep x E → Pull a E D → Rep (φ x) D
def IsPush {X Z : Cv k} (a : X.F →+* Z.F) (φ : J Z →+ J X) : Prop :=
  ∀ (x : J Z) (D : Dv k Z.F) (E : Dv k X.F), Rep x D → Push a D E → Rep (φ x) E
open Classical in
def pull {X : Cv k} {Z : Cv k'} (a : X.F →+* Z.F) : J X →+ J Z :=
  if h : ∃ φ : J X →+ J Z, IsPull a φ then h.choose else 0
open Classical in
def push {X Z : Cv k} (a : X.F →+* Z.F) : J Z →+ J X := if h : ∃ φ : J Z →+ J X, IsPush a φ then h.choose else 0
inductive Cor : ∀ X Y : Cv k, (J X →+ J Y) → (J Y →+ J X) → Prop
  | emb {X Y : Cv k} (a : X.F →ₐ[k] Y.F) : Cor X Y (pull a.toRingHom) (push a.toRingHom)
  | swap {X Y : Cv k} {φ : J X →+ J Y} {ψ : J Y →+ J X} : Cor X Y φ ψ → Cor Y X ψ φ
  | zero {X Y : Cv k} : Cor X Y 0 0
  | sub {X Y : Cv k} {φ φ' : J X →+ J Y} {ψ ψ' : J Y →+ J X} : Cor X Y φ ψ → Cor X Y φ' ψ' → Cor X Y (φ - φ') (ψ - ψ')
  | comp {X Y Z : Cv k} {φ : J X →+ J Y} {ψ : J Y →+ J X} {φ' : J Y →+ J Z} {ψ' : J Z →+ J Y} :
      Cor X Y φ ψ → Cor Y Z φ' ψ' → Cor X Z (φ'.comp φ) (ψ.comp ψ')
def aJ {X : Cv k} (σ : RingAut X.F) : J X →+ J X := pull (X := X) (Z := X) (σ : X.F ≃+* X.F).toRingHom
def Semi {X : Cv k} {Y : Cv k'} (τ : k → k') (σ : X.F → Y.F) : Prop :=
  ∀ c : k, σ (algebraMap k X.F c) = algebraMap k' Y.F (τ c)
def Model (k₀ : Type) [Field k₀] [Algebra k₀ k] (Γ : Subgroup (k ≃ₐ[k₀] k)) (X : Cv k) (ρ : Γ →* RingAut X.F) : Prop :=
  IsOpen (Γ : Set (k ≃ₐ[k₀] k)) ∧ (∀ γ : Γ, Semi (X := X) (Y := X) (γ : k ≃ₐ[k₀] k) (ρ γ)) ∧
    ∀ z : X.F, IsOpen {γ : Γ | ρ γ z = z}
def Tor (X : Cv k) (n : ℕ) : Set (J X) := {x | n • x = 0}
def DivisorClassCondition (p : ℕ) (X : Cv k) (x : J X) : Prop := ∃ (E : Dv k X.F) (f : X.F), Rep x E ∧
  KaehlerDifferential.D k X.F f ≠ 0 ∧ ∀ (V : Place k X.F) (t h : X.F), IsUnif V t →
    KaehlerDifferential.D k X.F f = h • KaehlerDifferential.D k X.F t → -(p : ℤ) * E V ≤ ord V h
structure RankOneReductionValuation (X : Cv k) (Y : Cv k') where
  O : ValuationSubring X.F
  r : O →+* Y.F
  onto : Function.Surjective r
  cst : ∀ (c : k) (h : algebraMap k X.F c ∈ O), ∃ d : k', r ⟨_, h⟩ = algebraMap k' Y.F d
  cst' : ∀ d : k', ∃ (c : k) (h : algebraMap k X.F c ∈ O), r ⟨_, h⟩ = algebraMap k' Y.F d
  rk1 : ∀ c d : k, c ≠ 0 → algebraMap k X.F c ∈ O.nonunits → ∃ n : ℕ, algebraMap k X.F (c ^ n * d) ∈ O
def RankOneReductionValuation.Good {X : Cv k} {Y : Cv k'} (_ : RankOneReductionValuation X Y) : Prop := ∃ g : ℕ, IsRiemannGenus k X.F g ∧ IsRiemannGenus k' Y.F g
def RankOneReductionValuation.Reg {X : Cv k} {Y : Cv k'} (R : RankOneReductionValuation X Y) : Prop :=
  (∃ h : algebraMap (RatFunc k) X.F RatFunc.X ∈ R.O, R.r ⟨_, h⟩ = algebraMap (RatFunc k') Y.F RatFunc.X) ∧
    Module.finrank (RatFunc k') Y.F = Module.finrank (RatFunc k) X.F
def RankOneReductionValuation.Nrm {q : ℕ} [Fact q.Prime] {X : Cv k} {Y : Cv k'} (R : RankOneReductionValuation X Y) (j : k →+* AbsoluteGrothendieck.L0.Qb q) : Prop :=
  ∀ c : k, algebraMap k X.F c ∈ R.O ↔ ‖j c‖ ≤ 1
def RankOneReductionValuation.Eqv {X : Cv k} {Y : Cv k'} (R : RankOneReductionValuation X Y) (σ : RingAut X.F) (σ' : RingAut Y.F) : Prop :=
  (∀ f : X.F, σ f ∈ R.O ↔ f ∈ R.O) ∧ ∀ (f : R.O) (h : σ f ∈ R.O), R.r ⟨σ f, h⟩ = σ' (R.r f)
def RankOneReductionValuation.ReductionLiesOver {k₁ k₁' : Type} [Field k₁] [Field k₁'] {X : Cv k} {Y : Cv k'} {X₁ : Cv k₁} {Y₁ : Cv k₁'} (R : RankOneReductionValuation X Y)
    (R' : RankOneReductionValuation X₁ Y₁) (a : X.F →+* X₁.F) (b : Y.F →+* Y₁.F) : Prop :=
  (∀ f : X.F, a f ∈ R'.O ↔ f ∈ R.O) ∧ ∀ (f : R.O) (h : a f ∈ R'.O), R'.r ⟨a f, h⟩ = b (R.r f)
def IsRegularExactDifferential (X : Cv k) (f : X.F) : Prop := ∀ (V : Place k X.F) (t h : X.F), IsUnif V t →
  KaehlerDifferential.D k X.F f = h • KaehlerDifferential.D k X.F t → h ∈ V.1
def Dec {q : ℕ} [Fact q.Prime] (j : k →+* AbsoluteGrothendieck.L0.Qb q) (τ : k → k) : Prop := ∀ c : k, ‖j (τ c)‖ = ‖j c‖
def RankOneReductionValuation.Red {X : Cv k} {Y : Cv k'} (R : RankOneReductionValuation X Y) (red : Place k X.F → Place k' Y.F) : Prop :=
  ∀ (f : R.O) (D : Dv k X.F), R.r f ≠ 0 → IsDiv X (f : X.F) D → IsDiv Y (R.r f) (Finsupp.mapDomain red D)
def IsReductionOfDivisorClasses {X : Cv k} {Y : Cv k'} (red : Place k X.F → Place k' Y.F) (ρ : J X →+ J Y) : Prop :=
  ∀ (x : J X) (D : Dv k X.F), Rep x D → Rep (ρ x) (Finsupp.mapDomain red D)
end Pic

end
end AbsoluteGrothendieck.CurvePicardCorrespondences
