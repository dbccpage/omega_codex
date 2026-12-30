import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
structure HyperbolicMarkedExtension (p : ℕ) [Fact p.Prime] (g n : ℕ) where
  (B F E : Type)
  [b1 : Group B] [b2 : TopologicalSpace B] [b3 : Pf B] [f1 : Group F] [f2 : TopologicalSpace F] [f3 : Pf F] [e1 : Group E] [e2 : TopologicalSpace E] [e3 : Pf E]
  χ : B →* ℤ_[p]ˣ
  M : Mx χ g n F E
  hy : 2 < 2 * g + n
  ct : Continuous χ
attribute [instance] HyperbolicMarkedExtension.b1 HyperbolicMarkedExtension.b2 HyperbolicMarkedExtension.b3 HyperbolicMarkedExtension.f1 HyperbolicMarkedExtension.f2 HyperbolicMarkedExtension.f3 HyperbolicMarkedExtension.e1 HyperbolicMarkedExtension.e2 HyperbolicMarkedExtension.e3
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} (X : HyperbolicMarkedExtension p g n)
structure Up where
  (P E : Type)
  [p1 : Group P] [p2 : TopologicalSpace P] [p3 : Pf P] [e1 : Group E] [e2 : TopologicalSpace E] [e3 : Pf E]
  A : AddedCusp X.M (MonoidHom.id X.E) P E
attribute [instance] Up.p1 Up.p2 Up.p3 Up.e1 Up.e2 Up.e3
abbrev Up.fo {X : HyperbolicMarkedExtension p g n} (U : Up X) : HyperbolicMarkedExtension p g (n + 1) :=
  { B := X.E, F := U.P, E := U.E, χ := _, M := U.A.N, hy := X.hy.trans (by omega), ct := X.ct.comp X.M.π.continuous }
inductive MovingCuspTower : ∀ r, HyperbolicMarkedExtension p g (n + r) → Type 1
  | base : MovingCuspTower 0 X
  | up {r : ℕ} {Y : HyperbolicMarkedExtension p g (n + r)} (t : MovingCuspTower r Y) (U : Up Y) : MovingCuspTower (r + 1) U.fo
def MovingCuspTower.pj {X : HyperbolicMarkedExtension p g n} : ∀ {r : ℕ} {Y : HyperbolicMarkedExtension p g (n + r)}, MovingCuspTower X r Y → Fin (r + 1) → Y.E →ₜ* X.E
  | _, _, .base => fun _ => .id _
  | _, _, .up t U => Fin.snoc (α := fun _ => U.E →ₜ* X.E) (fun i => (t.pj i).comp U.A.N.π) ((t.pj (Fin.last _)).comp U.A.f)
def HyperbolicMarkedExtension.HasInfiniteOrderExponent : Prop := ∃ x, ¬ IsOfFinOrder (X.χ x)
def HyperbolicMarkedExtension.ConjugateByFibre {A : Type} (α β : A → X.E) : Prop := ∃ q, ∀ a, α a = X.M.j q * β a * (X.M.j q)⁻¹
def IsTrivialOrCuspidal {F : Type} [Group F] [TopologicalSpace F] (S : CuspidalExtension.ProPSurfaceGroup p g n F) (q : F) : Prop := q = 1 ∨ ∃ i t, IsConj (S.c i t) q
variable (D : Subgroup X.E)
def HyperbolicMarkedExtension.IsGeometricSubgroup : Prop := D.Normal ∧ IsClosed (D : Set X.E) ∧ (∀ q, X.M.j q ∈ D) ∧ ∀ d ∈ D, X.χ (X.M.π d) = 1
def HyperbolicMarkedExtension.HasFinitelyGeneratedFibreAction : Prop := ∃ Y : Finset X.E, (Y : Set X.E) ⊆ D ∧ D ≤ (Subgroup.closure Y ⊔ D ⊓ Subgroup.centralizer (Set.range X.M.j)).topologicalClosure
def HyperbolicMarkedExtension.FiniteOrbitTrivialOrCuspidal : Prop := ∀ (q : X.F) (H : Subgroup X.E), H.relIndex D ≠ 0 → (∀ d ∈ H, X.ConjugateByFibre (fun _ : Unit => d * X.M.j q * d⁻¹) fun _ => X.M.j q) → IsTrivialOrCuspidal X.M.S q
def HyperbolicMarkedExtension.Fr : Prop := X.HasInfiniteOrderExponent ∧ X.IsGeometricSubgroup D ∧ X.HasFinitelyGeneratedFibreAction D ∧ X.FiniteOrbitTrivialOrCuspidal D
def HyperbolicMarkedExtension.IsZariskiDenseInSymplectic : Prop := ∃ l : Fin g ⊕ Fin g → X.F →ₜ* Multiplicative ℤ_[p], (∀ k i, (l k (Sum.elim X.M.S.a X.M.S.b i)).toAdd = if i = k then 1 else 0) ∧
  ∀ f : MvPolynomial ((Fin g ⊕ Fin g) × (Fin g ⊕ Fin g)) ℚ_[p],
    (∀ e ∈ D, ∀ c : X.F → X.F, (∀ x, X.M.j (c x) = e * X.M.j x * e⁻¹) → f.eval (fun x => ((l x.2 (c (Sum.elim X.M.S.a X.M.S.b x.1))).toAdd : ℚ_[p])) = 0) →
    ∀ A ∈ Matrix.symplecticGroup (Fin g) ℚ_[p], f.eval (fun x => A x.1 x.2) = 0
def HyperbolicMarkedExtension.EveryTowerExtends : Prop := ∀ r Y, MovingCuspTower X r Y → Nonempty (Up Y)
end
def FrameExtendsToAllLevels : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (D : Subgroup X.E), X.Fr D →
  X.EveryTowerExtends ∧ ∀ r Y (t : MovingCuspTower X r Y), Y.Fr (D.comap (t.pj 0).toMonoidHom)
def TowersUniqueAndSymmetric : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (r : ℕ) (Y Y' : HyperbolicMarkedExtension p g (n + r)) (t : MovingCuspTower X r Y) (t' : MovingCuspTower X r Y') (σ : Equiv.Perm (Fin (r + 1))),
  X.HasInfiniteOrderExponent → Nonempty (Up Y) → ∃ Θ : Y.E ≃ₜ* Y'.E, (∀ i, X.ConjugateByFibre (t'.pj (σ i) ∘ Θ) (t.pj i)) ∧
    ∀ Θ' : Y.E →ₜ* Y'.E, (∀ i, X.ConjugateByFibre (t'.pj (σ i) ∘ Θ') (t.pj i)) → ∃ y, X.M.π (t'.pj 0 y) = 1 ∧ ∀ e, Θ' e = y * Θ e * y⁻¹
def DenseActionFiniteOrbitClasses : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (X : HyperbolicMarkedExtension p g 0) (D : Subgroup X.E), p ≠ 2 → X.HasInfiniteOrderExponent → X.IsGeometricSubgroup D → X.IsZariskiDenseInSymplectic D → X.FiniteOrbitTrivialOrCuspidal D
def ForAllUnramifiedExtensions (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (g n : ℕ) (T : ∀ X : HyperbolicMarkedExtension p g n, Subgroup X.E → Prop) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (A : Finset Ω) (R : Subalgebra K Ω)
    (X : HyperbolicMarkedExtension p g n) (ρ : X.B ≃ₜ* (Ω ≃ₐ[L] Ω)), L = IntermediateField.adjoin K A → R = Algebra.adjoin K A → (∀ x, X.χ x = cy p L Ω (ρ x)) →
    (∀ m : Ideal (integralClosure R Ω), m.IsMaximal → ∀ x, (∀ y z : integralClosure R Ω, z.1 = ρ x y → z - y ∈ m) → ∃ e, X.M.π e = x ∧ ∀ q, Commute e (X.M.j q)) →
    T X (((Ge L).comap ρ.toMulEquiv.toMonoidHom).comap X.M.π.toMonoidHom)
def GeometricPartFinitelyGenerated : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (g n : ℕ), (p : K) ≠ 0 → ForAllUnramifiedExtensions p K g n fun X D => X.IsGeometricSubgroup D ∧ X.HasFinitelyGeneratedFibreAction D
def TowersExtendOverAnyField : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (g : ℕ), p ≠ 2 → (p : K) ≠ 0 → ForAllUnramifiedExtensions p K g 0 fun X D => X.HasInfiniteOrderExponent → X.IsZariskiDenseInSymplectic D → X.EveryTowerExtends
def X3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (X : HyperbolicMarkedExtension p g 0), X.HasInfiniteOrderExponent → Nonempty (Up X) → X.EveryTowerExtends
def DenseExampleOverPadics : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ), p ≠ 2 → 2 ≤ g → ¬ ForAllUnramifiedExtensions p ℚ_[p] g 0 fun X D => X.HasInfiniteOrderExponent → ¬ X.IsZariskiDenseInSymplectic D
theorem CK_of_EXT_of_DEN_of_FG (h1 : FrameExtendsToAllLevels) (h2 : DenseActionFiniteOrbitClasses) (h3 : GeometricPartFinitelyGenerated) : TowersExtendOverAnyField := fun p _ K _ g hp hK Ω _ _ _ L _ A R X ρ a b c d i e =>
  have h := h3 p K g 0 hK Ω L A R X ρ a b c d
  (h1 p g 0 X _ ⟨i, h.1, h.2, h2 p g X _ hp i h.1 e⟩).1
end ProPGrothendieck.MarkedExtensions₂
