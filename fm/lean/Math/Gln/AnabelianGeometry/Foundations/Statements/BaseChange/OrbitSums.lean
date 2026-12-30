import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.LocalNorms
noncomputable section
open Classical MulAction Polynomial
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics
section
variable (Γ : Type) {X Om : Type} [Group Γ] [MulAction Γ X] [Field Om]
def gs (f : X → Om) : Om := ∑ᶠ o : orbitRel.Quotient Γ X, f o.out / (Nat.card (stabilizer Γ o.out) : Om)
def IsInvariantFinitelyManyOrbits (f : X → Om) : Prop := (∀ (γ : Γ) x, f (γ • x) = f x) ∧ ∃ T : Finset X, ∀ x, f x ≠ 0 → ∃ γ : Γ, γ • x ∈ T
def IsInvariantFiniteStabilizers (f : X → Om) : Prop := IsInvariantFinitelyManyOrbits Γ f ∧ ∀ x, f x ≠ 0 → Finite (stabilizer Γ x)
variable {Γ}
def os (U : Subgroup Γ) (f : X → Om) : Om := ∑ᶠ o : orbitRel.Quotient Γ X, f o.out * ((orbit U o.out).ncard : Om)
def HasFiniteOrbitSupport (U : Subgroup Γ) (f : X → Om) : Prop := IsInvariantFinitelyManyOrbits Γ f ∧ ∀ x, f x ≠ 0 → stabilizer Γ x ≤ U ∧ (orbit U x).Finite
end
def OrbitSumFubini : Prop := ∀ (Γ X Y Om : Type) [Group Γ] [MulAction Γ X] [MulAction Γ Y] [Field Om] [CharZero Om] (p : X → Y) (f : X → Om), (∀ (γ : Γ) x, p (γ • x) = γ • p x) → IsInvariantFiniteStabilizers Γ f →
  (∀ y, IsInvariantFiniteStabilizers (stabilizer Γ y) ({x | p x = y}.indicator f)) ∧ gs Γ f = (∑ᶠ o : orbitRel.Quotient Γ Y, gs (stabilizer Γ o.out) ({x | p x = o.out}.indicator f)) ∧
  (Finite Γ → gs Γ f = (∑ᶠ x, f x) / (Nat.card Γ : Om))
def OrbitVolumeFormula : Prop := ∀ (A X Om : Type) [CommGroup A] [MulAction A X] [Field Om] [CharZero Om] (U Γ : Subgroup A) (dg : A →* Multiplicative ℤ) (dX : X → ℤ) (a : A) (f : X → Om),
  HasFiniteOrbitSupport U f → (∀ c x, f x ≠ 0 → dX (c • x) = dX x + (dg c).toAdd) → 1 ≤ (dg a).toAdd → U ⊔ Γ ≤ dg.ker → Finite ↥(U ⊓ Γ) → (U ⊔ Γ ⊔ Subgroup.zpowers a).index ≠ 0 →
  (∀ d, IsInvariantFiniteStabilizers Γ ({x | dX x = d}.indicator f)) ∧ ∑ d ∈ Finset.Ico 0 (dg a).toAdd, gs Γ ({x | dX x = d}.indicator f) =
    ((U ⊔ Γ ⊔ Subgroup.zpowers a).index : Om) / (Nat.card ↥(U ⊓ Γ) : Om) * os U f
def RestrictedProductOrbitSum : Prop := ∀ (I Om : Type) [Field Om] (Z X : I → Type) [∀ i, CommGroup (Z i)] [∀ i, MulAction (Z i) (X i)] (U : ∀ i, Subgroup (Z i)) (x₀ : ∀ i, X i) (f : ∀ i, X i → Om)
  (T : Finset I) (A : Subgroup (∀ i, Z i)), (∀ i, HasFiniteOrbitSupport (U i) (f i)) → (∀ i ∉ T, U i ≤ stabilizer _ (x₀ i) ∧ f i = (orbit (Z i) (x₀ i)).indicator 1) →
  (∀ a, a ∈ A ↔ {i | a i ∉ U i}.Finite) → let F := {x : ∀ i, X i | {i | x i ≠ x₀ i}.Finite}.indicator fun x => ∏ᶠ i, f i (x i)
  HasFiniteOrbitSupport ((Subgroup.pi Set.univ U).subgroupOf A) F ∧ os ((Subgroup.pi Set.univ U).subgroupOf A) F = ∏ i ∈ T, os (U i) (f i)
def OrbitSumFreeComplement : Prop := ∀ (Z X D Om : Type) [CommGroup Z] [MulAction Z X] [CommGroup D] [Field Om] (q : Z →* D) (v : X → D) (f : X → Om), Function.Surjective q → HasFiniteOrbitSupport q.ker f →
  (∀ c x, v (c • x) = q c * v x) → {x | v x = 1 ∧ f x ≠ 0}.Finite ∧ os q.ker f = ∑ᶠ (x) (_ : v x = 1), f x
def EigenvalueFamilyIndependence : Prop := ∀ (I J R Om : Type) [Fintype R] [Nonempty J] [Field Om] (la : R → I → J → Om) (c : R → Om) (r₀ : R), (∀ (T : Finset I) (j : I → J), ∑ r, c r * ∏ i ∈ T, la r i (j i) = 0) →
  ∑ r ∈ Finset.univ.filter fun r => {i | la r i ≠ la r₀ i}.Finite, c r = 0
def KernelOperatorTraceFormula : Prop := ∀ (X Om : Type) [Field Om] (κ : X → X → Om) (W : Submodule Om (X → Om)) (T : Finset X) (R : W →ₗ[Om] W), (∀ x, (Function.support (κ x)).Finite) →
  (∀ φ ∈ W, ∀ x ∉ T, φ x = 0) → (∀ φ : X → Om, (fun x => ∑ᶠ y, κ x y * φ y) ∈ W) → (∀ φ x, (R φ).1 x = ∑ᶠ y, κ x y * φ.1 y) →
  (∀ x ∉ T, κ x x = 0) ∧ ∑ x ∈ T, κ x x = LinearMap.trace Om W R
def RelationKillingKernelSpan : Prop := ∀ (X Y I Om : Type) [Fintype X] [Fintype Y] [Fintype I] [Field Om] (a : I → X → Om) (b : I → Y → Om) (D : X → Y → Om),
  (∀ (la : X → Om) y, (∀ i, ∑ x, la x * a i x = 0) → ∑ x, la x * D x y = 0) → (∀ (la : Y → Om) x, (∀ i, ∑ y, la y * b i y = 0) → ∑ y, la y * D x y = 0) →
  ∃ c : I → I → Om, ∀ x y, D x y = ∑ i, ∑ i', c i i' * a i x * b i' y
def IsHermiteNormalForm₂ {k : Type} [Field k] {r : ℕ} (H : Matrix (Fin r) (Fin r) k[X]) : Prop := ∀ i, (H i i).Monic ∧ ∀ j, (j < i → H i j = 0) ∧ (i < j → (H i j).degree < (H i i).degree)
def HermiteNormalForm : Prop := ∀ (k : Type) [Field k] (r : ℕ) (L : Submodule k[X] (Fin r → k[X])), (Module.Finite k ((Fin r → k[X]) ⧸ L) → ∃! H, IsHermiteNormalForm₂ H ∧ LinearMap.range (Matrix.toLin' H) = L) ∧
  ∀ H : Matrix (Fin r) (Fin r) k[X], H.det ≠ 0 → LinearMap.range (Matrix.toLin' H) = L → Module.Finite k ((Fin r → k[X]) ⧸ L) ∧ Module.finrank k ((Fin r → k[X]) ⧸ L) = H.det.natDegree
def SubspaceSumOverFiniteField : Prop := ∀ (k V : Type) [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V] [Nontrivial V],
  -∑ᶠ W : Submodule k V, (-1 : ℤ) ^ Module.finrank k (V ⧸ W) * (Nat.card k : ℤ) ^ (Module.finrank k (V ⧸ W)).choose 2 * Module.finrank k (V ⧸ W) =
    ∏ i ∈ Finset.Ico 1 (Module.finrank k V), (1 - (Nat.card k : ℤ) ^ i)
open Lo in
def MoebiusInversionSemilinear := All fun K _ O π _ _ _ k => ∀ (si : K ≃+* K) (φ : (Fin k → K) ≃+ (Fin k → K)), (∀ x, si x ∈ O ↔ x ∈ O) → (∀ c x, φ (c • x) = si c • φ x) →
  (∀ L : Lat O φ, (∃ x ∈ L.1, φ.symm x ∉ L.1) → {L' | mu O π φ L' L ≠ 0}.Finite ∧ {L' | mu O π φ L L' ≠ 0}.Finite ∧ ∑ᶠ L', mu O π φ L' L = 0 ∧ ∑ᶠ L', mu O π φ L L' = 0) ∧
  ∀ (L' M : Lat O φ) (N : ℕ), L'.1 ≤ M.1 → (∀ x ∈ M.1, φ^[N] x ∈ L'.1) → ∑ᶠ (L : Lat O φ) (_ : L.1 ≤ M.1), mu O π φ L' L = if L' = M then 1 else 0
end PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics
