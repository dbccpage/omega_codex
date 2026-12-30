import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.BoundedFunctionsLattice

noncomputable section
namespace PadicSections
namespace G
namespace Kal
open Matrix Polynomial
variable {l : ℕ} [Fact l.Prime] {g : ℕ}
abbrev J (g : ℕ) : Type := Fin g × Bool
abbrev T0 (l : ℕ) [Fact l.Prime] (g : ℕ) : Type := J g → ℤ_[l]
def dd (t : Tor l (T0 l g)) (i : J g) : Kb l := t.1 (Pi.single i 1) - 1
def ct (t : Tor l (T0 l g)) (i : J g) : Kb l := if i.2 then -dd t (i.1, false) else dd t (i.1, true)
def tw {ι : Type} [Fintype ι] (R : Matrix ι ι ℤ_[l]) (t : Tor l (ι → ℤ_[l])) : Tor l (ι → ℤ_[l]) := pb (Matrix.mulVecLin R).toAddMonoidHom 1 t
def RootsHaveWeilWeight (P : (Kb l)[X]) (p : ℕ) (w : ℤ) : Prop := ∀ x, P.IsRoot x → IsWeilNumberOfWeight x p w
structure FoxMatrixLiftData (l : ℕ) [Fact l.Prime] (g : ℕ) (G G₀ : Type) [Group G] [TopologicalSpace G] [Group G₀] [TopologicalSpace G₀] where
  π : G →* G₀
  Fr : G₀ → ℕ → Prop
  ρ : G →* Matrix (J g) (J g) ℤ_[l]
  a : G → Tor l (T0 l g) → Matrix (J g) (J g) (Kb l)
  v : G → Tor l (T0 l g) → Kb l
  cπ : Continuous π
  oπ : IsOpen (π.range : Set G₀)
  qp : CharactersDeterminedByWeight l Fr
  cρ : Continuous ρ
  bd : ∀ γ, (∀ i j, Bd ⊥ 1 fun t => a γ t i j) ∧ Bd ⊥ 1 (v γ)
  ca : ∀ t, Continuous fun γ => a γ t
  mul : ∀ γ δ t, a (γ * δ) t = a γ t * a δ (tw (ρ γ) t)
  one : ∀ t, a 1 t = 1
  at1 : ∀ γ, a γ 1 = (ρ γ).map (algebraMap ℤ_[l] (Kb l))
  hc : ∀ γ t, a γ t *ᵥ ct (tw (ρ γ) t) = v γ t • ct t
  hd : ∀ γ t, dd t ᵥ* a γ t = dd (tw (ρ γ) t)
  ker : ∀ γ, π γ = 1 → ρ γ = 1 ∧ ∀ t, ∃ w, a γ t = 1 + vecMulVec (ct t) w
  w1 : ∀ γ p, Fr (π γ) p → IsWeilNumberOfWeight (v γ 1) p 2 ∧ (ρ γ).det ^ 2 = (p : ℤ_[l]) ^ (2 * g) ∧ RootsHaveWeilWeight (a γ 1).charpoly p 1 ∧ ∃ n : ℤ, (ρ γ).trace = n
  wt : ∀ γ p (j : ℕ) t, Fr (π γ) p → 1 ≤ j → t ≠ 1 → tw (ρ (γ ^ j)) t = t →
    ∃ P : (Kb l)[X], (a (γ ^ j) t).charpoly = (X - C (v (γ ^ j) t)) * (X - 1) * P ∧ RootsHaveWeilWeight P p j
variable {G G₀ : Type} [Group G] [TopologicalSpace G] [Group G₀] [TopologicalSpace G₀] {ι : Type} [Fintype ι] [DecidableEq ι]
def IsStableCosetProjection (D : FoxMatrixLiftData l g G G₀) (H : Subgroup G) (r : H →* Matrix ι ι ℤ_[l]) (φ : T0 l g →+ (ι → ℤ_[l])) (ψ : Tor l (T0 l g)) : Prop :=
  IsOpen (H : Set G) ∧ Continuous r ∧ (∀ γ : H, D.ρ γ = 1 → r γ = 1) ∧ (∀ (γ : H) b, φ (D.ρ γ *ᵥ b) = r γ *ᵥ φ b) ∧
    (∀ γ : H, tw (D.ρ γ) ψ = ψ) ∧ ∀ (γ : H) p, D.Fr (D.π γ) p → RootsHaveWeilWeight ((r γ).map (algebraMap ℤ_[l] (Kb l))).charpoly p 1
def FoxMatrixSubmoduleCondition (D : FoxMatrixLiftData l g G G₀) (H : Subgroup G) (r : H →* Matrix ι ι ℤ_[l]) (φ : T0 l g →+ (ι → ℤ_[l])) (ψ : Tor l (T0 l g))
    (S : Submodule (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])) (J g → BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]))) : Prop :=
  (∀ f m, f ≠ 0 → f • m ∈ S → m ∈ S) ∧ (∀ m, (∀ i s, (m i).1 s = ct (pb φ ψ s) i) → m ∈ S) ∧
    ∀ (γ : H), ∀ m ∈ S, ∀ m', (∀ s, (fun i => (m' i).1 s) = D.a γ (pb φ ψ s) *ᵥ fun i => (m i).1 (tw (r γ) s)) → m' ∈ S
def IsInDotProductKernel (φ : T0 l g →+ (ι → ℤ_[l])) (ψ : Tor l (T0 l g)) (m : J g → BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])) : Prop :=
  ∀ s, dd (pb φ ψ s) ⬝ᵥ (fun i => (m i).1 s) = 0
def SatisfiesMinorRelations {R I : Type} [CommRing R] [DecidableEq I] {n : ℕ} (σ : (Fin n → I) → R) (c : I → R) : Prop :=
  (∀ K (s : Equiv.Perm (Fin n)), σ (K ∘ s) = Equiv.Perm.sign s • σ K) ∧
  (∀ K K', σ K ^ (n - 1) * σ K' = det (of fun i j => σ (Function.update K j (K' i)))) ∧
  ∀ K i, σ K * c i = ∑ j, c (K j) * σ (Function.update K j i)
def PrimitiveMinorVectorCocycle (D : FoxMatrixLiftData l g G G₀) (H : Subgroup G) (r : H →* Matrix ι ι ℤ_[l]) (φ : T0 l g →+ (ι → ℤ_[l])) (ψ : Tor l (T0 l g)) {n : ℕ}
    (σ : (Fin n → J g) → BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])) (u : H → (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]))ˣ) : Prop :=
  (∀ s, SatisfiesMinorRelations (fun K => (σ K).1 s) (ct (pb φ ψ s))) ∧ (∀ γ : H, D.π γ = 1 → u γ = 1) ∧
  ∀ (γ : H) s K, ∑ K' : Fin n → J g, (∏ i, D.a γ (pb φ ψ s) (K i) (K' i)) * (σ K').1 (tw (r γ) s) =
    (u γ).1.1 s * D.v γ (pb φ ψ s) * (σ K).1 s
def InvariantQuotientAuxiliary : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (ι : Type) [Fintype ι] [DecidableEq ι]
    H r (φ : T0 l g →+ (ι → ℤ_[l])) ψ, IsStableCosetProjection D H r φ ψ → (∃ s, pb φ ψ s ≠ 1) → ∀ S, FoxMatrixSubmoduleCondition D H r φ ψ S → ∀ n, Module.finrank (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])) S = n →
  ∃ (σ : (Fin n → J g) → _) (u : _), σ ≠ 0 ∧ IsSparseTorsionSet 2 {s | ∀ K, (σ K).1 s = 0} ∧ PrimitiveMinorVectorCocycle D H r φ ψ σ u ∧ ∀ K j, (fun i => σ (Function.update K j i)) ∈ S
def CocycleMeetsSumRulePremises : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (ι : Type) [Fintype ι] [DecidableEq ι]
    H r (φ : T0 l g →+ (ι → ℤ_[l])) ψ, IsStableCosetProjection D H r φ ψ → ∀ n (σ : (Fin n → J g) → _) u, σ ≠ 0 → (∃ s, pb φ ψ s ≠ 1) → PrimitiveMinorVectorCocycle D H r φ ψ σ u →
  (∀ γ δ s, (u (γ * δ)).1.1 s = (u γ).1.1 s * (u δ).1.1 (tw (r γ) s)) ∧ ∀ s, (Continuous fun γ => (u γ).1.1 s) ∧
    ∃ L : IntermediateField ℚ_[l] (Kb l), FiniteDimensional ℚ_[l] L ∧ ∀ γ, (u γ).1.1 s ∈ L
def EigenvalueOnForms : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι I : Type) [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] (p : ℕ), 2 ≤ p →
  ∀ (w w' : ℤ) (R : Matrix ι ι ℤ_[l]) (A : Matrix I I (Kb l)) (k : ℕ) (F : ((ι → ℤ_[l]) →+ ℤ_[l]) → I → Kb l) (N : Submodule (Kb l) (I → Kb l))
    (x : Kb l), RootsHaveWeilWeight (R.map (algebraMap ℤ_[l] (Kb l))).charpoly p w → (∀ y ∈ N, A *ᵥ y ∈ N) → (∀ y ∈ N, ∀ z : Kb l, y ≠ 0 → A *ᵥ y = z • y → IsWeilNumberOfWeight z p w') →
    F ≠ 0 → (∀ e, F e ∈ N) → (∀ i, (fun e => F e i) ∈ Submodule.span (Kb l) {E | ∃ a : Fin k → ι → ℤ_[l], E = fun e => ∏ j, algebraMap ℤ_[l] _ (e (a j))}) →
    (∀ e, A *ᵥ F (e.comp (Matrix.mulVecLin R).toAddMonoidHom) = x • F e) → IsWeilNumberOfWeight x p (k * w + w')
def WeightOrderFormula : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (ι : Type) [Fintype ι] [DecidableEq ι]
    H r (φ : T0 l g →+ (ι → ℤ_[l])) ψ, IsStableCosetProjection D H r φ ψ → ∀ n (σ : (Fin n → J g) → _) u, PrimitiveMinorVectorCocycle D H r φ ψ σ u → (∀ K j, IsInDotProductKernel φ ψ fun i => σ (Function.update K j i)) →
  ∀ s k, (∀ K, VanishesToOrderAt (σ K).1 s k) → (∃ K, ¬ VanishesToOrderAt (σ K).1 s (k + 1)) → ∀ (γ : H) p (j : ℕ), D.Fr (D.π γ) p → 1 ≤ j → tw (r (γ ^ j)) s = s →
    IsWeilNumberOfWeight ((u (γ ^ j)).1.1 s) p (j * ((n : ℤ) - 1 + k - if pb φ ψ s = 1 then 1 else 0))
def LinearFamiliesDecomposableVectors : Prop := ∀ (K : Type) [Field K] [CharZero K] (g n : ℕ), 3 ≤ g → 1 ≤ n → ∀ (E : Type) [AddCommGroup E] [Module K E] (q : E →ₗ[K] (J g → K)),
  2 * g ≤ Module.finrank K (LinearMap.range q) + 1 → ∀ σ : E → (Fin n → J g) → K,
    (∀ e, SatisfiesMinorRelations (σ e) (fun i => if i.2 then -q e (i.1, false) else q e (i.1, true)) ∧ ∀ I j, q e ⬝ᵥ (fun i => σ e (Function.update I j i)) = 0) →
    ((∀ e e', σ e = σ e') → σ = 0) ∧ (IsLinearMap K σ → σ ≠ 0 → (Function.Surjective q → n = 1 ∨ n + 1 = 2 * g) ∧
      (n = 2 → ∀ e, (∀ e', ∑ i : Fin g, (q e (i, true) * q e' (i, false) - q e (i, false) * q e' (i, true)) = 0) → σ e = 0))
def StableLineOverOriginProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (ι : Type) [Fintype ι] [DecidableEq ι]
    H r (φ : T0 l g →+ (ι → ℤ_[l])) ψ, IsStableCosetProjection D H r φ ψ → Function.Injective φ → ∀ S, FoxMatrixSubmoduleCondition D H r φ ψ S → (∀ m ∈ S, IsInDotProductKernel φ ψ m) →
  Module.finrank (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])) S = 1 ∨ ∀ m, IsInDotProductKernel φ ψ m → m ∈ S
def NoStableLineOverHyperplane : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (ι : Type) [Fintype ι] [DecidableEq ι]
    H r (φ : T0 l g →+ (ι → ℤ_[l])) ψ, IsStableCosetProjection D H r φ ψ → ψ = 1 → Function.Surjective φ → Fintype.card ι + 1 = 2 * g → ∀ S, FoxMatrixSubmoduleCondition D H r φ ψ S → (∀ m ∈ S, IsInDotProductKernel φ ψ m) →
  Module.finrank (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])) S ≠ 2
def InvariantQuotientProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (H : Subgroup G), IsOpen (H : Set G) → ∀ S, FoxMatrixSubmoduleCondition D H (D.ρ.comp H.subtype) (AddMonoidHom.id _) 1 S →
  (∀ m ∈ S, IsInDotProductKernel (AddMonoidHom.id _) 1 m) ∨ S = ⊤
def AuxiliaryStatementTwenty : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (ι : Type) [Fintype ι] [DecidableEq ι]
    H r (φ : T0 l g →+ (ι → ℤ_[l])) ψ, IsStableCosetProjection D H r φ ψ → ∀ a b : BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]), b ≠ 0 → (∀ (γ : H) s, a.1 (tw (r γ) s) * b.1 s = a.1 s * b.1 (tw (r γ) s)) →
  ∃ c : Kb l, a = c • b
end Kal
end G
end PadicSections
