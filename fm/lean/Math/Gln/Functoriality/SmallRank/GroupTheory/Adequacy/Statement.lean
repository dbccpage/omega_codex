import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.Defs

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q

def PropE1 : Prop := ∀ (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Field K] [CharZero K],
  (∀ u : Matrix ι ι K, Unip u → IsNilpotent (unipotentLog₃ u) ∧ expN (unipotentLog₃ u) = u ∧
    ∀ t : ℕ, expN ((t : K) • unipotentLog₃ u) = u ^ t) ∧
  (∀ x : Matrix ι ι K, IsNilpotent x → Unip (expN x) ∧ unipotentLog₃ (expN x) = x) ∧
  (∀ (u : Matrix ι ι K) (g : GL ι K), unipotentLog₃ (g.val * u * g⁻¹.val) = g.val * unipotentLog₃ u * g⁻¹.val) ∧
  ∀ u : Matrix (ι ⊕ τ) (ι ⊕ τ) K, u.toBlocks₂₁ = 0 → Unip u →
    Unip u.toBlocks₁₁ ∧ unipotentLog₃ u.toBlocks₁₁ = (unipotentLog₃ u).toBlocks₁₁
def JordanDecompositionUnipotents : Prop := ∀ (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Field K]
    [IsAlgClosed K] [CharZero K],
  (∀ g : Matrix ι ι K, IsDiagonalisableMatrix g → Unip g → g = 1) ∧
  (∀ a b : Matrix ι ι K, a * b = b * a → IsDiagonalisableMatrix a → IsDiagonalisableMatrix b → IsDiagonalisableMatrix (a * b)) ∧
  (∀ a b : Matrix ι ι K, a * b = b * a → Unip a → Unip b → Unip (a * b)) ∧
  (∀ g : Matrix (ι ⊕ τ) (ι ⊕ τ) K, g.toBlocks₂₁ = 0 → IsDiagonalisableMatrix g → IsDiagonalisableMatrix g.toBlocks₁₁) ∧
  ∀ G : Subgroup (GL (ι ⊕ τ) K), IsBlockTriangularInjective (G : Set (GL (ι ⊕ τ) K)) → JordanC (G : Set (GL (ι ⊕ τ) K)) →
    noriLieAlgebra (pSet (G : Set (GL (ι ⊕ τ) K))) = (noriLieAlgebra (G : Set (GL (ι ⊕ τ) K))).map pLin ∧
    (unipotentGenerated (pSet (G : Set (GL (ι ⊕ τ) K))) : Set (GL ι K)) = pSet ((unipotentGenerated (G : Set (GL (ι ⊕ τ) K)) : Set (GL (ι ⊕ τ) K)))
def PropE2 : Prop := ∀ (ι K : Type) [Fintype ι] [DecidableEq ι] [Field K] [CharZero K] (G : Subgroup (GL ι K)),
  (∀ x ∈ noriLieAlgebra (G : Set (GL ι K)), ∀ y ∈ noriLieAlgebra (G : Set (GL ι K)), x * y - y * x ∈ noriLieAlgebra (G : Set (GL ι K))) ∧
  ∀ g : GL ι K, NormalisesSet {g} (G : Set (GL ι K)) → ∀ x ∈ noriLieAlgebra (G : Set (GL ι K)), g.val * x * g⁻¹.val ∈ noriLieAlgebra (G : Set _)
def PropE3 : Prop := ∀ (ι K : Type) [Fintype ι] [DecidableEq ι] [Field K] [CharZero K] (G : Subgroup (GL ι K))
  (g0 : GL ι K) (P : MvPolynomial (ι × ι) K), (∀ h ∈ cosetP g0 (G : Set (GL ι K)), evalAt h.val P = 0) →
  ∀ g ∈ zClosure (cosetP g0 (G : Set (GL ι K))), ∀ y ∈ noriLieAlgebra (G : Set (GL ι K)), evalExpSeries g.val y P = 0 ∧
    (y * y = 0 → ∃ h ∈ zClosure (cosetP g0 (G : Set (GL ι K))), h.val = g.val * (1 + y))
def PropE4 : Prop := ∀ (ι K : Type) [Fintype ι] [DecidableEq ι] [Field K] [CharZero K] (G : Subgroup (GL ι K))
  (g0 : GL ι K), LarsenPinkRootElements.Irr (coordS (cosetP g0 (G : Set (GL ι K))))
def PropR : Prop := ∀ (ι K : Type) [Fintype ι] [DecidableEq ι] [Field K] [IsAlgClosed K] [CharZero K]
  (L : Submodule K (Matrix ι ι K)) (G0 : Set (GL ι K)), (∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L) →
  L ≤ Submodule.span K {x | x ∈ L ∧ IsNilpotent x} → (∀ g ∈ G0, ∀ x ∈ L, g.val * x * g⁻¹.val ∈ L) → SpanAll G0 →
  ∀ x ∈ L, (∀ y ∈ L, (x * y).trace = 0) → x = 0
def PropS0 : Prop := ∀ (ι K : Type) [Fintype ι] [DecidableEq ι] [Field K] [IsAlgClosed K] [CharZero K]
  (d : ι → K) (y : Matrix ι ι K), (∀ i, d i ≠ 0) → y * Matrix.diagonal d = Matrix.diagonal d * y →
  Polynomial.X ^ cenDim d ∣ (adMat ((Matrix.diagonal d).map PowerSeries.C * expSeriesMatrix y)).charpoly →
  ∀ μ : K, (eigenspaceProjector₂ d μ).trace * ((eigenspaceProjector₂ d μ * y) ^ 2).trace = (eigenspaceProjector₂ d μ * y).trace ^ 2
def PropS1 : Prop := ∀ (ι K : Type) [Fintype ι] [DecidableEq ι] [Field K] [IsAlgClosed K] [CharZero K]
  (d : ι → K) (L : Submodule K (Matrix ι ι K)), (∀ i, d i ≠ 0) →
  (∀ z ∈ L, Matrix.diagonal d * z * Matrix.diagonal (fun i => (d i)⁻¹) ∈ L) →
  (∀ y ∈ L, y * Matrix.diagonal d = Matrix.diagonal d * y →
    ∀ μ : K, (eigenspaceProjector₂ d μ).trace * ((eigenspaceProjector₂ d μ * y) ^ 2).trace = (eigenspaceProjector₂ d μ * y).trace ^ 2) →
  ∀ x ∈ L, x * Matrix.diagonal d = Matrix.diagonal d * x → IsNilpotent x → ∀ z ∈ L, (x * z).trace = 0
def SemisimpleElementsDense : Prop := ∀ (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Field K]
  [IsAlgClosed K] [CharZero K] (G : Subgroup (GL (ι ⊕ τ) K)) (G0 : Set (GL ι K)),
  IsBlockTriangularInjective (G : Set (GL (ι ⊕ τ) K)) → JordanC (G : Set (GL (ι ⊕ τ) K)) → NormalisesSet G0 (pSet (G : Set (GL (ι ⊕ τ) K))) →
  SpanAll G0 → (G : Set (GL (ι ⊕ τ) K)) ⊆ zClosure {g | g ∈ G ∧ IsDiagonalisableMatrix g.val}
def CasimirCoboundary : Prop := ∀ (ι K : Type) [Fintype ι] [DecidableEq ι] [Field K] [IsAlgClosed K] [CharZero K]
  (G : Subgroup (GL ι K)) (c : GL ι K → ι → K) (Gh : Subgroup (GL (ι ⊕ Fin 2) K)),
  IsCoc (G : Set (GL ι K)) c → (Gh : Set (GL (ι ⊕ Fin 2) K)) = affSet G c → SpanAll (G : Set (GL ι K)) →
  noriLieAlgebra (Gh : Set (GL (ι ⊕ Fin 2) K)) ≠ ⊥ → Set.InjOn pLin ((noriLieAlgebra (Gh : Set (GL (ι ⊕ Fin 2) K)) : Set (Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K))) →
  IsCob (G : Set (GL ι K)) c
def PropCl : Prop := ∀ (ι K : Type) [Fintype ι] [DecidableEq ι] [Field K],
  (∀ S T : Set (GL ι K), ∀ a ∈ zClosure S, ∀ b ∈ zClosure T, a * b ∈ zClosure (S * T)) ∧
  (∀ S : Set (GL ι K), (∀ g ∈ S, g.val.det = 1) → ∀ a ∈ zClosure S, a.val.det = 1 ∧ a⁻¹ ∈ zClosure S⁻¹) ∧
  (∀ D : Subgroup (GL ι K), (∀ g ∈ D, g.val.det = 1) → ∃ D' : Subgroup (GL ι K), (D' : Set (GL ι K)) = zClosure (D : Set (GL ι K))) ∧
  ∀ G D : Subgroup (GL ι K), (∀ g ∈ G, g.val.det = 1) → D ≤ G → NormalisesSet (G : Set (GL ι K)) (D : Set (GL ι K)) →
    NormalisesSet (zClosure (G : Set (GL ι K))) (zClosure (D : Set (GL ι K)))
def PropT : Prop := ∀ (ι K : Type) [Fintype ι] [DecidableEq ι] [Field K] [IsAlgClosed K] [CharZero K]
  (G : Subgroup (GL ι K)) (c : GL ι K → ι → K) (Gh : Subgroup (GL (ι ⊕ Fin 2) K)),
  IsCoc (G : Set (GL ι K)) c → (Gh : Set (GL (ι ⊕ Fin 2) K)) = affSet G c → SpanAll (G : Set (GL ι K)) →
  ((∃ y ∈ noriLieAlgebra (Gh : Set (GL (ι ⊕ Fin 2) K)), y ≠ 0 ∧ pLin y = 0) →
    ∀ w, ∃ h ∈ zClosure (Gh : Set (GL (ι ⊕ Fin 2) K)), h.val = affineBlockMatrix 1 w) ∧
  ((∀ w, ∃ h ∈ zClosure (Gh : Set (GL (ι ⊕ Fin 2) K)), h.val = affineBlockMatrix 1 w) →
    ∀ D : Subgroup (GL (ι ⊕ Fin 2) K), D ≤ Gh → NormalisesSet (Gh : Set (GL (ι ⊕ Fin 2) K)) (D : Set (GL (ι ⊕ Fin 2) K)) → D ≠ ⊥ →
      ∀ w, ∃ h ∈ zClosure (D : Set (GL (ι ⊕ Fin 2) K)), h.val = affineBlockMatrix 1 w)
def PropCaseI : Prop := ∀ (ι K : Type) [Fintype ι] [DecidableEq ι] [Field K] [IsAlgClosed K] [CharZero K]
  (G : Subgroup (GL ι K)) (c : GL ι K → ι → K) (Gh D : Subgroup (GL (ι ⊕ Fin 2) K)),
  IsCoc (G : Set (GL ι K)) c → (Gh : Set (GL (ι ⊕ Fin 2) K)) = affSet G c → SpanAll (G : Set (GL ι K)) →
  D ≤ Gh → NormalisesSet (Gh : Set (GL (ι ⊕ Fin 2) K)) (D : Set (GL (ι ⊕ Fin 2) K)) → JordanC (D : Set (GL (ι ⊕ Fin 2) K)) →
  (∀ w, ∃ h ∈ zClosure (D : Set (GL (ι ⊕ Fin 2) K)), h.val = affineBlockMatrix 1 w) →
  (∀ g ∈ D, (pLin g.val - 1).det = 0) → False

def PropExt : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ → Type) [∀ j, Field (k j)] (K : Type) [Field K]
  [IsAlgClosed K] (U : Ultrafilter ℕ) (π : (∀ j, k j) →+* K) (G : ∀ j, Subgroup (GL ι (k j))), UltraproductFiniteGroups U π G →
  ∃ (ρ : ℝ) (a : ℕ), 0 < ρ ∧ 1 ≤ a ∧ (∀ d : ℕ, LarsenPinkRootElements.LarsenPinkInequality₂.Bd U π (subgroupCardSeq G) (coordsG G) (d + 1) (ρ * d)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ D : ∀ j, Subgroup (GL ι (k j)),
      (∀ j, D j ≤ G j ∧ NormalisesSet (G j : Set (GL ι (k j))) (D j : Set (GL ι (k j)))) ∧
      LarsenPinkRootElements.Irr (stGrp U π fun j => (D j : Set (GL ι (k j)))) ∧
      LarsenPinkRootElements.DimLt (stGrp U π fun j => (D j : Set (GL ι (k j)))) (a + 1) ∧
      ¬ LarsenPinkRootElements.DimLt (stGrp U π fun j => (D j : Set (GL ι (k j)))) a ∧
      ¬ LarsenPinkRootElements.LarsenPinkInequality₂.UltrafilterExponentLe U (subgroupCardSeq G) (fun j => (coordS (D j : Set (GL ι (k j)))).ncard) (ρ * a - ε)
def PropX1 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ → Type) [∀ j, Field (k j)] (K : Type) [Field K]
  [IsAlgClosed K] (U : Ultrafilter ℕ) (π : (∀ j, k j) →+* K) (G : ∀ j, Subgroup (GL ι (k j))), UltraproductFiniteGroups U π G →
  ∀ (ρ η ε : ℝ) (a : ℕ) (X : ∀ j, Set (GL ι (k j))), 0 < ρ → 0 < η → 0 < ε → 2 * ε < η → 2 * ε < ρ →
  (∀ d : ℕ, LarsenPinkRootElements.LarsenPinkInequality₂.Bd U π (subgroupCardSeq G) (coordsG G) (d + 1) (ρ * d)) →
  (∀ c : ℕ, a < c → LarsenPinkRootElements.LarsenPinkInequality₂.Bd U π (subgroupCardSeq G) (coordsG G) (c + 1) (ρ * c - η)) →
  (∀ j, X j ⊆ G j) → LarsenPinkRootElements.Irr (stGrp U π X) → LarsenPinkRootElements.DimLt (stGrp U π X) (a + 1) → ¬ LarsenPinkRootElements.DimLt (stGrp U π X) a →
  ¬ LarsenPinkRootElements.LarsenPinkInequality₂.UltrafilterExponentLe U (subgroupCardSeq G) (fun j => (coordS (X j)).ncard) (ρ * a - ε) →
  ∀ g ∈ upGrp U π (fun j => (G j : Set (GL ι (k j)))), LarsenPinkRootElements.DimLt (coordS (upGrp U π X * {g} * upGrp U π X)) (a + 1)
def PropX2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K : Type) [Field K] [IsAlgClosed K]
  (G : Subgroup (GL ι K)) (X : Set (GL ι K)) (a : ℕ), (∀ g ∈ G, g.val.det = 1) → X ⊆ G → 1 ∈ X →
  LarsenPinkRootElements.Irr (coordS X) → LarsenPinkRootElements.DimLt (coordS X) (a + 1) → ¬ LarsenPinkRootElements.DimLt (coordS X) a →
  (∀ g ∈ G, LarsenPinkRootElements.DimLt (coordS (X * {g} * X)) (a + 1)) →
  ∃ N : Subgroup (GL ι K), (N : Set (GL ι K)) = zClosure X ∧ NormalisesSet (G : Set (GL ι K)) (N : Set (GL ι K))
def PropX3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ → Type) [∀ j, Field (k j)] (K : Type) [Field K]
  [IsAlgClosed K] (U : Ultrafilter ℕ) (π : (∀ j, k j) →+* K) (G : ∀ j, Subgroup (GL ι (k j))) (N : Subgroup (GL ι K)),
  UltraproductFiniteGroups U π G → zClosure (N : Set (GL ι K)) = N → NormalisesSet (upGrp U π fun j => (G j : Set (GL ι (k j)))) (N : Set _) →
  ∃ D : ∀ j, Subgroup (GL ι (k j)), (∀ j, D j ≤ G j ∧ NormalisesSet (G j : Set (GL ι (k j))) (D j : Set (GL ι (k j)))) ∧
    upGrp U π (fun j => (D j : Set (GL ι (k j)))) = upGrp U π (fun j => (G j : Set (GL ι (k j)))) ∩ N
def PropX4 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ → Type) [∀ j, Field (k j)] (K : Type) [Field K]
  [IsAlgClosed K] [CharZero K] (U : Ultrafilter ℕ) (π : (∀ j, k j) →+* K) (H : ∀ j, Subgroup (GL ι (k j)))
  (c : ∀ j, GL ι (k j) → ι → k j) (Gh L0 D : ∀ j, Subgroup (GL (ι ⊕ Fin 2) (k j))) (ρ ρ' ε : ℝ) (a : ℕ),
  UltraproductFiniteGroups U π Gh → (∀ j, IsCoc (H j : Set (GL ι (k j))) (c j)) →
  (∀ j, (Gh j : Set (GL (ι ⊕ Fin 2) (k j))) = affSet (H j : Set (GL ι (k j))) (c j)) →
  (∀ j, (L0 j : Set (GL (ι ⊕ Fin 2) (k j))) = affSet (H j : Set (GL ι (k j))) 0) →
  SpanAll (upGrp U π fun j => (H j : Set (GL ι (k j)))) →
  (∀ w, ∃ h ∈ zClosure (upGrp U π fun j => (Gh j : Set (GL (ι ⊕ Fin 2) (k j)))), h.val = affineBlockMatrix 1 w) →
  0 < ρ' → 1 ≤ a → (∀ d : ℕ, LarsenPinkRootElements.LarsenPinkInequality₂.Bd U π (subgroupCardSeq Gh) (coordsG L0) (d + 1) (ρ' * d)) →
  (∀ j, D j ≤ Gh j ∧ NormalisesSet (Gh j : Set (GL (ι ⊕ Fin 2) (k j))) (D j : Set _)) →
  LarsenPinkRootElements.Irr (stGrp U π fun j => (D j : Set (GL (ι ⊕ Fin 2) (k j)))) →
  LarsenPinkRootElements.DimLt (stGrp U π fun j => (D j : Set (GL (ι ⊕ Fin 2) (k j)))) (a + 1) →
  ¬ LarsenPinkRootElements.DimLt (stGrp U π fun j => (D j : Set (GL (ι ⊕ Fin 2) (k j)))) a →
  ¬ LarsenPinkRootElements.LarsenPinkInequality₂.UltrafilterExponentLe U (subgroupCardSeq Gh) (fun j => (coordS (D j : Set (GL (ι ⊕ Fin 2) (k j)))).ncard) (ρ * a - ε) →
  ρ * a - ε < ρ' * ((a : ℝ) - 1)
def PropX5 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ → Type) [∀ j, Field (k j)] (K : Type) [Field K]
  [IsAlgClosed K] [CharZero K] (U : Ultrafilter ℕ) (π : (∀ j, k j) →+* K) (H : ∀ j, Subgroup (GL ι (k j)))
  (c : ∀ j, GL ι (k j) → ι → k j) (Gh L0 L Lh : ∀ j, Subgroup (GL (ι ⊕ Fin 2) (k j))) (ρ ρ' ε : ℝ) (a' : ℕ),
  UltraproductFiniteGroups U π Gh → (∀ j, IsCoc (H j : Set (GL ι (k j))) (c j)) →
  (∀ j, (Gh j : Set (GL (ι ⊕ Fin 2) (k j))) = affSet (H j : Set (GL ι (k j))) (c j)) →
  (∀ j, (L0 j : Set (GL (ι ⊕ Fin 2) (k j))) = affSet (H j : Set (GL ι (k j))) 0) →
  SpanAll (upGrp U π fun j => (H j : Set (GL ι (k j)))) → ρ < ρ' → 0 < ε → ε < ρ' - ρ →
  (∀ d : ℕ, LarsenPinkRootElements.LarsenPinkInequality₂.Bd U π (subgroupCardSeq Gh) (coordsG Gh) (d + 1) (ρ * d)) →
  (∀ d : ℕ, LarsenPinkRootElements.LarsenPinkInequality₂.Bd U π (subgroupCardSeq Gh) (coordsG L0) (d + 1) (ρ' * d)) →
  (∀ j, L j ≤ L0 j ∧ NormalisesSet (L0 j : Set (GL (ι ⊕ Fin 2) (k j))) (L j : Set _)) →
  LarsenPinkRootElements.Irr (stGrp U π fun j => (L j : Set (GL (ι ⊕ Fin 2) (k j)))) →
  LarsenPinkRootElements.DimLt (stGrp U π fun j => (L j : Set (GL (ι ⊕ Fin 2) (k j)))) (a' + 1) →
  ¬ LarsenPinkRootElements.DimLt (stGrp U π fun j => (L j : Set (GL (ι ⊕ Fin 2) (k j)))) a' →
  ¬ LarsenPinkRootElements.LarsenPinkInequality₂.UltrafilterExponentLe U (subgroupCardSeq Gh) (fun j => (coordS (L j : Set (GL (ι ⊕ Fin 2) (k j)))).ncard) (ρ' * a' - ε) →
  (∀ j, (Lh j : Set (GL (ι ⊕ Fin 2) (k j))) = {h | h ∈ Gh j ∧ ∃ x ∈ L j, pLin x.val = pLin h.val}) →
  (∃ g ∈ upGrp U π (fun j => (L j : Set (GL (ι ⊕ Fin 2) (k j)))), (pLin g.val - 1).det ≠ 0) → False

def PropU0 : Prop := ∀ (l : ℕ → ℕ) [∀ j, Fact (l j).Prime] (U : Ultrafilter ℕ), Tendsto l U atTop →
  ∃ (K : Type) (_ : Field K) (π : (∀ j, kl (l j)) →+* K), LarsenPinkRootElements.IsUltraproduct U π ∧ IsAlgClosed K ∧ CharZero K
def PropU1 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ → Type) [∀ j, Field (k j)] (K : Type) [Field K]
  (U : Ultrafilter ℕ) (π : (∀ j, k j) →+* K), LarsenPinkRootElements.IsUltraproduct U π →
  (∀ X : ∀ j, Set (GL ι (k j)), coordS (upGrp U π X) = stGrp U π X) ∧
  (∀ S : ∀ j, Subgroup (GL ι (k j)), ∃ S' : Subgroup (GL ι K),
    (S' : Set (GL ι K)) = upGrp U π fun j => (S j : Set (GL ι (k j)))) ∧
  (∀ S T : ∀ j, Set (GL ι (k j)), (∀ j, NormalisesSet (S j) (T j)) → NormalisesSet (upGrp U π S) (upGrp U π T)) ∧
  (∀ S : ∀ j, Set (GL ι (k j)), (∀ j, SpanAll (S j)) → SpanAll (upGrp U π S)) ∧
  ∀ (S : ∀ j, Set (GL ι (k j))) (c : ∀ j, GL ι (k j) → ι → k j), (∀ j, IsCoc (S j) (c j)) →
    ∃ c' : GL ι K → ι → K, IsCoc (upGrp U π S) c' ∧ upGrp U π (fun j => affSet (S j) (c j)) = affSet (upGrp U π S) c' ∧
      upGrp U π (fun j => affSet (S j) 0) = affSet (upGrp U π S) 0 ∧
      (IsCob (upGrp U π S) c' → ∀ᶠ j in (U : Filter ℕ), IsCob (S j) (c j))
def PropU2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (l : ℕ → ℕ) [∀ j, Fact (l j).Prime] (K : Type) [Field K]
  [CharZero K] (U : Ultrafilter ℕ) (π : (∀ j, kl (l j)) →+* K) (S : ∀ j, Subgroup (GL ι (kl (l j)))),
  LarsenPinkRootElements.IsUltraproduct U π → (∀ j, Finite (S j)) → Tendsto l U atTop →
  JordanC (upGrp U π fun j => (S j : Set (GL ι (kl (l j))))) ∧
  ∀ g : ∀ j, GL ι (kl (l j)), (∀ j, g j ∈ S j) → IsDiagonalisableMatrix (limitMatrix₃ π g) → ∀ᶠ j in (U : Filter ℕ), ¬ l j ∣ orderOf (g j)
def BurnsideIrreducibleSpans : Prop := ∀ (n l : ℕ) [Fact l.Prime] (H : Subgroup (GL (Fin n) (kl l))), ActsIrreducibly₂ H →
  SpanAll (H : Set (GL (Fin n) (kl l)))

def NormalSubgroupAdditiveCharactersVanish : Prop := ∀ n : ℕ, 0 < n → ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (H D : Subgroup (GL (Fin n) (kl l))),
  C < l → Finite H → ActsIrreducibly₂ H → D ≤ H → NormalisesSet (H : Set (GL (Fin n) (kl l))) (D : Set _) →
  ∀ χ : GL (Fin n) (kl l) → kl l, (∀ g ∈ D, ∀ h ∈ D, χ (g * h) = χ g + χ h) → ∀ g ∈ D, χ g = 0
def PrimeToEllElementsSpan : Prop := ∀ n : ℕ, 0 < n → ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (H : Subgroup (GL (Fin n) (kl l))),
  C < l → Finite H → ActsIrreducibly₂ H →
  Submodule.span (kl l) {x | ∃ g ∈ (H : Set (GL (Fin n) (kl l))), g.val = x ∧ ¬ l ∣ orderOf g} = ⊤
def StandardModuleFirstCohomologyVanishes : Prop := ∀ n : ℕ, 0 < n → ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (H : Subgroup (GL (Fin n) (kl l))),
  C < l → Finite H → ActsIrreducibly₂ H → ∀ c : GL (Fin n) (kl l) → Fin n → kl l,
  IsCoc (H : Set (GL (Fin n) (kl l))) c → IsCob (H : Set (GL (Fin n) (kl l))) c
def SmallRepH1Vanishing : Prop := ∀ n d : ℕ, 0 < n → ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (H : Subgroup (GL (Fin n) (kl l))),
  C < l → Finite H → ActsIrreducibly₂ H → ∀ (W : Type) [AddCommGroup W] [Module (kl l) W] [FiniteDimensional (kl l) W],
  Module.finrank (kl l) W ≤ d → ∀ (ρ : H →* (W →ₗ[kl l] W)) (c : H → W),
  (∀ g h, c (g * h) = c g + ρ g (c h)) → ∃ w, ∀ g, c g = ρ g w - w
def GuralnickHerzigTaylorThorneAdequacy : Prop := ∀ n : ℕ, 0 < n → ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (H : Subgroup (GL (Fin n) (kl l))),
  C < l → Finite H → ActsIrreducibly₂ H → TameTaylorWilesSystems.IsAdequateSpanning (H : Set (GL (Fin n) (kl l)))
def BigImageOfIrreducible : Prop := ∀ n : ℕ, 0 < n → ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) (R : Rep n (Ol l)),
  C < l → FiniteDimensional ℚ K → IsRep (Gal K) R → Irr (Gal K ⊓ Gal (cyc l)) (red R) → PolarisedDeformation.Big K (red R)

end AutomorphyLifting.Q
