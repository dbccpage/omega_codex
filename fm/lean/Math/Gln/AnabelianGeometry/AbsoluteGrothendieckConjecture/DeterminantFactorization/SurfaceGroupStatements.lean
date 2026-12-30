import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MomentsStatements
namespace AbsoluteGrothendieck.DeterminantFactorization
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.InertiaProjectiveLifting
  AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsProPSurfaceGroup₂ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] : Prop :=
  ProP p F ∧ (Surf p (⊤ : Subgroup F) ∨ ∃ (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkSys p α β x)
def SurfaceSubgroupFirstProperty : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], IsProPSurfaceGroup₂ p F → ∀ y : F, y ≠ 1 →
    (∀ k : ℕ, 0 < k → y ^ k ≠ 1) ∧ ∃ c : F, Subgroup.centralizer {y} = Cyc c ∧
      Subgroup.normalizer (Cyc y : Set F) = Cyc c ∧ ∀ c' : F, y ∈ Cyc c' → Cyc c' ≤ Cyc c
def SurjectsOntoZModPSqSquared : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], IsProPSurfaceGroup₂ p F → ∀ N : Subgroup F, IsClosed (N : Set F) → (¬ ∃ c : F, N ≤ Cyc c) →
    ∃ t : N →* Multiplicative (ZMod (p ^ 2) × ZMod (p ^ 2)), IsLocallyConstant t ∧ Function.Surjective t
def SurfaceGroupFreeRankTwoCase : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], IsProPSurfaceGroup₂ p F → ∀ N : Subgroup F, IsClosed (N : Set F) → (¬ ∃ c : F, N ≤ Cyc c) →
    ∃ (N' : Subgroup F) (v : Fin 2 → N'), N' ≤ N ∧ IsClosed (N' : Set F) ∧ FreeSys p N' 2 v
def NoCyclicIndexTwoNoSmallKernelPGL2Map : Prop := ∀ (P : Type) [Group P] [Finite P], IsPGroup p P →
    ∀ t : P →* Multiplicative (ZMod (p ^ 2) × ZMod (p ^ 2)), Function.Surjective t →
    (∀ S : Subgroup P, IsCyclic S → 2 < S.index) ∧
    ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (f : P →* Matrix.ProjGenLinGroup (Fin 2) k),
      2 < Nat.card f.ker
def SurfaceSubgroupFourthProperty : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], IsProPSurfaceGroup₂ p F → ∀ y : F, y ≠ 1 →
    (∃ (U : Subgroup F) (l : F → ℤ_[p]), IsOpen (U : Set F) ∧ y ∈ U ∧ IsHom p U l ∧ l y ≠ 0) ∧
    ∀ y' : F, y' ≠ 1 → Subgroup.centralizer {y} ≠ Subgroup.centralizer {y'} →
      ∃ U : Subgroup F, IsOpen (U : Set F) ∧ y ∈ U ∧ y' ∈ U ∧ ∀ u u' : ℤ_[p],
        (∀ l : F → ℤ_[p], IsHom p U l → u * l y + u' * l y' = 0) → u = 0 ∧ u' = 0

def IsCappedOrthogonal {F : Type} [Group F] [TopologicalSpace F] {U : Subgroup F} {g n : ℕ} (α β : Fin g → U) (y : Fin n → U)
    (d d' : F) : Prop :=
  ∀ l : F → ℤ_[p], IsHom p U l → (∀ e, l (y e) = 0) →
    (∀ l' : F → ℤ_[p], IsHom p U l' → (∀ e, l' (y e) = 0) → om p α β l l' = l' d) → l d' = 0
def SurfaceGroupPropertyKWithCusps : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (N : Subgroup F),
    ProP p F → MarkSys p α β x → IsClosed (N : Set F) →
    (∀ W : Subgroup F, IsOpen (W : Set F) → ∃ U : Subgroup F, U.Normal ∧ IsOpen (U : Set F) ∧ U ≤ W ∧
      ∃ (g' n' : ℕ) (α' β' : Fin g' → U) (y : Fin n' → U), MarkSys p α' β' y ∧ CuspsOf x U y ∧
        ∀ s s' d d' : F, d ∈ U → d' ∈ U → s⁻¹ * d * s ∈ N → s'⁻¹ * d' * s' ∈ N → IsCappedOrthogonal p α' β' y d d') →
    ∃ c : F, N ≤ Cyc c
def Cof {F : Type} [Group F] [TopologicalSpace F] (𝒰 : Set (Subgroup F)) : Prop :=
  (∀ U ∈ 𝒰, U.Normal ∧ IsOpen (U : Set F)) ∧ ∀ W : Subgroup F, IsOpen (W : Set F) → ∃ U ∈ 𝒰, U ≤ W
def Many {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F) (Z : Set F)
    (N U : Subgroup F) (B : ℕ) : Prop :=
  ∃ φ : Fin B → U → ℂ_[p], (∀ i, φ i ∈ HomsOfWeight₂ p ρ U 1 ∧ ∀ u : U, (u : F) ∈ Z → φ i u = 0) ∧
    ∀ r : Fin B → ℂ_[p], (∀ u : U, (u : F) ∈ N → ∑ i, r i * φ i u = 0) → r = 0
def WeightOneHomWithCusps : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ →
    ∀ N : Subgroup F, IsClosed (N : Set F) → (¬ ∃ c : F, N ≤ Cyc c) → ∀ 𝒰 : Set (Subgroup F), Cof 𝒰 →
      ∀ B : ℕ, ∃ U ∈ 𝒰, Many p ρ (Cusp x) N U B
def WeightOneHomClosed : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → ActsOnFormByCyclotomicChar p ρ a b → OnlyWeightsZeroOne p ρ →
    ∀ N : Subgroup F, IsClosed (N : Set F) → (¬ ∃ c : F, N ≤ Cyc c) → ∀ 𝒰 : Set (Subgroup F), Cof 𝒰 →
      ∀ B : ℕ, ∃ U ∈ 𝒰, Many p ρ ∅ N U B

def AbH {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F) (V : Subgroup F)
    (l : F → ℤ_[p]) : Prop := IsHom p V l ∧ ∀ v : V, (∀ φ ∈ HomsOfWeight₂ p ρ V 1, φ v = 0) → l v = 0
def WeightOneFixedVector : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHyp p H0 F ρ → OnlyWeightsZeroOne p ρ → ∃ c : ℝ, ∀ (k : ℕ) (V' S : Subgroup F),
      (∀ v, v ∈ V' ↔ ∀ l, AbH p ρ ⊤ l → (p : ℤ_[p]) ^ k ∣ l v) → V' ≤ S →
      ∀ (Ω : Type) [NormedField Ω] [NormedAlgebra ℂ_[p] Ω] [IsUltrametricDist Ω] (Y : ContinuousPadicComplexHoms p V' →ₗ[ℂ_[p]] Ω),
        (∀ φ : ContinuousPadicComplexHoms p V', (φ : V' → ℂ_[p]) ∈ HomsOfWeight₂ p ρ V' 0 → Y φ = 0) →
        (∀ s ∈ S, ∀ φ φ' : ContinuousPadicComplexHoms p V', (∀ u u' : V', (u' : F) = s * u * s⁻¹ →
          (φ' : V' → ℂ_[p]) u = (φ : V' → ℂ_[p]) u') → Y φ' = Y φ) →
        ∀ C : ℝ, (∀ (l : F → ℤ_[p]) (φ : ContinuousPadicComplexHoms p V'), AbH p ρ V' l →
          (∀ u : V', (φ : V' → ℂ_[p]) u = padicIntToComplexPadic p (l u)) → ‖Y φ‖ ≤ C) →
        ∀ (l : F → ℤ_[p]) (φ : ContinuousPadicComplexHoms p V'), AbH p ρ ⊤ l → (∀ u : V', (φ : V' → ℂ_[p]) u = padicIntToComplexPadic p (l u)) →
          ‖Y φ‖ ≤ (p : ℝ) ^ ((k : ℝ) + c) * C / (V'.relIndex S : ℝ)

section
variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
def θf {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (j : Fin (d + 1)) : GaussCompletion K d :=
  ∑ l, gaussCompletionConst K d (M j l) * gaussCompletionVar K d l
def Emb (M' : Matrix (Fin 2) (Fin 2) K) (M : Matrix (Fin 3) (Fin 3) K) (s : Fin 3 → Fin 2)
    (e : GaussCompletion K 1 →+* GaussCompletion K 2) : Prop :=
  Isometry e ∧ (∀ c : K, e (gaussCompletionConst K 1 c) = gaussCompletionConst K 2 c) ∧
    ∀ a : Fin 2, e (θf K M' a) = ∑ j ∈ Finset.univ.filter (fun j => s j = a), θf K M j
def Eta (M' : Matrix (Fin 2) (Fin 2) K) (r : Fin 2 → Fin 2 → GaussCompletion K 1) : Prop :=
  (∀ j k, ∑ l, gaussCompletionVar K 1 l * gaussCompletionPderiv K 1 l (r j k) = - r j k) ∧
  (∀ j, ∑ k, θf K M' k * r j k = 0) ∧ ∀ k, ∑ j, θf K M' j * r j k = 0
def Phi (M' : Matrix (Fin 2) (Fin 2) K) (j k : Fin 2) : GaussCompletion K 1 :=
  (if j = k then (θf K M' j)⁻¹ else 0) - (θf K M' 0 + θf K M' 1)⁻¹
end
def EmbeddingStatement : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    (M' : Matrix (Fin 2) (Fin 2) K), M'.det ≠ 0 →
    ∃ (M : Matrix (Fin 3) (Fin 3) K) (M'' : Matrix (Fin 2) (Fin 2) K) (e e'' : GaussCompletion K 1 →+* GaussCompletion K 2),
      M.det ≠ 0 ∧ M''.det ≠ 0 ∧ Emb K M' M ![0, 0, 1] e ∧ Emb K M'' M ![0, 1, 1] e''
def AssociativityEquationRigidity : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K],
    isDiscretelyValuedNorm K → ∀ (M : Matrix (Fin 3) (Fin 3) K) (M' M'' : Matrix (Fin 2) (Fin 2) K)
      (e e'' : GaussCompletion K 1 →+* GaussCompletion K 2) (r r'' : Fin 2 → Fin 2 → GaussCompletion K 1)
      (A B : Fin 3 → Fin 3 → GaussCompletion K 2), M.det ≠ 0 → M'.det ≠ 0 → M''.det ≠ 0 →
      Emb K M' M ![0, 0, 1] e → Emb K M'' M ![0, 1, 1] e'' → Eta K M' r →
      (∀ j k, j = 2 ∨ k = 2 → A j k = 0) → (∀ j k, j = 0 ∨ k = 0 → B j k = 0) →
      (∀ j k : Fin 3, A j k + e (r (![0, 0, 1] j) (![0, 0, 1] k)) = B j k + e'' (r'' (![0, 1, 1] j) (![0, 1, 1] k))) →
      ∃ h : K, ∀ j k, r j k = gaussCompletionConst K 1 h * Phi K M' j k
end
end AbsoluteGrothendieck.DeterminantFactorization
