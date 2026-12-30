import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles Classical
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {j : ℕ}
def BlockShuffles (j a : ℕ) : Finset (Equiv.Perm (Fin j)) := Finset.univ.filter fun π => ∀ i i' : Fin j, i < i' → (i'.1 < a ∨ a ≤ i.1) → π i < π i'
def KillsShuffles (m : TestFunctionFunctional p (Fin j → F)) : Prop := ∀ a, 0 < a → a < j → ∀ k (φ ψ : LocallyConstant (Fin j → F) (ZMod (p ^ k))), (∀ t, ψ t = ∑ π ∈ BlockShuffles j a, φ (t ∘ π)) → m k ψ = 0
def M0 (m : TestFunctionFunctional p (Fin j → F)) : Prop := IsPadicMeasure₂ m ∧ ∀ k r, m k (LocallyConstant.const _ r) = 0
def IsAutomorphismLeadingTerm (m : TestFunctionFunctional p (Fin j → F)) : Prop := M0 m ∧ KillsShuffles m ∧ ∀ k (φ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))) (ψ : LocallyConstant (Fin j → F) (ZMod (p ^ k))),
  (∀ (x : F) t, φ (x • t) = φ t) → (∀ t, ψ t = φ (Fin.snoc t 1) - φ (Fin.cons 1 t)) → m k ψ = 0
def Zce (o : F → TestFunctionFunctional p (Fin j → F)) : Prop := IsTwistedMeasureCocycle (fun _ => 1) (fun x => (MulAut.conj x ∘ ·)) o ∧ ∀ x, M0 (o x)
def IsMeasureCoboundary₂ (o : F → TestFunctionFunctional p (Fin j → F)) : Prop := ∃ m, M0 m ∧ ∀ x, Bd 1 (MulAut.conj x ∘ ·) (o x) m
def IsScaledTransportOf (σ : MulAut F) (u : ℤ_[p]ˣ) (o o' : F → TestFunctionFunctional p (Fin j → F)) : Prop := ∀ x k φ ψ, IsScaledPullback ((u : ℤ_[p]) ^ j) (σ ∘ ·) φ ψ → o' (σ x) k φ = o x k ψ
def IsInvariantVanishingOn {X I R : Type} [Zero R] (τ : I → X → X) (Z : Set X) (φ : X → R) : Prop := (∀ i t, φ (τ i t) = φ t) ∧ ∀ t ∈ Z, φ t = 0
def IsMeasureOnAdaptedFunctions {X I : Type} [TopologicalSpace X] (τ : I → X → X) (Z : Set X) (m : TestFunctionFunctional p X) : Prop :=
  (∀ k (φ ψ : LocallyConstant X (ZMod (p ^ k))), IsInvariantVanishingOn τ Z φ → IsInvariantVanishingOn τ Z ψ → m k (φ + ψ) = m k φ + m k ψ) ∧
    ∀ k k' (θ : ZMod (p ^ k) →+ ZMod (p ^ k')) (φ : LocallyConstant X _) ψ, IsInvariantVanishingOn τ Z φ → (∀ t, ψ t = θ (φ t)) → m k' ψ = θ (m k φ)
variable {g n : ℕ} (S : ProPSurfaceGroup p g n F)
def IsCoboundaryOnCusps (o : F → TestFunctionFunctional p (Fin j → F)) : Prop := ∀ i k (φ : LocallyConstant (Fin j → F) (ZMod (p ^ k))),
  (∀ t, φ (MulAut.conj (S.c i (ofAdd 1)) ∘ t) = φ t) → o (S.c i (ofAdd 1)) k φ = 0
def SubgroupOrCuspTuples (U : Subgroup F) (j : ℕ) : Set (Fin j → F) := {t | (∀ a, t a ∈ U) ∨ ∃ i y, ∀ a, ∃ s, t a = y * S.c i s * y⁻¹}
def IsCompactMarkedAutGroup {G : Type} [Group G] [TopologicalSpace G] (χ : G →* ℤ_[p]ˣ) (ac : G →* MulAut F) (N : Subgroup G) : Prop := Continuous χ ∧
  (Continuous fun z : G × F => ac z.1 z.2) ∧ (∀ x, S.HasCuspExponent (ac x) (χ x)) ∧ N.Normal ∧ IsClosed (N : Set G) ∧ N.map ac = MulAut.conj.range
end
def ShuffleVanishingIsLieForm : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : Type) [Fintype Y] (j : ℕ) (m : (Fin (j + 1) → Y) → ℤ_[p]),
  (∀ a, 0 < a → a < j + 1 → ∀ φ : (Fin (j + 1) → Y) → ℤ_[p], ∑ t, m t * ∑ π ∈ BlockShuffles (j + 1) a, φ (t ∘ π) = 0) →
  (∑ t, m t • (List.ofFn fun i => FreeAlgebra.ι ℤ_[p] (t i)).prod) ∈ Submodule.span ℤ_[p]
    (Set.range fun t : Fin (j + 1) → Y => (List.ofFn fun i : Fin j => FreeAlgebra.ι ℤ_[p] (t i.succ)).foldl (fun a b => a * b - b * a) (FreeAlgebra.ι ℤ_[p] (t 0)))
def FiltrationBracketsExactImage : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F), ∃ Λ : KernelMeasureFiltration A, (∀ j (m : TestFunctionFunctional p (Fin (j + 1) → F)), IsPadicMeasure₂ m → (KillsShuffles m ↔ ∃ f ∈ Λ.H (j + 1), Λ.pr (j + 1) f = m)) ∧
  (∀ j, ∀ f ∈ Λ.H (j + 1), ∀ (u : ℤ_[p]) k (φ : LocallyConstant (Fin (j + 2) → F) (ZMod (p ^ k))) (ψ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))), (∀ t, ψ t = φ (Fin.snoc t 1) - φ (Fin.cons 1 t)) →
    Λ.pr (j + 2) (f * A.c u * f⁻¹ * (A.c u)⁻¹) k φ = PadicInt.toZModPow k u * Λ.pr (j + 1) f k ψ) ∧
  (∀ j, ∀ f ∈ Λ.H (j + 2), ∃ γ ∈ Λ.H (j + 1), ∀ k (φ : LocallyConstant (Fin (j + 2) → F) (ZMod (p ^ k))), (∀ (x : F) t, φ (x • t) = φ t) →
    Λ.pr (j + 2) f k φ = Λ.pr (j + 2) (γ * A.c 1 * γ⁻¹ * (A.c 1)⁻¹) k φ) ∧
  ∀ (S : ProPSurfaceGroup p g n F) (x y : Fin g → P) (z : Fin (n + 1) → P) (u : ℤ_[p]ˣ) (j : ℕ), (∀ i, A.φ (x i) = S.a i) → (∀ i, A.φ (y i) = S.b i) →
    (∀ i, A.φ (z i.castSucc) = S.c i (ofAdd 1)) → (∃ q ∈ A.N, z (Fin.last n) = q * A.c u * q⁻¹) → rel x y z ∈ Λ.H (j + 1) →
    (∀ k (φ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))), (∀ (s : F) t, φ (s • t) = φ t) → Λ.pr (j + 1) (rel x y z) k φ = 0) →
    ∃ (a b : Fin g → P) (c : Fin (n + 1) → P), (∀ i, a i ∈ Λ.H (j + 1) ∧ b i ∈ Λ.H (j + 1)) ∧ (∀ i, c i ∈ Λ.H (j + 1)) ∧
      rel (fun i => a i * x i) (fun i => b i * y i) (fun i => c i * z i * (c i)⁻¹) = 1
def MarkedAutomorphismsLift : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F) (S : ProPSurfaceGroup p g n F) (σ : MulAut F) (u : ℤ_[p]ˣ), Continuous σ → S.HasCuspExponent σ u →
  (∀ i, IsConj (S.c i (ofAdd 1)) (A.φ (A.T.c i.castSucc (ofAdd 1)))) → ∃ β, A.IsLastCuspAutomorphism (β, σ, u)
def TwoFibresIsomorphic : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E B' P E' B'' P' E'' : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E] [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] [Group P'] [TopologicalSpace P'] [Pf P'] [Group E''] [TopologicalSpace E''] [Pf E''] [Group B'] [TopologicalSpace B'] [Group B''] [TopologicalSpace B'']
  (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (r : B' →* E) (r' : B'' →* E) (A : AddedCusp M r P E') (A' : AddedCusp M r' P' E''), 2 < 2 * g + n → ∃ α, IsAddedCuspEquivariantIso A A' (fun _ => 1) ⊥ α
def ExactImageCompactModel : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F), ∃ (B : Subgroup (MulAut P × MulAut F × ℤ_[p]ˣ))
  (Γ : MeasureFilteredGroup₂ (((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)).comp B.subtype) (((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)).comp B.subtype))
  (_ : TopologicalSpace B) (_ : Pf B), (∀ b, b ∈ B ↔ A.IsLastCuspAutomorphism b) ∧ (∀ b : B, (∀ j, b ∈ Γ.H j) ↔ ∃ t, b.1 = (MulAut.conj (A.c t), 1, 1)) ∧
  (Continuous fun z : B × P => z.1.1.1 z.2) ∧ (Continuous fun b : B => b.1.2.2) ∧ (∀ j, IsClosed (Γ.H j : Set B)) ∧
  (∀ (Z : Type) [TopologicalSpace Z] (β : Z → B), (∀ q, Continuous fun z => (β z).1.1 q) → Continuous β) ∧
  (∀ j k φ, IsLocallyConstant fun b : Γ.H j => Γ.pr j b k φ) ∧ ∀ j (m : TestFunctionFunctional p (Fin (j + 1) → F)), IsAutomorphismLeadingTerm m ↔ ∃ b ∈ Γ.H (j + 1), Γ.pr (j + 1) b = m
def NoInvariantFunctional : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F) (j k : ℕ) (m : LocallyConstant (Fin j → F) (ZMod (p ^ k)) →+ ZMod (p ^ k)), 2 < 2 * g + n →
  (∀ (x : F) (φ ψ : LocallyConstant (Fin j → F) (ZMod (p ^ k))), (∀ t, ψ t = φ (MulAut.conj x ∘ t)) → m φ = m ψ) → ∀ φ, φ 1 = 0 → m φ = 0
def SurfaceGroupFunctionalLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F) (j : ℕ) (m : TestFunctionFunctional p (Fin j → F)), 2 < 2 * g + n → M0 m → (∀ x : F, ∃ o, IsAutomorphismLeadingTerm o ∧ Bd 1 (MulAut.conj x ∘ ·) o m) → IsAutomorphismLeadingTerm m
def CocycleZeroOnStabilisersBounds : Prop := ∀ (G X R : Type) [Group G] [TopologicalSpace G] [Pf G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X] [AddCommGroup R] (z : G × X → R), IsLocallyConstant z →
  (∀ x y t, z (x * y, t) = z (x, y • t) + z (y, t)) → (∀ x t, x • t = t → z (x, t) = 0) → ∃ ξ : X → R, IsLocallyConstant ξ ∧ ∀ x t, z (x, t) = ξ (x • t) - ξ t
def X0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F) (U : OpenSubgroup F), 2 < 2 * g + n → U.toSubgroup.Normal → ∃ (a : ℕ) (z : F × F → ℤ_[p]), Continuous z ∧
  (∀ x y d, z (x * y, d) = z (x, y * d * y⁻¹) + z (y, d)) ∧ ∀ d, d ∉ U → z (d, d) = (p : ℤ_[p]) ^ a
def FreeActionEquivariantMap : Prop := ∀ (G X : Type) [Group G] [TopologicalSpace G] [Pf G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X] (U : OpenSubgroup G),
  (∀ t : X, ∃ y : G, ∀ x : G, x • y • t = y • t → x ∈ U) → ∃ θ : X → G ⧸ U.toSubgroup, IsLocallyConstant θ ∧ ∀ (x : G) t, θ (x • t) = x • θ t
def ProfiniteActionLemma1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (G X : Type) [Group G] [TopologicalSpace G] [Pf G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X] (χ : G →* ℤ_[p]ˣ)
  (N : Subgroup G) (Z : Set X) (e : ℕ) (x₀ : G) (m : TestFunctionFunctional p X), Continuous χ → N.Normal → IsClosed (N : Set G) → N ≤ χ.ker → IsClosed Z → (∀ (x : G), ∀ t ∈ Z, x • t ∈ Z) →
  (∀ (x : G) (t : X), t ∉ Z → x • t = t → IsOfFinOrder (χ x)) →
  ¬ IsOfFinOrder (χ x₀) → IsMeasureOnAdaptedFunctions (fun x : N => (x.1 • ·)) Z m → (∀ k (φ : LocallyConstant X _) ψ, IsInvariantVanishingOn (fun x : N => (x.1 • ·)) Z φ → IsScaledPullback ((χ x₀ : ℤ_[p]) ^ e) (x₀ • ·) φ ψ → m k φ = m k ψ) →
  ∀ k (φ : LocallyConstant X _), IsInvariantVanishingOn (fun x : N => (x.1 • ·)) Z φ → m k φ = 0
def CompactSpaceProfiniteGroupLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (G X : Type) [Group G] [TopologicalSpace G] [Pf G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X] (χ : G →* ℤ_[p]ˣ)
  (N : Subgroup G) (Z : Set X) (e : ℕ) (W : Type) (J : W → Subgroup G) (w₀ : W) (m : G → TestFunctionFunctional p X), ArithmeticCharacterCondition χ J → N.Normal → IsClosed (N : Set G) → N ≤ χ.ker → IsClosed Z → (∀ (x : G), ∀ t ∈ Z, x • t ∈ Z) →
  (∀ (x : G) (t : X), t ∉ Z → x • t = t → IsOfFinOrder (χ x)) →
  (∀ x, IsMeasureOnAdaptedFunctions (fun x : N => (x.1 • ·)) Z (m x)) → (∀ k (φ : LocallyConstant X _), IsInvariantVanishingOn (fun x : N => (x.1 • ·)) Z φ → IsLocallyConstant fun x => m x k φ) →
  (∀ x y k (φ : LocallyConstant X _) ψ, IsInvariantVanishingOn (fun x : N => (x.1 • ·)) Z φ → IsScaledPullback ((χ x : ℤ_[p]) ^ e) (x • ·) φ ψ → m (x * y) k φ = m x k φ + m y k ψ) →
  (∀ w, ∃ a, IsMeasureOnAdaptedFunctions (fun x : N => (x.1 • ·)) Z a ∧ ∀ x ∈ J w, ∀ k (φ : LocallyConstant X _) ψ, IsInvariantVanishingOn (fun x : N => (x.1 • ·)) Z φ → IsScaledPullback ((χ x : ℤ_[p]) ^ e) (x • ·) φ ψ → m x k φ = a k φ - a k ψ) →
  (∀ x ∈ J w₀, ∀ k (φ : LocallyConstant X _), IsInvariantVanishingOn (fun x : N => (x.1 • ·)) Z φ → m x k φ = 0) → ∀ x k (φ : LocallyConstant X _), IsInvariantVanishingOn (fun x : N => (x.1 • ·)) Z φ → m x k φ = 0
def ObstructionMeasureOnOrbits : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F) (j : ℕ), 2 < 2 * g + n →
  ∃ μ : Subgroup F → (F → TestFunctionFunctional p (Fin (j + 1) → F)) → TestFunctionFunctional p (Fin (j + 1) → F), (∀ U : Subgroup F, IsOpen (U : Set F) → U.Normal →
    (∀ o, Zce o → IsCoboundaryOnCusps S o → IsMeasureOnAdaptedFunctions (fun x : F => (MulAut.conj x ∘ ·)) (SubgroupOrCuspTuples S U _) (μ U o)) ∧ ∀ k (φ : LocallyConstant _ (ZMod (p ^ k))), IsInvariantVanishingOn (fun x : F => (MulAut.conj x ∘ ·)) (SubgroupOrCuspTuples S U _) φ →
      (∃ (l : ℕ) (x : Fin l → F) (ψ : Fin l → LocallyConstant _ (ZMod (p ^ k))), (∀ t, ∑ i, (ψ i (MulAut.conj (x i) ∘ t) - ψ i t) = 0) ∧
        ∀ o, μ U o k φ = ∑ i, o (x i) k (ψ i)) ∧
      ∀ (σ : MulAut F) (u : ℤ_[p]ˣ) o o' ψ, Continuous σ → S.HasCuspExponent σ u → U.map σ.toMonoidHom = U → Zce o → IsCoboundaryOnCusps S o → IsScaledTransportOf σ u o o' →
        IsScaledPullback ((u : ℤ_[p]) ^ j) (σ ∘ ·) φ ψ → μ U o' k φ = μ U o k ψ) ∧
    ∀ o, Zce o → IsCoboundaryOnCusps S o → (∀ V : OpenSubgroup F, ∃ U ≤ V.toSubgroup, IsOpen (U : Set F) ∧ U.Normal ∧
      ∀ k (φ : LocallyConstant _ (ZMod (p ^ k))), IsInvariantVanishingOn (fun x : F => (MulAut.conj x ∘ ·)) (SubgroupOrCuspTuples S U _) φ → μ U o k φ = 0) → IsMeasureCoboundary₂ o
def FixedClassVanishing : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F) (j : ℕ) (G : Type) [Group G] [TopologicalSpace G] [Pf G]
  (χ : G →* ℤ_[p]ˣ) (ac : G →* MulAut F) (N : Subgroup G) (x : G) (o o' : F → TestFunctionFunctional p (Fin (j + 1) → F)), 2 < 2 * g + n → IsCompactMarkedAutGroup S χ ac N →
  ¬ IsOfFinOrder (χ x) → Zce o → IsScaledTransportOf (ac x) (χ x) o o' → IsMeasureCoboundary₂ (o - o') → IsMeasureCoboundary₂ o
def MarkedAutomorphismMainLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F) (j : ℕ) (G W : Type) [Group G] [TopologicalSpace G] [Pf G]
  (χ : G →* ℤ_[p]ˣ) (ac : G →* MulAut F) (N : Subgroup G) (J : W → Subgroup G) (w₀ : W) (o : G → F → TestFunctionFunctional p (Fin (j + 1) → F)), 2 < 2 * g + n → ArithmeticCharacterCondition χ J → IsCompactMarkedAutGroup S χ ac N →
  (∀ w, N ≤ J w) → (∀ x, Zce (o x)) → (∀ f k φ, IsLocallyConstant fun x => o x f k φ) →
  (∀ x y, IsScaledTransportOf (ac x) (χ x) (o y) (o (x * y) - o x)) → (∀ w, ∃ δ, Zce δ ∧ ∀ x ∈ J w, ∃ δ', IsScaledTransportOf (ac x) (χ x) δ δ' ∧ IsMeasureCoboundary₂ (o x - (δ - δ'))) →
  (∀ x ∈ J w₀, IsMeasureCoboundary₂ (o x)) → ∀ x, IsMeasureCoboundary₂ (o x)
end ProPGrothendieck.CuspidalExtension
