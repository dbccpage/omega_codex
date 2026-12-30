import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Statement
namespace AbsoluteGrothendieck.SenOperatorTraceBound
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def bw {F : Type} [Group F] {R : ℕ} (b : Fin R → (⊤ : Subgroup F)) (w : List (Fin R)) : List F :=
  w.map fun i => (b i : F)
def AA {F : Type} [Group F] {R : ℕ} (b : Fin R → (⊤ : Subgroup F)) (μ : F → List (Fin R) → ℤ_[p])
    (t : MulAut F) (w w' : List (Fin R)) : ℤ_[p] :=
  dif ((bw b w').map t) fun y => μ y w
open scoped Classical in
def ScaledWordBasisMatrix {K : Type} [Field K] [MulSemiringAction (padicInertiaSubgroup p) K] (ι : ℤ_[p] →+* K) (c : K)
    {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] (ρ : H0 →* MulAut F) {R : ℕ}
    (b : Fin R → (⊤ : Subgroup F)) (μ : F → List (Fin R) → ℤ_[p]) (σ : padicInertiaSubgroup p)
    (w w' : List (Fin R)) : K :=
  if h : σ ∈ H0 then ι (AA p b μ (ρ ⟨σ, h⟩) w w') * c ^ w.length / (σ • c) ^ w'.length else 0

def MagnusCoordinateDifferences : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] (R : ℕ)
    (b : Fin R → (⊤ : Subgroup F)) (μ : F → List (Fin R) → ℤ_[p]), IsMagnusSeries₂ p b μ →
    (∀ (l : List F) (w : List (Fin R)) (y : F), w.length < l.length →
      dif l (fun z => μ (z * y) w) = 0) ∧
    ∀ w w' : List (Fin R), dif (bw b w') (fun y => μ y w) = if w = w' then 1 else 0
def PolynomialFunctionStatement : Prop := MagnusCoordinateDifferences p ∧ ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (R : ℕ)
    (b : Fin R → (⊤ : Subgroup F)) (μ : F → List (Fin R) → ℤ_[p]), ProP p F → IsFreeProPBasis p ⊤ R b →
    IsMagnusSeries₂ p b μ →
    Dense ((Submonoid.closure (Set.range fun i => (b i : F)) : Submonoid F) : Set F) ∧
    ∀ (K : Type) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] (ι : ℤ_[p] →+* K),
      Continuous ι → ∀ (n : ℕ) (f : F → K), Continuous f →
      (∀ w : List (Fin R), n < w.length → dif (bw b w) f = 0) →
      ∀ y, f y = ∑ w : W0 R n, ι (μ y w.1) * dif (bw b w.1) f
def MagnusExpansion : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (R : ℕ)
    (b : Fin R → (⊤ : Subgroup F)) (μ : F → List (Fin R) → ℤ_[p]), ProP p F → IsFreeProPBasis p ⊤ R b →
    IsMagnusSeries₂ p b μ → ∀ f : F → ℤ_[p], Continuous f →
      Tendsto (fun w : List (Fin R) => dif (bw b w) f) cofinite (𝓝 0) →
      (∀ y, HasSum (fun w : List (Fin R) => μ y w * dif (bw b w) f) (f y)) ∧
      ∀ l : List F, HasSum (fun w : List (Fin R) => dif l (fun y => μ y w) * dif (bw b w) f) (dif l f)
def WordMatrixIntegralCocycle : Prop := PolynomialFunctionStatement p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup F)) (μ : F → List (Fin R) → ℤ_[p]), IsFreeProPContinuousAction p H0 F ρ b → IsMagnusSeries₂ p b μ →
    ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [MulSemiringAction (padicInertiaSubgroup p) K]
      (ι : ℤ_[p] →+* K) (c : K), (∀ (σ : padicInertiaSubgroup p) (x : K), ‖σ • x‖ = ‖x‖) →
      (Continuous fun σ : padicInertiaSubgroup p => σ • c) → (∀ z, ‖ι z‖ ≤ ‖z‖) →
      (∀ (σ : padicInertiaSubgroup p) (z : ℤ_[p]), σ • ι z = ι z) → 0 < ‖c‖ → ‖c‖ < 1 →
      isIntegralContinuousCocycle p H0 (ScaledWordBasisMatrix p ι c ρ b μ)
def WordDerivativeNormBound : Prop := WordMatrixIntegralCocycle p → PolynomialFunctionStatement p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup F)) (μ : F → List (Fin R) → ℤ_[p]), IsFreeProPContinuousAction p H0 F ρ b → IsMagnusSeries₂ p b μ →
    ∃ c0 : ℝ, ∀ n : ℕ, ∃ c : ℂ_[p], 0 < ‖c‖ ∧ ‖c‖ < 1 ∧ (p : ℝ)⁻¹ ≤ ‖c‖ ^ (p ^ n) ∧
      (∀ σ ∈ H0, isNullColMatrix (ScaledWordBasisMatrix p (rankOneBaseCp p).ι c ρ b μ σ)) ∧
      ∃ Th : List (Fin R) → List (Fin R) → ℂ_[p], isNullColMatrix Th ∧
        matrixSupNorm Th ≤ (p : ℝ) ^ ((n : ℝ) + c0) ∧ isSenDerivMatrix p H0 (ScaledWordBasisMatrix p (rankOneBaseCp p).ι c ρ b μ) Th
def DerivativeNaturalityBoundedMap : Prop := ∀ (I J : Type) [Fintype J] (H H1 H2 : Subgroup (padicInertiaSubgroup p))
    (V : padicInertiaSubgroup p → I → I → ℂ_[p]) (V' : padicInertiaSubgroup p → J → J → ℂ_[p]) (Th : I → I → ℂ_[p])
    (Θ : J → J → ℂ_[p]) (L : J → I → ℂ_[p]) (C : ℝ), IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H1 → H ≤ H2 →
    (∀ j i, ‖L j i‖ ≤ C) → isNullColMatrix Th → (∀ σ ∈ H, isNullColMatrix (V σ) ∧
      ∀ j i, ∑' i', L j i' * V σ i' i = ∑ j', V' σ j j' * σ • L j' i) →
    isSenDerivMatrix p H1 V Th → isSenDerivMatrix p H2 V' Θ → ∀ u : I → ℂ_[p], tendstoZeroCofinite p u →
      ∀ j, ∑ j', Θ j j' * ∑' i, L j' i * u i = ∑' i, L j i * infiniteMatrixMulVec p Th u i
def AugmentationPowerInclusion : Prop := ∀ (F : Type) [Group F] (V : Subgroup F) [V.Normal] (e h j : ℕ), V.index = p ^ e →
    ∃ C : ℕ, 0 < C ∧ ∀ (k : ℕ) (N : Subgroup F) (s : Fin h → F), N.Normal → N ≤ V → (∀ i, s i ∈ V) →
      V ≤ Subgroup.closure (Set.range s) ⊔ N → (∀ u ∈ V, ∀ v ∈ V, u * v * u⁻¹ * v⁻¹ ∈ N) →
      (∀ v ∈ V, v ^ p ^ k ∈ N) → ∀ f : F → ℤ_[p],
      (∀ l : List F, (∀ v ∈ l, v ∈ N) → l.length = j + 1 → ∀ y, dif l (fun z => f (z * y)) = 0) →
      ∀ (a : ℕ) (l : List F), a * (C * p ^ k) ≤ l.length → (p : ℤ_[p]) ^ a ∣ dif l f
def CoordinatesContinuousSmallSpan : Prop := AugmentationPowerInclusion p → PolynomialFunctionStatement p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (R0 : ℕ)
    (b0 : Fin R0 → (⊤ : Subgroup F)) (μ0 : F → List (Fin R0) → ℤ_[p]) (V : Subgroup F) (j : ℕ),
    ProP p F → IsFreeProPBasis p ⊤ R0 b0 → IsMagnusSeries₂ p b0 μ0 → V.Normal → IsOpen (V : Set F) →
    ∃ C : ℕ, 0 < C ∧ ∀ (k : ℕ) (N : Subgroup F) [N.Normal] [Fintype (F ⧸ N)] [DecidableEq (F ⧸ N)],
      (∀ v, v ∈ N ↔ v ∈ V ∧ ∀ l, IsHom p V l → (p : ℤ_[p]) ^ k ∣ l v) →
      ∀ (R : ℕ) (b : Fin R → (⊤ : Subgroup N)) (μ : N → List (Fin R) → ℤ_[p])
        (ν : F → (F ⧸ N) × W0 R j → ℤ_[p]), IsFreeProPBasis p ⊤ R b → IsMagnusSeries₂ p b μ →
      (∀ (v : N) (q q' : F ⧸ N) (w : W0 R j), ν (v * q.out) (q', w) = if q = q' then μ v w.1 else 0) →
      (∀ i, Continuous fun y => ν y i) ∧
      (∀ (a : ℕ) (l : List F) i, a * (C * p ^ k) ≤ l.length → (p : ℤ_[p]) ^ a ∣ dif l fun y => ν y i) ∧
      Submodule.span ℤ_[p] (Set.range ν) = ⊤
def BoundFromParts₂ : Prop := PolynomialFunctionStatement p → MagnusExpansion p → DerivativeNaturalityBoundedMap p → WordMatrixIntegralCocycle p → WordDerivativeNormBound p → AugmentationPowerInclusion p →
    CoordinatesContinuousSmallSpan p → BoundStatement p

section
variable {R : ℕ}
abbrev s1 (i : Fin R) : W0 R 4 := ⟨[i], by simp⟩
abbrev s2 (i j : Fin R) : W0 R 4 := ⟨[i, j], by simp⟩
abbrev s3 (i j k : Fin R) : W0 R 4 := ⟨[i, j, k], by simp⟩
abbrev s4 (i j k l : Fin R) : W0 R 4 := ⟨[i, j, k, l], by simp⟩
def ev1 (y : W0 R 4 → ℂ_[p]) (φ : Fin R → ℂ_[p]) : ℂ_[p] := ∑ i, y (s1 i) * φ i
def ev2 (y : W0 R 4 → ℂ_[p]) (φ ψ : Fin R → ℂ_[p]) : ℂ_[p] := ∑ i, ∑ j, y (s2 i j) * (φ i * ψ j)
def ev3 (y : W0 R 4 → ℂ_[p]) (φ ψ χ : Fin R → ℂ_[p]) : ℂ_[p] :=
  ∑ i, ∑ j, ∑ k, y (s3 i j k) * (φ i * ψ j * χ k)
def ev4 (y : W0 R 4 → ℂ_[p]) (φ ψ χ ω : Fin R → ℂ_[p]) : ℂ_[p] :=
  ∑ i, ∑ j, ∑ k, ∑ l, y (s4 i j k l) * (φ i * ψ j * χ k * ω l)
def Low (d : ℕ) (y : W0 R 4 → ℂ_[p]) : Prop := ∀ w : W0 R 4, w.1.length < d → y w = 0
def tt (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) : Module.End ℂ_[p] (W0 R 4 → ℂ_[p]) := (Matrix.of Θ).mulVecLin
def SenFallingFactorialFour (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) : Module.End ℂ_[p] (W0 R 4 → ℂ_[p]) :=
  tt p Θ * (tt p Θ - 1) * (tt p Θ - 2) * (tt p Θ - 3)
def rt (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (φ : Fin R → ℂ_[p]) : Fin R → ℂ_[p] :=
  fun j => ∑ i, φ i * Θ (s1 i) (s1 j)
def th3 (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (φ ψ χ : Fin R → ℂ_[p]) : Fin R → ℂ_[p] :=
  fun i => ev3 p (SenFallingFactorialFour p Θ fun w => if w.1 = [i] then 1 else 0) φ ψ χ
def IsDer (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) : Prop :=
  (∀ x y, tt p Θ (truncMul x y) = truncMul (tt p Θ x) y + truncMul x (tt p Θ y)) ∧ ∀ y, tt p Θ y emptyWord = 0
def IsLowWeightEigenvectorModLength3 (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (z : W0 R 4 → ℂ_[p]) (e : ℂ_[p]) : Prop :=
  (e = 0 ∨ e = 1) ∧ Low p 1 z ∧ Low p 3 (tt p Θ z - e • z)
def Str (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) : Prop :=
  IsDer p Θ ∧ Submodule.span ℂ_[p] {a : Fin R → ℂ_[p] | ∃ z e, IsLowWeightEigenvectorModLength3 p Θ z e ∧ a = fun i => z (s1 i)} = ⊤
def Prim (y : W0 R 4 → ℂ_[p]) : Prop :=
  y emptyWord = 0 ∧ (∀ a b, y (s2 a b) + y (s2 b a) + (if a = b then y (s1 a) else 0) = 0) ∧
    ∀ a b c, y (s3 a b c) + y (s3 b a c) + y (s3 b c a) + (if a = b then y (s2 b c) else 0) +
      (if a = c then y (s2 b c) else 0) = 0
def Sym (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) : Prop :=
  ∀ φ φ' ψ : Fin R → ℂ_[p], rt p Θ φ = 0 → rt p Θ φ' = 0 → ∃ t : W0 R 4 → ℂ_[p],
    (∀ a b c, t (s3 a b c) = (φ a * φ' b + φ' a * φ b) * ψ c) ∧
    t ∈ Submodule.span ℂ_[p] {s : W0 R 4 → ℂ_[p] | (∀ w : W0 R 4, w.1.length = 4 → s w = 0) ∧
      ∃ k : ℤ, ∀ y, ∑ w, s w * tt p Θ y w = (k : ℂ_[p]) * ∑ w, s w * y w}
def Nondeg {n : ℕ} (ξ : Fin n → W0 R 4 → ℂ_[p]) : Prop :=
  (∀ i, ∑ c, ξ c (s1 i) = 0) ∧ ∀ φ : Fin R → ℂ_[p], (∀ c, ev1 p (ξ c) φ = 0) →
    (∀ ψ : Fin R → ℂ_[p], (∀ c, ev1 p (ξ c) ψ = 0) → ev2 p (∑ c, ξ c) φ ψ = 0) → φ = 0
def lg (x : W0 R 4 → ℂ_[p]) : W0 R 4 → ℂ_[p] :=
  x - (1 / 2 : ℂ_[p]) • truncMul x x + (1 / 3 : ℂ_[p]) • truncMul x (truncMul x x) -
    (1 / 4 : ℂ_[p]) • truncMul x (truncMul x (truncMul x x))
end

def DerivationOnGradedPieces : Prop := ∀ (R : ℕ) (Θ : W0 R 4 → W0 R 4 → ℂ_[p]), IsDer p Θ →
    tt p Θ truncOne = 0 ∧ (∀ d y, Low p d y → Low p d (tt p Θ y)) ∧
    (∀ y φ, Low p 1 y → ev1 p (tt p Θ y) φ = ev1 p y (rt p Θ φ)) ∧
    (∀ y φ ψ, Low p 2 y → ev2 p (tt p Θ y) φ ψ = ev2 p y (rt p Θ φ) ψ + ev2 p y φ (rt p Θ ψ)) ∧
    (∀ y φ ψ χ, Low p 3 y → ev3 p (tt p Θ y) φ ψ χ =
      ev3 p y (rt p Θ φ) ψ χ + ev3 p y φ (rt p Θ ψ) χ + ev3 p y φ ψ (rt p Θ χ)) ∧
    ∀ y φ ψ χ ω, Low p 4 y → ev4 p (tt p Θ y) φ ψ χ ω =
      ev4 p y (rt p Θ φ) ψ χ ω + ev4 p y φ (rt p Θ ψ) χ ω + ev4 p y φ ψ (rt p Θ χ) ω +
        ev4 p y φ ψ χ (rt p Θ ω)
def FallingFactorialRaisesLength : Prop := DerivationOnGradedPieces p → ∀ (R : ℕ) (Θ : W0 R 4 → W0 R 4 → ℂ_[p]), Str p Θ →
    (∀ φ, rt p Θ (rt p Θ φ) = rt p Θ φ) ∧ (∀ y, Low p 1 y → Low p 3 (SenFallingFactorialFour p Θ y)) ∧
    (∀ y, Low p 2 y → Low p 4 (SenFallingFactorialFour p Θ y)) ∧ (∀ y, Low p 3 y → (SenFallingFactorialFour p Θ * (tt p Θ - 4)) y = 0) ∧
    (∀ y φ ψ χ, Low p 1 y → ev3 p (SenFallingFactorialFour p Θ y) φ ψ χ = ev1 p y (th3 p Θ φ ψ χ)) ∧
    ∀ φ ψ χ, rt p Θ (th3 p Θ φ ψ χ) =
      th3 p Θ (rt p Θ φ) ψ χ + th3 p Θ φ (rt p Θ ψ) χ + th3 p Θ φ ψ (rt p Θ χ)
def LengthFourPart : Prop := DerivationOnGradedPieces p → FallingFactorialRaisesLength p → ∀ (R : ℕ) (Θ : W0 R 4 → W0 R 4 → ℂ_[p]), Str p Θ →
    ∀ φ ψ η ω : Fin R → ℂ_[p], rt p Θ φ = 0 → rt p Θ ψ = 0 → rt p Θ η = η → rt p Θ ω = 0 →
      ∀ y, Low p 2 y → ev4 p ((SenFallingFactorialFour p Θ * (tt p Θ - 4)) y) φ ψ η ω =
        -3 * (ev2 p y (th3 p Θ φ ψ η) ω + ev2 p y φ (th3 p Θ ψ η ω))
def AlgebraicStep : Prop := DerivationOnGradedPieces p → FallingFactorialRaisesLength p → LengthFourPart p →
    ∀ (R n : ℕ) (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (ξ β : Fin n → W0 R 4 → ℂ_[p]), Str p Θ →
    (∀ y, Prim p y → Prim p (tt p Θ y)) → Sym p Θ →
    (∀ c, Low p 1 (ξ c) ∧ Low p 3 (β c) ∧ tt p Θ (ξ c) - ξ c = truncMul (ξ c) (β c) - truncMul (β c) (ξ c)) →
    Nondeg p ξ → ∀ y, Low p 4 (SenFallingFactorialFour p Θ y)
def RelationStatement : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∃ (R : ℕ) (b : Fin R → (⊤ : Subgroup F)), IsFreeProPContinuousAction p H0 F ρ b ∧ ∀ μ, IsMagnusSeries₂ p b μ →
      Nondeg p fun c => lg p (mu0 p μ 4 (x c) - truncOne)
def CuspProperty : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup F)) (μ : F → List (Fin R) → ℤ_[p]), IsFreeProPContinuousAction p H0 F ρ b → IsMagnusSeries₂ p b μ →
    ∀ Θ, Der p ρ μ 4 (fun _ => 1) (fun _ => 1) Θ → ∀ (f : H0 → F) (z : F), Coc p ρ f → TwistActsByCharacterPower p ρ f z →
      Tr p ρ μ ⊤ f 1 → ∃ (ξ β : W0 R 4 → ℂ_[p]) (γ : Fin R → ℂ_[p]), Low p 1 ξ ∧ Low p 3 β ∧
        tt p Θ ξ - ξ = truncMul ξ β - truncMul β ξ ∧ (∀ i, ξ (s1 i) = lg p (mu0 p μ 4 z - truncOne) (s1 i)) ∧
        ∀ i j, ξ (s2 i j) = lg p (mu0 p μ 4 z - truncOne) (s2 i j) + ξ (s1 i) * γ j - γ i * ξ (s1 j)
def DerivationWithEigenvectors : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ →
    ∀ c, AtCusp p ρ (x c) → ∀ (R : ℕ) (b : Fin R → (⊤ : Subgroup F))
      (μ : F → List (Fin R) → ℤ_[p]), IsFreeProPContinuousAction p H0 F ρ b → IsMagnusSeries₂ p b μ →
      ∀ Θ, Der p ρ μ 4 (fun _ => 1) (fun _ => 1) Θ → Str p Θ
def PrimitivityStatement : Prop := PolynomialFunctionStatement p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup F)) (μ : F → List (Fin R) → ℤ_[p]), IsFreeProPContinuousAction p H0 F ρ b → IsMagnusSeries₂ p b μ →
    ∀ Θ, Der p ρ μ 4 (fun _ => 1) (fun _ => 1) Θ → ∀ y, Prim p y → Prim p (tt p Θ y)
def CovectorEigenform : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (H H' : Subgroup (padicInertiaSubgroup p))
    (B : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p]) (s : I → ℂ_[p]) (k : ℤ), p ≠ 2 →
    IsOpen (H' : Set (padicInertiaSubgroup p)) → H' ≤ H → isSenDerivMatrix p H (repMatrixComplexPadic p B) Θ →
    (∀ σ ∈ H', ∀ j', ∑ j, s j * repMatrixComplexPadic p B σ j j' = cyclotomicCharPow p σ k * (σ • s j')) →
    ∀ j', ∑ j, s j * Θ j j' = (k : ℂ_[p]) * s j'
def InertiaSubgroupProperty : Prop := PolynomialFunctionStatement p → CovectorEigenform p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup F)) (μ : F → List (Fin R) → ℤ_[p]), IsFreeProPContinuousAction p H0 F ρ b → IsMagnusSeries₂ p b μ →
    homSpannedByWeightsZeroOne p H0 F ρ → Spd p ρ {f | IsJetFunctional p ⊤ 3 f ∧ KillsWeightOneIdeal p ρ ⊤ f} →
    ∀ Θ, Der p ρ μ 4 (fun _ => 1) (fun _ => 1) Θ → Sym p Θ
def FinalStep : Prop := PolynomialFunctionStatement p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup F)) (μ : F → List (Fin R) → ℤ_[p]), IsFreeProPContinuousAction p H0 F ρ b → IsMagnusSeries₂ p b μ →
    ∀ Θ, Der p ρ μ 4 (fun _ => 1) (fun _ => 1) Θ → (∀ y, Low p 4 (SenFallingFactorialFour p Θ y)) →
      Spd p ρ {f | Continuous f ∧ f 1 = 0 ∧ ∀ l : List F, l.length = 4 → dif l f = 0}
end
end AbsoluteGrothendieck.SenOperatorTraceBound
