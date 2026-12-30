import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules
namespace AbsoluteGrothendieck.SenOperatorOnFunctions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Dat {X I : Type} [Fintype I] [DecidableEq I] (a : padicInertiaSubgroup p → X → X) (H : Subgroup (padicInertiaSubgroup p))
    (ν : X → I → ℤ_[p]) (B : padicInertiaSubgroup p → Matrix I I ℤ_[p]) : Prop :=
  IsOpen (H : Set (padicInertiaSubgroup p)) ∧ isContinuousPadicRep p H B ∧
    ∀ σ ∈ H, ∀ (y : X) (i : I), ν (a σ y) i = ∑ i', B σ i i' * ν y i'
def co {X I : Type} [Fintype I] (d : I → ℂ_[p]) (ν : X → I → ℤ_[p]) : X → ℂ_[p] :=
  fun y => ∑ i, d i * padicIntToComplexPadic p (ν y i)
def IsSen {X : Type} (a : padicInertiaSubgroup p → X → X) (T : Module.End ℂ_[p] (X → ℂ_[p])) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (padicInertiaSubgroup p)) (ν : X → I → ℤ_[p])
    (B : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p]), Dat p a H ν B →
    isSenDerivMatrix p H (repMatrixComplexPadic p B) Θ → ∀ d : I → ℂ_[p], T (co p d ν) = co p (fun i' => ∑ i, d i * Θ i i') ν
def Fn {X : Type} (a : padicInertiaSubgroup p → X → X) : Set (X → ℂ_[p]) :=
  {f | ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (H : Subgroup (padicInertiaSubgroup p)) (ν : X → I → ℤ_[p])
    (B : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (d : I → ℂ_[p]), Dat p a H ν B ∧ f = co p d ν}
def WtA {X : Type} (a : padicInertiaSubgroup p → X → X) (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (f : X → ℂ_[p]) : Prop :=
  ∀ σ ∈ H, ∀ y : X, f (a σ y) = cyclotomicCharPow p σ k * (σ • f y)
def PP {K N : Type} [Field K] [AddCommGroup N] [Module K N] (T : Module.End K N) : ℕ → Module.End K N
  | 0 => 1
  | n + 1 => (T - (n : Module.End K N)) * PP T n
def IntegerEigenvectorSpan {K N : Type} [Field K] [AddCommGroup N] [Module K N] (T : Module.End K N) (S : Set N) : Submodule K N :=
  Submodule.span K {g | g ∈ S ∧ ∃ k : ℤ, T g = (k : K) • g}

def ReductionProperty : Prop := ∀ (X I : Type) [Fintype I] [DecidableEq I] (a : padicInertiaSubgroup p → X → X) (H : Subgroup (padicInertiaSubgroup p))
    (ν : X → I → ℤ_[p]) (B : padicInertiaSubgroup p → Matrix I I ℤ_[p]), Dat p a H ν B →
    ∃ (m : ℕ) (ν' : X → Fin m → ℤ_[p]) (B' : padicInertiaSubgroup p → Matrix (Fin m) (Fin m) ℤ_[p]) (L : I → Fin m → ℤ_[p]),
      Dat p a H ν' B' ∧ (∀ y i, ν y i = ∑ l, L i l * ν' y l) ∧
      (∀ σ ∈ H, ∀ i l, ∑ l', L i l' * B' σ l' l = ∑ i', B σ i i' * L i' l) ∧
      Submodule.span ℂ_[p] (Set.range fun (y : X) (l : Fin m) => padicIntToComplexPadic p (ν' y l)) = ⊤
def AuxiliaryIntermediateStatement : Prop := p ≠ 2 → ∀ (X : Type) (a : padicInertiaSubgroup p → X → X), ∃ T, IsSen p a T
def InertiaRepresentingMatricesExist : Prop := ∀ (X I : Type) [Fintype I] [DecidableEq I] (a : padicInertiaSubgroup p → X → X) (H : Subgroup (padicInertiaSubgroup p))
    (ν : X → I → ℤ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ τ ∈ H, ∀ y, a (σ * τ) y = a σ (a τ y)) →
    Submodule.span ℤ_[p] (Set.range ν) = ⊤ →
    (∀ y i, Tendsto (fun σ => ν (a σ y) i) (𝓝[(H : Set (padicInertiaSubgroup p))] 1) (𝓝 (ν y i))) →
    (∀ σ ∈ H, ∀ i, ∃ d : I → ℂ_[p], ∀ y, padicIntToComplexPadic p (ν (a σ y) i) = co p d ν y) → ∃ B, Dat p a H ν B
def AlgebraicStep : Prop := p ≠ 2 → ∀ (X : Type) (a : padicInertiaSubgroup p → X → X) (T : Module.End ℂ_[p] (X → ℂ_[p])),
    IsSen p a T → (∃ A : Subalgebra ℂ_[p] (X → ℂ_[p]), (A : Set (X → ℂ_[p])) = Fn p a) ∧
      (∀ f ∈ Fn p a, T f ∈ Fn p a) ∧ ∀ f ∈ Fn p a, ∀ g ∈ Fn p a, T (f * g) = T f * g + f * T g
def WeightVectorIsEigenvector : Prop := p ≠ 2 → ∀ (X : Type) (a : padicInertiaSubgroup p → X → X) (T : Module.End ℂ_[p] (X → ℂ_[p])),
    IsSen p a T → ∀ f ∈ Fn p a, ∀ (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ), IsOpen (H : Set (padicInertiaSubgroup p)) →
      WtA p a H k f → T f = (k : ℂ_[p]) • f
def SenOperatorEquivariance : Prop := p ≠ 2 → ∀ (X X' : Type) (a : padicInertiaSubgroup p → X → X) (a' : padicInertiaSubgroup p → X' → X')
    (T : Module.End ℂ_[p] (X → ℂ_[p])) (T' : Module.End ℂ_[p] (X' → ℂ_[p])) (ι : X' → X)
    (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) → (∀ σ ∈ H, ∀ y, ι (a' σ y) = a σ (ι y)) →
    IsSen p a T → IsSen p a' T' → ∀ f ∈ Fn p a, f ∘ ι ∈ Fn p a' ∧ T' (f ∘ ι) = T f ∘ ι
def EigenSpanSpannedByWeightVectors : Prop := p ≠ 2 → ∀ (X : Type) (a : padicInertiaSubgroup p → X → X) (T : Module.End ℂ_[p] (X → ℂ_[p])),
    IsSen p a T → ∀ (S : Submodule ℂ_[p] (X → ℂ_[p])) (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) →
      FiniteDimensional ℂ_[p] S → (S : Set (X → ℂ_[p])) ⊆ Fn p a →
      (∀ σ ∈ H, ∀ f ∈ S, (fun y => σ⁻¹ • f (a σ y)) ∈ S) → S ≤ IntegerEigenvectorSpan T (S : Set (X → ℂ_[p])) →
      ∃ H' : Subgroup (padicInertiaSubgroup p), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ H ∧
        ∀ f ∈ S, f ∈ Submodule.span ℂ_[p] {f' | f' ∈ S ∧ ∃ k, WtA p a H' k f'}

def SemisimpleFallingFactorialCriterion : Prop := ∀ (K N : Type) [Field K] [CharZero K] [AddCommGroup N] [Module K N] (T : Module.End K N) (n : ℕ),
    (∀ f ∈ IntegerEigenvectorSpan T Set.univ, PP T n (PP T n f) = 0 → PP T n f = 0) ∧
    ∀ S : Submodule K N, (∀ f ∈ S, T f ∈ S) → (∀ f ∈ S, PP T n f = 0) → S ≤ IntegerEigenvectorSpan T (S : Set N)
def FiltrationFromFirstTwoSteps : Prop := ∀ (K N ι : Type) [Field K] [CharZero K] [AddCommGroup N] [Module K N] (T : Module.End K N)
    (D : ι → Module.End K N) (G : ℕ → Submodule K N), G 0 = ⊥ → (∀ b, ∀ f ∈ G b, T f ∈ G b) →
    (∀ b b', ∀ f ∈ G b', f ∈ G (b + 1) ↔ ∀ i, D i f ∈ G b) →
    (∀ b, ∀ f ∈ G b, ∀ i, D i (T f) = T (D i f) + D i f) →
    (∀ f ∈ G 1, PP T 2 f = 0) → (∀ f ∈ G 2, PP T 3 f = 0) → ∀ b, ∀ f ∈ G b, PP T (b + 1) f = 0

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
open Classical in
def ac (σ : padicInertiaSubgroup p) (y : F) : F := if h : σ ∈ H0 then ρ ⟨σ, h⟩ y else y
def Ctx : Prop := GalHyp p H0 F ρ ∧ OnlyWeightsZeroOne p ρ ∧ ∀ V : Subgroup F, IsOpen (V : Set F) →
  ProP p V ∧ ∃ (R : ℕ) (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]),
    IsFreeProPBasis p ⊤ R b ∧ IsMagnusSeries₂ p b μ
def Pol (V : Subgroup F) (j : ℕ) : Set (F → ℂ_[p]) :=
  {f | Continuous f ∧ ∀ l : List F, (∀ v ∈ l, v ∈ V) → l.length = j → ∀ y, dif l (fun z => f (z * y)) = 0}
def dy (V : Subgroup F) (f : F → ℂ_[p]) (y : F) : V → ℂ_[p] := fun v => f (v * y) - f v
open Classical in
def xt (V : Subgroup F) (q : F) (m : V → ℂ_[p]) : F → ℂ_[p] :=
  fun y => if h : y * q⁻¹ ∈ V then m ⟨y * q⁻¹, h⟩ else 0
def Mon (V : Subgroup F) (d : ℕ × ℕ) : Set (V → ℂ_[p]) :=
  {h | ∃ l0 l1 : List (V → ℂ_[p]), l0.length = d.1 ∧ l1.length = d.2 ∧ (∀ φ ∈ l0, φ ∈ HomsOfWeight₂ p ρ V 0) ∧
    (∀ ψ ∈ l1, ψ ∈ HomsOfWeight₂ p ρ V 1) ∧ h = l0.prod * l1.prod}
def BidegreeProductSpan (V : Subgroup F) (D : Set (ℕ × ℕ)) : Submodule ℂ_[p] (V → ℂ_[p]) :=
  Submodule.span ℂ_[p] {h | ∃ d ∈ D, h ∈ Mon p ρ V d}
def BidegreeFunctionals (V : Subgroup F) (D : Set (ℕ × ℕ)) : Set (F → ℂ_[p]) :=
  {f | Continuous f ∧ f 1 = 0 ∧ ∀ y, dy p V f y ∈ BidegreeProductSpan p ρ V D}
def exponentBidegree {R : ℕ} (w : Fin R → ℕ) (s : Fin R →₀ ℕ) : ℕ × ℕ :=
  (∑ i, if w i = 0 then s i else 0, ∑ i, if w i = 0 then 0 else s i)
def Frame (V : Subgroup F) (H : Subgroup (padicInertiaSubgroup p)) {R : ℕ} (x : Fin R → V → ℂ_[p]) (w : Fin R → ℕ) : Prop :=
  IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H V ∧
  (∀ i, w i ≤ 1 ∧ isCyclotomicEigenHom p ρ V H (w i : ℤ) (x i)) ∧
  (∀ φ, isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p] (Set.range x)) ∧
  (∀ Φ : MvPolynomial (Fin R) ℂ_[p], (∀ v : V, MvPolynomial.eval (fun i => x i v) Φ = 0) → Φ = 0) ∧
  ∀ (D : Set (ℕ × ℕ)) (h : V → ℂ_[p]), h ∈ BidegreeProductSpan p ρ V D ↔ ∃ Φ : MvPolynomial (Fin R) ℂ_[p],
    (∀ s ∈ Φ.support, exponentBidegree w s ∈ D) ∧ ∀ v : V, h v = MvPolynomial.eval (fun i => x i v) Φ
end

def TotalDegreeBelow (j : ℕ) : Set (ℕ × ℕ) := {d | d.1 + d.2 < j}
def TotalAndWeightOneDegreeBelow (j b : ℕ) : Set (ℕ × ℕ) := {d | d.1 + d.2 < j ∧ d.2 < b}
def D2 (j i : ℕ) : Set (ℕ × ℕ) := {d | d.1 + d.2 < j ∧ (d.2 = 0 ∨ (d.2 = 1 ∧ d.1 < i))}
def auxiliaryTransform (k : ℕ) (D : Set (ℕ × ℕ)) : Set (ℕ × ℕ) := {d | (if k = 0 then (d.1 + 1, d.2) else (d.1, d.2 + 1)) ∈ D}

def CappedGroupContext : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c : Fin n, AtCusp p ρ (x c) → Ctx p ρ
def MagnusExpansion : Prop := ∀ (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
    [TotallyDisconnectedSpace V] (R : ℕ) (b : Fin R → (⊤ : Subgroup V)), ProP p V → IsFreeProPBasis p ⊤ R b →
    (∀ K : Set V, IsClosed K → 1 ∈ K → (∀ v ∈ K, ∀ r, v * (b r : V) ∈ K) → K = Set.univ) ∧
    (∀ K : Set V, IsClosed K → 1 ∈ K → (∀ v ∈ K, ∀ r, (b r : V) * v ∈ K) → K = Set.univ) ∧
    ∀ μ : V → List (Fin R) → ℤ_[p], IsMagnusSeries₂ p b μ → ∀ j : ℕ,
      (∀ g : V → ℂ_[p], Continuous g → (∀ l : List V, l.length = j + 1 → dif l g = 0) → ∀ v,
        g v = ∑ s : W0 R j, dif (s.1.map fun r => (b r : V)) g * padicIntToComplexPadic p (μ v s.1)) ∧
      (∀ s : List (Fin R), s.length ≤ j → ∀ l : List V, l.length = j + 1 → ∀ y,
        dif l (fun z => padicIntToComplexPadic p (μ (z * y) s)) = 0) ∧
      Submodule.span ℤ_[p] (Set.range fun (v : V) (s : W0 R j) => μ v s.1) = ⊤
def CompletedGroupRingCoordinates : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ (V : Subgroup F) [V.Normal] [Fintype (F ⧸ V)] [DecidableEq (F ⧸ V)], IsOpen (V : Set F) →
    ∀ (R : ℕ) (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]), IsFreeProPBasis p ⊤ R b → IsMagnusSeries₂ p b μ →
    ∀ j : ℕ, ∃ (ν : F → (F ⧸ V) × W0 R j → ℤ_[p]) (H : Subgroup (padicInertiaSubgroup p)) (B : padicInertiaSubgroup p → Matrix _ _ ℤ_[p]),
      (∀ (v : V) (q q' : F ⧸ V) w, ν (v * q.out) (q', w) = if q = q' then μ v w.1 else 0) ∧
      H ≤ H0 ∧ Dat p (ac p ρ) H ν B ∧ (∀ d, co p d ν ∈ Pol p V (j + 1)) ∧
      ∀ f ∈ Pol p V (j + 1), ∃ d, f = co p d ν ∧ ∀ C : ℝ, (∀ y, ‖f y‖ ≤ C) → ∀ i, ‖d i‖ ≤ C
def PolyDifferenceFiniteDim : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), Ctx p ρ → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ,
      (∀ f ∈ Pol p V j, f ∈ Fn p (ac p ρ) ∧ T f ∈ Pol p V j ∧ (f 1 = 0 → T f 1 = 0)) ∧
      ∃ S : Submodule ℂ_[p] (F → ℂ_[p]), FiniteDimensional ℂ_[p] S ∧ (S : Set (F → ℂ_[p])) = Pol p V j
def FunctionNormBound : Prop := BoundStatement p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), Ctx p ρ → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ, ∃ c : ℝ, ∀ k : ℕ, ∃ N : Subgroup F, N.Normal ∧ IsOpen (N : Set F) ∧ N ≤ V ∧
      (∀ v ∈ N, ∀ l, IsHom p V l → (p : ℤ_[p]) ^ k ∣ l v) ∧
      ∀ h ∈ Pol p N j, ∀ C : ℝ, (∀ y, ‖h y‖ ≤ C) → ∀ y, ‖T h y‖ ≤ (p : ℝ) ^ ((k : ℝ) + c) * C
def HomSmallOnLevel : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (v : V),
      (∀ l, IsHom p V l → (p : ℤ_[p]) ^ k ∣ l v) → ‖φ v‖ ≤ C * (p : ℝ) ^ (-(k : ℝ))
def FrameExists : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∃ (H : Subgroup (padicInertiaSubgroup p)) (R : ℕ) (x : Fin R → V → ℂ_[p]) (w : Fin R → ℕ), Frame p ρ V H x w
def BidegreeSpaceBasicProperties : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) →
      (∀ D : Set (ℕ × ℕ), D.Finite → FiniteDimensional ℂ_[p] (BidegreeProductSpan p ρ V D)) ∧
      (∀ D, ∀ h ∈ BidegreeProductSpan p ρ V D, Continuous h) ∧
      (∀ D D', BidegreeProductSpan p ρ V D ⊓ BidegreeProductSpan p ρ V D' = BidegreeProductSpan p ρ V (D ∩ D')) ∧
      (∀ D, IsLowerSet D → ∀ h ∈ BidegreeProductSpan p ρ V D, ∀ u : V, (fun v => h (v * u)) ∈ BidegreeProductSpan p ρ V D) ∧
      (∀ d, ∀ h ∈ Mon p ρ V d, ∀ u : V, (fun v => h (v * u) - h v) ∈ BidegreeProductSpan p ρ V {d' | d' < d}) ∧
      (∀ (N : Subgroup F) (hN : N ≤ V) d, ∀ h ∈ Mon p ρ V d, (fun v : N => h ⟨v, hN v.2⟩) ∈ Mon p ρ N d) ∧
      (∀ j, ∀ h ∈ BidegreeProductSpan p ρ V (TotalDegreeBelow j), ∀ l : List V, l.length = j → dif l h = 0) ∧
      (∀ j, ∀ h ∈ BidegreeProductSpan p ρ V (TotalDegreeBelow j), ∀ q, xt p V q h ∈ Pol p V j) ∧
      (∀ j, BidegreeFunctionals p ρ V (TotalDegreeBelow j) ⊆ Pol p V (j + 1)) ∧
      ∀ D, ∃ S : Submodule ℂ_[p] (F → ℂ_[p]), (S : Set (F → ℂ_[p])) = BidegreeFunctionals p ρ V D
def GaloisActionStep : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      ∀ D, ∀ σ ∈ H, ∀ f ∈ BidegreeFunctionals p ρ V D, (fun y => σ⁻¹ • f (ac p ρ σ y)) ∈ BidegreeFunctionals p ρ V D
def PolynomialFunctionStatement : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ (j : ℕ) (f : F → ℂ_[p]),
      (IsJetFunctional p V j f ↔ f ∈ BidegreeFunctionals p ρ V (TotalDegreeBelow j)) ∧ (IsJetFunctional p V j f ∧ KillsWeightOneIdeal p ρ V f ↔ f ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j 1)) ∧
      (IsJetFunctional p V j f ∧ KillsWeightOneIdealSq p ρ V f ↔ f ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j 2))
def FreeOnDifferentials : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ (R : ℕ) (b : Fin R → (⊤ : Subgroup V)), IsFreeProPBasis p ⊤ R b →
    ∀ D : Set (ℕ × ℕ), D.Finite → IsLowerSet D →
      (∀ e : F → ℂ_[p], Continuous e → e 1 = 0 → (∀ r, dy p V e ((b r : V) : F) ∈ BidegreeProductSpan p ρ V D) →
        (∀ q : F ⧸ V, q.out ∉ V → dy p V e q.out ∈ BidegreeProductSpan p ρ V D) → e ∈ BidegreeFunctionals p ρ V D) ∧
      ∀ (u : Fin R → V → ℂ_[p]) (u' : F ⧸ V → V → ℂ_[p]), (∀ r, u r ∈ BidegreeProductSpan p ρ V D) → (∀ q, u' q ∈ BidegreeProductSpan p ρ V D) →
        ∃ h ∈ BidegreeFunctionals p ρ V D, (∀ r, dy p V h ((b r : V) : F) = u r) ∧
          (∀ q : F ⧸ V, q.out ∉ V → dy p V h q.out = u' q) ∧
          ∀ C : ℝ, 0 ≤ C → (∀ r v, ‖u r v‖ ≤ C) → (∀ q v, ‖u' q v‖ ≤ C) → ∀ y, ‖h y‖ ≤ C
def DirectionalLeibnizRule : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), Ctx p ρ → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ, ∃ (R : ℕ) (w : Fin R → ℕ) (L : Fin R → Module.End ℂ_[p] (F → ℂ_[p])), (∀ i, w i ≤ 1) ∧
      (∀ D ⊆ TotalDegreeBelow j, ∀ f ∈ BidegreeFunctionals p ρ V D, T f ∈ BidegreeFunctionals p ρ V D ∧ ∀ i, L i f ∈ BidegreeFunctionals p ρ V (auxiliaryTransform (w i) D)) ∧
      (∀ f ∈ BidegreeFunctionals p ρ V (TotalDegreeBelow j), ∀ i, L i (T f) = T (L i f) + (w i : ℂ_[p]) • L i f) ∧
      ∀ (A : Set ℕ) (D : Set (ℕ × ℕ)), ∀ f ∈ BidegreeFunctionals p ρ V (TotalDegreeBelow j),
        (∀ i, w i ∈ A → L i f ∈ BidegreeFunctionals p ρ V (auxiliaryTransform (w i) D)) →
        (∀ d ∈ TotalDegreeBelow j, (0 ∈ A → d.1 = 0) → (1 ∈ A → d.2 = 0) → d ∈ D) → f ∈ BidegreeFunctionals p ρ V D
def BaseStep₂ : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c : Fin n, AtCusp p ρ (x c) → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ f ∈ Pol p V 3, f ∈ IntegerEigenvectorSpan T Set.univ
def OrderTwoFirstStep : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c : Fin n, AtCusp p ρ (x c) → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ f ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 2 1), PP T 2 f = 0
def DerivativeOnTarget : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c : Fin n, AtCusp p ρ (x c) → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ (q : F) (a : ℕ), (∀ m ∈ Mon p ρ V (a, 0), T (xt p V q m) = 0) ∧
      ∀ m ∈ Mon p ρ V (a, 1), PP T 2 (xt p V q m) = 0
def TopBidegreeCoeffHom : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ (D : Set (ℕ × ℕ)) (t : ℕ × ℕ), D.Finite → IsLowerSet D → (∀ d, d < t → d ∈ D) →
      ∀ f ∈ BidegreeFunctionals p ρ V (insert t D), ∃ (m : ℕ) (M : Fin m → V → ℂ_[p]) (c : Fin m → F → ℂ_[p]),
        (∀ i, M i ∈ Mon p ρ V t ∧ isContinuousHomToCp p V fun v => c i v) ∧
        ∀ y, dy p V f y - ∑ i, c i y • M i ∈ BidegreeProductSpan p ρ V D
def LevelGainExceedsBound : Prop := BoundStatement p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), Ctx p ρ → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ (D : Set (ℕ × ℕ)) (t : ℕ × ℕ) (n : ℕ), D.Finite → IsLowerSet D → (∀ d, d < t → d ∈ D) → n ≤ t.1 + t.2 →
      (∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ f ∈ BidegreeFunctionals p ρ V D, PP T n f = 0) →
      (∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ q : F, ∀ m ∈ Mon p ρ V t, PP T n (xt p V q m) = 0) →
      ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ f ∈ BidegreeFunctionals p ρ V (insert t D), PP T n f = 0
def P1_Cut : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c : Fin n, AtCusp p ρ (x c) → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ, ∀ f ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j 1), PP T 2 f = 0
def OrderTwoSecondStep : Prop := DepthFourStatement p → P1_Cut p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c : Fin n, AtCusp p ρ (x c) → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ, ∀ f ∈ BidegreeFunctionals p ρ V (D2 j 2), PP T 3 f = 0
def P2_Cut : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c : Fin n, AtCusp p ρ (x c) → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ, ∀ f ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j 2), PP T 3 f = 0
def P3_Cut : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c : Fin n, AtCusp p ρ (x c) → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ, ∀ f ∈ BidegreeFunctionals p ρ V (TotalDegreeBelow j), PP T (j + 1) f = 0
end
end AbsoluteGrothendieck.SenOperatorOnFunctions
