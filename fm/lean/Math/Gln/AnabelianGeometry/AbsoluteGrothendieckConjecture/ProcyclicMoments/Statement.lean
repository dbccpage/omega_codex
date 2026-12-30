import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def InPadicInt (y : ℂ_[p]) : Prop := ∃ z : ℤ_[p], y = algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p])

def HasPadicIntFourier {ι : Type} (μ : Dist p (Lat p ι)) : Prop :=
  ∀ ψ : LocallyConstant (Lat p ι) ℂ_[p], ψ 0 = 1 → (∀ x y, ψ (x + y) = ψ x * ψ y) → InPadicInt p (μ ψ)

def OrdOn {ι : Type} (μ : Dist p (Lat p ι)) (S : Set (Lat p ι)) (i : ℕ) : Prop :=
  ∃ (C : ℝ) (n₁ : ℕ), ∀ n ≥ n₁, ∀ a ∈ S, ∀ f, IsInd p f (cell p n a) → ‖μ f‖ ≤ C * (p : ℝ) ^ (i * n)

def WeightedBoundLemma : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (n m : ℕ) (x : ℝ), 2 ≤ n → n ≤ m → 0 ≤ x →
    FT p μ 1 → (∀ a f, IsInd p f (cell p m a) → ‖μ f‖ ≤ (p : ℝ) ^ x) →
    ∀ a f, IsInd p f (cell p 1 a) →
      ‖μ f‖ ≤ (p : ℝ) ^ (x * ((n : ℝ) - 1) / ((m : ℝ) - 1) + Fintype.card ι * (p : ℝ) ^ (1 - (n : ℝ)))

def FormCongruentOneSet {ι : Type} (s : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k : ℕ) : Set (Lat p ι) :=
  {y | ‖s y - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ))}

def LatticePassData {ι : Type} (μ : Dist p (Lat p ι)) (Ψ : Module.End ℤ_[p] (Lat p ι))
    (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k C₀ : ℕ) : Prop :=
  HasPadicIntFourier p μ ∧ (∀ x i, ‖Ψ x i - x i‖ < 1) ∧ Inv p μ Ψ ∧ 2 ≤ C₀ ∧ C₀ < k ∧
  (∃ e₁ e₂, s e₁ = 1 ∧ s'' e₁ = 0 ∧ s e₂ = 0 ∧ s'' e₂ = 1) ∧
  ∀ x ∈ FormCongruentOneSet p s k, ∀ t : ℕ,
    ‖s ((Ψ ^ t) x) - s x‖ ≤ ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-((k : ℤ) + 1)) ∧
    ‖s'' ((Ψ ^ t) x) - s'' x‖ = ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-(C₀ : ℤ))

def LatticePass : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (Ψ : Module.End ℤ_[p] (Lat p ι))
    (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k C₀ : ℕ), LatticePassData p μ Ψ s s'' k C₀ →
    ∀ x f, IsInd p f (FormCongruentOneSet p s k ∩ cell p 1 x) →
      (∀ i : ℕ, OrdOn p μ (FormCongruentOneSet p s k) (i + 2) →
        ‖μ f‖ ≤ (p : ℝ) ^ (k + C₀ + i + 3) * (Fintype.card ι : ℝ) ^ i) ∧
      (OrdOn p μ (FormCongruentOneSet p s k) 1 → μ f = 0)

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def Chart (V : Subgroup F) (h : ℕ) (π : Fin h → F → ℤ_[p]) : Prop :=
  (∀ i, IsHom p V (π i)) ∧ (∀ a : Fin h → ℤ_[p], ∃ x ∈ V, ∀ i, π i x = a i) ∧
    ∀ lam, IsHom p V lam → ∃ c : Fin h → ℤ_[p], ∀ x ∈ V, lam x = ∑ i, c i * π i x

def Heis (V : Subgroup F) : Prop :=
  ∃ (h : ℕ) (π : Fin h → F → ℤ_[p]) (Ω : Matrix (Fin h) (Fin h) ℤ_[p]), Chart p V h π ∧
    (Ω = 0 ∨ (3 ≤ h ∧ Ω.transpose = -Ω ∧ IsUnit Ω.det)) ∧
    ∀ c c' : Fin h → ℤ_[p], c ⬝ᵥ Ω.mulVec c' = 0 → ∀ k : ℕ, ∃ T : F → ZMod (p ^ k),
      IsLocallyConstant (fun x : V => T x) ∧ ∀ x ∈ V, ∀ y ∈ V, T (x * y) = T x + T y +
        PadicInt.toZModPow k ((∑ i, c i * π i x) * ∑ i, c' i * π i y)

def HasLinearRankGrowth (V : Subgroup F) : Prop :=
  ∃ r : ℕ, ∀ V' : Subgroup F, IsOpen (V' : Set F) → V' ≤ V → ∀ h π, Chart p V' h π →
    h ≤ r * V'.relIndex V

def HasCosetGrowthOrder (Q : Dist p F) (j : ℕ) (V : Subgroup F) : Prop :=
  ∃ c : ℕ, ∀ (n : ℕ), ∀ d ∈ V, ∀ f, IsInd p f {x | d⁻¹ * x ∈ NN p n V} →
    ‖(V.index : ℂ_[p]) * Q f‖ ≤ (p : ℝ) ^ (j * n + c)

def IsChr (V : Subgroup F) (ψ : LocallyConstant F ℂ_[p]) : Prop :=
  (∀ x ∉ V, ψ x = 0) ∧ ψ 1 = 1 ∧ ∀ x ∈ V, ∀ y ∈ V, ψ (x * y) = ψ x * ψ y

def HasIntegralCharacterTransform (Q : Dist p F) (V : Subgroup F) : Prop :=
  ∀ ψ, IsChr p V ψ → InPadicInt p ((V.index : ℂ_[p]) * Q ψ)

def IsCharacterEquivariant (φ : MulAut F) (χ : ℤ_[p]) (Q : Dist p F) (V : Subgroup F) : Prop :=
  ∀ (i n b : ℕ) (ψ ψ' : LocallyConstant F ℂ_[p]), Keeps (φ ^ p ^ i : MulAut F) V → IsChr p V ψ →
    (∀ x ∈ V, ψ x ^ p ^ n = 1) → 1 ≤ b → ‖(b : ℤ_[p]) - χ ^ p ^ i‖ ≤ (p : ℝ) ^ (-(n : ℤ)) →
    (∀ x, ψ' x = ψ ((φ ^ p ^ i : MulAut F) x)) → Q ψ' = Q (ψ ^ b)

def PowerTrivialModLevel (φ : MulAut F) (V : Subgroup F) : Prop :=
  ∃ c : ℕ, ∀ k : ℕ, Keeps (φ ^ p ^ (k + c) : MulAut F) V ∧
    (∀ y ∈ V, y⁻¹ * (φ ^ p ^ (k + c) : MulAut F) y ∈ NN p k V) ∧
    ∀ V' : Subgroup F, LevelKernelClosure p k V ≤ V' → V' ≤ V → ∀ lam, IsHom p V' lam → ∀ x ∈ V',
      ‖lam ((φ ^ p ^ (k + c) : MulAut F) x) - lam x‖ ≤ (p : ℝ) ^ (-2 : ℤ)
end Group

def ProcyclicMomentsTheorem : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (χ : ℤ_[p]) (Q : Dist p F) (j : ℕ),
    Continuous φ → ProP p F → χ ∈ U2 p →
    (∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Heis p V ∧ HasLinearRankGrowth p V ∧ HasCosetGrowthOrder p Q j V ∧
      HasIntegralCharacterTransform p Q V ∧ IsCharacterEquivariant p φ χ Q V ∧ PowerTrivialModLevel p φ V) → (∀ g : F, Inv p Q fun x => g * x * g⁻¹) →
    ∀ f : LocallyConstant F ℂ_[p], (∀ d ∈ EigenclassElements p φ, f d = 0) → Q f = 0

def AutomorphismFamilyMoments : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (I : Type) (φ : I → MulAut F) (χ : I → ℤ_[p]) (Q : Dist p F)
    (j : ℕ), (∀ a, Continuous (φ a)) → ProP p F → (∀ a, χ a ∈ U2 p) →
    (∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Heis p V ∧ HasLinearRankGrowth p V ∧ HasCosetGrowthOrder p Q j V ∧
      HasIntegralCharacterTransform p Q V ∧ ∀ a, IsCharacterEquivariant p (φ a) (χ a) Q V ∧ PowerTrivialModLevel p (φ a) V) →
    (∀ g : F, Inv p Q fun x => g * x * g⁻¹) →
    ∀ f : LocallyConstant F ℂ_[p], (∀ d, (∀ a, d ∈ EigenclassElements p (φ a)) → f d = 0) → Q f = 0

def PresentationImpHypotheses : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F), Continuous φ → Pro p φ →
    (∀ V : Subgroup F, IsOpen (V : Set F) → Surf p V ∨ IsFreeProP p V) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Heis p V ∧ HasLinearRankGrowth p V ∧ PowerTrivialModLevel p φ V

def AllMomentsProposition : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p])
    (g : ℤ_[p][X]),
    Core p φ E → (∀ V : Subgroup F, IsOpen (V : Set F) → SurfH2 p φ E m V ∨ IsFreeProP p V) →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ (j : ℕ) (W : Finset ℤ_[p]) (d : F),
      Triv (φ ^ p ^ j : MulAut F) N → Kills p φ E N j W →
      ∀ D c : Module.End ℚ_[p] (ContinuousPadicHoms p N), IsWeightEndomorphism p φ E N j D → IsConjugationEndomorphism p N d c →
        (∀ n ∈ N, d * n ∉ EigenclassElements p φ) →
        FiniteDimensional ℚ_[p] (ContinuousPadicHoms p N) ∧
          LinearMap.trace ℚ_[p] (ContinuousPadicHoms p N)
            (D * (D - (m : ℚ_[p]) • 1) * aeval D (g.map (algebraMap ℤ_[p] ℚ_[p])) * c) = 0

def HaarMeasureInstance : Prop :=
  ∀ h m : ℕ, ∃ μ : Dist p (Lat p (Fin h)), FT p μ 1 ∧
    (∀ a f, IsInd p f (cell p m a) → ‖μ f‖ ≤ (p : ℝ) ^ ((h * m : ℕ) : ℝ)) ∧
    ∀ a f, IsInd p f (cell p 1 a) → ‖μ f‖ = (p : ℝ) ^ h

def PC_Inst_Stmt : Prop :=
  ∀ k C₀ : ℕ, 2 ≤ C₀ → C₀ < k →
  ∃ (μ : Dist p (Lat p (Fin 2))) (Ψ : Module.End ℤ_[p] (Lat p (Fin 2)))
    (s s'' : Lat p (Fin 2) →ₗ[ℤ_[p]] ℤ_[p]),
    LatticePassData p μ Ψ s s'' k C₀ ∧ OrdOn p μ (FormCongruentOneSet p s k) 2 ∧ (∀ x, s x = x 0) ∧ (∀ x, s'' x = x 1) ∧
    (∀ x, Ψ x = ![x 0, x 1 + (p : ℤ_[p]) ^ C₀ * x 0]) ∧
    ∃ x f, IsInd p f (FormCongruentOneSet p s k ∩ cell p 1 x) ∧ μ f ≠ 0

def HaarRankTwoExample : Prop :=
  ∃ (φ : MulAut (Multiplicative (Lat p (Fin 2)))) (χ : ℤ_[p])
    (Q : Dist p (Multiplicative (Lat p (Fin 2)))) (j : ℕ),
    Continuous φ ∧ ProP p (Multiplicative (Lat p (Fin 2))) ∧ χ ∈ U2 p ∧
    (∀ V : Subgroup (Multiplicative (Lat p (Fin 2))), IsOpen (V : Set (Multiplicative (Lat p (Fin 2)))) →
      HasAbelianisationCoordinates p V ∧ HasLinearRankGrowth p V ∧ HasCosetGrowthOrder p Q j V ∧ HasIntegralCharacterTransform p Q V ∧ IsCharacterEquivariant p φ χ Q V ∧ PowerTrivialModLevel p φ V) ∧
    (∀ g : Multiplicative (Lat p (Fin 2)), Inv p Q fun x => g * x * g⁻¹) ∧
    ∃ f : LocallyConstant (Multiplicative (Lat p (Fin 2))) ℂ_[p], (∀ d ∈ EigenclassElements p φ, f d = 0) ∧ Q f ≠ 0

end
end AbsoluteGrothendieck.ScaledProcyclicMoments
