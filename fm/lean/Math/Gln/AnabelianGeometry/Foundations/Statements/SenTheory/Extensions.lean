import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.LimitOfPlaces
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.SenCyclotomicExtensions
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HR
section C
variable {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) {w : ℕ}
abbrev PadicIntVector (l w : ℕ) [Fact l.Prime] := Fin w → ℤ_[l]
abbrev PadicIntMatrix (l w : ℕ) [Fact l.Prime] := Matrix (Fin w) (Fin w) ℤ_[l]
def cz (σ : Au l) : ℤ_[l] := (cyclotomicCharacter ℂ_[l] l σ : ℤ_[l]ˣ)
def IsModPrimeCoboundaryOf (b : Au l → ZMod l) (φ : Au l → Au l → ZMod l) : Prop :=
  (HoldsOnOpenSubgroup₂ fun σ => b σ = 0) ∧ ∀ σ τ, IsIsometryFixingField k σ → IsIsometryFixingField k τ → b (σ * τ) = b σ + b τ + φ σ τ
def IsContinuousMatrixCocycle₃ (A : Au l → PadicIntMatrix l w) (c : Au l → PadicIntVector l w) : Prop :=
  (∀ σ τ, IsIsometryFixingField k σ → IsIsometryFixingField k τ → c (σ * τ) = c σ + A σ *ᵥ c τ) ∧ ∀ ε > (0 : ℝ), HoldsOnOpenSubgroup₂ fun σ => ‖c σ‖ ≤ ε
def CupProductIsCoboundary₂ (A : Au l → PadicIntMatrix l w) (J : PadicIntMatrix l w) (c' c : Au l → PadicIntVector l w) : Prop := ∃ b : Au l → ℚ_[l], (∀ ε > (0 : ℝ), HoldsOnOpenSubgroup₂ fun σ => ‖b σ‖ ≤ ε) ∧
  ∀ σ τ, IsIsometryFixingField k σ → IsIsometryFixingField k τ → b (σ * τ) = b σ + cz σ * b τ + (c' σ ⬝ᵥ (J *ᵥ (A σ *ᵥ c τ)) : ℤ_[l])
def CocyclesLinearIndependent {I : Type} [Fintype I] (c : I → Au l → PadicIntVector l w) : Prop := ∀ a : I → ℤ_[l], (∀ σ, IsIsometryFixingField k σ → ∑ i, a i • c i σ = 0) → a = 0
def Sv (A : Au l → PadicIntMatrix l w) (c : Au l → PadicIntVector l w) : Prop := ∃ v : Fin w → ℂ_[l],
  HoldsOnOpenSubgroup₂ fun σ => (fun i => zc (c σ i)) = (A σ).map zc *ᵥ (fun i => σ (v i)) - v
def IsCyclicNorm (K : FinitePadicSubfield l) (τ : Au l) (a : ℂ_[l]) : Prop := ∃ x ∈ K.1, a = ∏ i ∈ Finset.range l, (τ ^ i) x
def IsCyclicPrimeDegreeExtension₂ (K : FinitePadicSubfield l) (η : Au l → ZMod l) (τ : Au l) : Prop :=
  IsModPrimeCoboundaryOf k η 0 ∧ k.1 ≤ K.1 ∧ IsIsometryFixingField k τ ∧ η τ = 1 ∧ ∀ σ, IsIsometryFixingField k σ → (η σ = 0 ↔ IsIsometryFixingField K σ)
def IsPadicExponential (ex : ℂ_[l] → ℂ_[l]) : Prop := ∀ x, ‖x‖ ≤ ((l : ℝ) ^ 2)⁻¹ → ‖ex x - 1 - x‖ ≤ ‖x‖ ^ 2 ∧ (∀ σ : Au l, Iso σ → σ (ex x) = ex (σ x)) ∧
  (∀ y, ‖y‖ ≤ ((l : ℝ) ^ 2)⁻¹ → ex (x + y) = ex x * ex y) ∧ ∃ y, ‖y‖ ≤ ‖x‖ ∧ ex y = 1 + x
end C
def CyclicNormIndex : Prop := ∀ (l : ℕ) [Fact l.Prime] (k K : FinitePadicSubfield l) η τ, l ≠ 2 → PadicCyclotomicLayer l 1 ≤ k.1 → IsCyclicPrimeDegreeExtension₂ k K η τ →
  ∃ ν : (k.1)ˣ →* Multiplicative (ZMod l), Function.Surjective ν ∧ ∀ a, ν a = 1 ↔ IsCyclicNorm K τ (a : k.1)
def CupProductNormCriterion : Prop := ∀ (l : ℕ) [Fact l.Prime] (k K : FinitePadicSubfield l) η τ (κ : Au l → ZMod l) (ζ α : ℂ_[l]), PadicCyclotomicLayer l 2 ≤ k.1 → IsCyclicPrimeDegreeExtension₂ k K η τ →
  IsPrimitiveRoot ζ l → α ≠ 0 → α ^ l ∈ k.1 → (∀ σ, IsIsometryFixingField k σ → σ α = ζ ^ (κ σ).val * α) →
  ((∃ b, IsModPrimeCoboundaryOf k b fun σ σ' => η σ * κ σ') ↔ IsCyclicNorm K τ (α ^ l))
def CupProductPerfect₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l), l ≠ 2 → PadicCyclotomicLayer l 2 ≤ k.1 →
  ∃ (e : Fin (Module.finrank ℚ_[l] k.1 + 2) → Au l → ZMod l) (β : Matrix _ _ (ZMod l)), β.det ≠ 0 ∧
    (∀ η, IsModPrimeCoboundaryOf k η 0 → ∃ a : _ → ZMod l, ∀ σ, IsIsometryFixingField k σ → η σ = ∑ i, a i * e i σ) ∧
    ∀ (M : Matrix _ _ (ZMod l)) b, IsModPrimeCoboundaryOf k b (fun σ τ => ∑ i, ∑ j, M i j * (e i σ * e j τ)) → ∑ i, ∑ j, M i j * β i j = 0
def IndependentFamilyLatticeBasis : Prop := ∀ (l : ℕ) [Fact l.Prime] (I Y : Type) [Fintype I] (c : I → Y → ℤ_[l]), LinearIndependent ℤ_[l] c →
  ∃ (c' : I → Y → ℤ_[l]) (r : ℕ), (∀ i, (l : ℤ_[l]) ^ r • c' i ∈ Submodule.span ℤ_[l] (Set.range c)) ∧
    LinearIndependent (ZMod l) fun i y => PadicInt.toZMod (c' i y)
def ApproximateCocycleStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (b : Au l → ℚ_[l]), (HoldsOnOpenSubgroup₂ fun σ => ‖b σ‖ ≤ 1) →
  (∀ σ τ, IsIsometryFixingField k σ → IsIsometryFixingField k τ → ‖b (σ * τ) - b σ - cz σ * b τ‖ ≤ 1) → ∃ b' : Au l → ℚ_[l], (HoldsOnOpenSubgroup₂ fun σ => ‖b' σ‖ < 1) ∧
    ∀ σ, IsIsometryFixingField k σ → ‖b σ - b' σ‖ ≤ 1 ∧ ∀ τ, IsIsometryFixingField k τ → b' (σ * τ) = b' σ + cz σ * b' τ
def PadicMatrixCocycleProperty : Prop := ∀ (l w : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (A : Au l → PadicIntMatrix l w) (J : PadicIntMatrix l w) (I I' : Type) [Fintype I] [Fintype I']
    (c : I → Au l → PadicIntVector l w) (c' : I' → Au l → PadicIntVector l w), l ≠ 2 → PadicCyclotomicLayer l 2 ≤ k.1 → IsUnit J → (∀ σ, IsIsometryFixingField k σ → ∀ i j, ‖(A σ - 1) i j‖ < 1) →
    (∀ i, IsContinuousMatrixCocycle₃ k A (c i)) → (∀ i, IsContinuousMatrixCocycle₃ k A (c' i)) → CocyclesLinearIndependent k c → CocyclesLinearIndependent k c' → (∀ i i', CupProductIsCoboundary₂ k A J (c' i') (c i)) →
  Fintype.card I + Fintype.card I' ≤ w * (Module.finrank ℚ_[l] k.1 + 2)
def ExistsPadicExponential : Prop := ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∃ ex : ℂ_[l] → ℂ_[l], IsPadicExponential ex
def FiniteApproximatingSet : Prop := ∀ (l g : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l), ∀ δ > (0 : ℝ), ∃ S : Finset ℂ_[l], ∀ (z : ℂ_[l]) (O : Finset ℂ_[l]),
  ‖z‖ ≤ l → O.card ≤ g → (∀ σ, IsIsometryFixingField k σ → σ z ∈ O) → ∃ y ∈ S, ‖z - y‖ ≤ δ
section F
variable {l : ℕ} [Fact l.Prime] (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) {L : Type} [Field L] [Algebra SectionDatumSenTheory.Qb L]
abbrev Pt (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] := B.HPlace SectionDatumSenTheory.Qb L
abbrev CurveDivisor (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] := B.HDiv SectionDatumSenTheory.Qb L
def v0 (a : Pt L) (f : L) : SectionDatumSenTheory.Qb := epsilon fun c => a.1.valuation (f - algebraMap SectionDatumSenTheory.Qb L c) < 1
def vl (a : Pt L) (f : L) : ℂ_[l] := ι (v0 a f)
def ce (a : Pt L) (f : L) : L := f - algebraMap SectionDatumSenTheory.Qb L (v0 a f)
def ev (f : L) (D : CurveDivisor L) : ℂ_[l] := D.prod fun z m => vl ι z f ^ m
def IsDivisorOfFunction (f : L) (D : CurveDivisor L) : Prop := f ≠ 0 ∧ B.IsDivOf SectionDatumSenTheory.Qb L f D
def IsFermatFunctionField (n : ℕ) (u v : L) : Prop := B.IsFunField SectionDatumSenTheory.Qb L ∧ u ^ n + v ^ n = 1 ∧ Transcendental SectionDatumSenTheory.Qb u ∧ IntermediateField.adjoin SectionDatumSenTheory.Qb {u, v} = ⊤
variable (n : ℕ) (u v : L)
def MemOpenDiscOfRadius (R : ℝ) (a : Pt L) : Prop := u ∈ a.1 ∧ ‖vl ι a u‖ < R
def ds (a z : Pt L) : ℝ := max ‖vl ι a u - vl ι z u‖ ‖vl ι a v - vl ι z v‖
def ka (a : Pt L) : L := (∑ i ∈ Finset.range n, v ^ i * algebraMap SectionDatumSenTheory.Qb L (v0 a v) ^ (n - 1 - i)) / ce a u
def rp (a a' : Pt L) : L := 1 - ka n u v a / algebraMap SectionDatumSenTheory.Qb L (v0 a' (ka n u v a))
def PairFunctionValueInDisc (R : ℝ) (a a' : Pt L) (D : CurveDivisor L) : ℂ_[l] := ev ι (rp n u v a a') (D.filter (MemOpenDiscOfRadius ι u R))
def InCoordinateDisc (η η' : ℝ) (a z : Pt L) : Prop := u ∈ z.1 ∧ ‖vl ι a u - vl ι z u‖ ≤ η ∧ ‖vl ι a v - vl ι z v‖ ≤ η'
def cu (b : Bool) : L := if b then u⁻¹ else u
def cv (b : Bool) : L := if b then -v / u else v
def rb (l : ℕ) (b : Bool) : ℝ := (l : ℝ) ^ (if b then √2 - 1 else 1 - √2)
abbrev ChartPointPair (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] := Bool × Pt L × Pt L
def IsClosePointPair (δ : ℝ) (p : ChartPointPair L) : Prop := p.2.1 ≠ p.2.2 ∧ MemOpenDiscOfRadius ι (cu u p.1) (rb l p.1) p.2.1 ∧ MemOpenDiscOfRadius ι (cu u p.1) (rb l p.1) p.2.2 ∧
  ds ι (cu u p.1) (cv u v p.1) p.2.1 p.2.2 ≤ δ
def PointPairDivisorValue (p : ChartPointPair L) (D : CurveDivisor L) : ℂ_[l] := PairFunctionValueInDisc ι n (cu u p.1) (cv u v p.1) (rb l p.1) p.2.1 p.2.2 D
def bd (π : ChartPointPair L →₀ ℤ) : CurveDivisor L := π.sum fun p m => Finsupp.single p.2.2 m - Finsupp.single p.2.1 m
def IsSufficientlySmallDistance (δ : ℝ) : Prop := 0 < δ ∧ (∀ p D, IsClosePointPair ι u v δ p → D p.2.1 = 0 → D p.2.2 = 0 → PointPairDivisorValue ι n u v p D ≠ 0) ∧ (∀ p φ D, IsClosePointPair ι u v δ p → IsDivisorOfFunction φ D → D p.2.1 = 0 → D p.2.2 = 0 →
    ‖vl ι p.2.2 φ / vl ι p.2.1 φ / PointPairDivisorValue ι n u v p D - 1‖ ≤ ((l : ℝ) ^ 2)⁻¹) ∧
  ∀ (π : ChartPointPair L →₀ ℤ) h (D : CurveDivisor L), (∀ p ∈ π.support, IsClosePointPair ι u v δ p ∧ D p.2.1 = 0 ∧ D p.2.2 = 0) → IsDivisorOfFunction h (bd π) → D.deg = 0 →
    ‖ev ι h D / (π.prod fun p m => PointPairDivisorValue ι n u v p D ^ m) - 1‖ ≤ ((l : ℝ) ^ 2)⁻¹
end F
def FermatCurveBasicFacts : Prop := ∀ (n : ℕ) (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (u v : L), 0 < n → IsFermatFunctionField n u v →
  IsFermatFunctionField n v u ∧ (Odd n → IsFermatFunctionField n u⁻¹ (-v / u)) ∧ (∀ a : Pt L, u ∈ a.1 ↔ v ∈ a.1) ∧
  (∀ x y : SectionDatumSenTheory.Qb, x ^ n + y ^ n = 1 → ∃! a : Pt L, u ∈ a.1 ∧ v0 a u = x ∧ v0 a v = y) ∧
  (∀ a : Pt L, u ∈ a.1 → v0 a v ≠ 0 → B.IsUnif a (ce a u)) ∧ (∀ a : Pt L, u ∈ a.1 → ka n v u a = -ka n u v a) ∧
  (∀ ζ : SectionDatumSenTheory.Qb, ζ ^ n = 1 → ∃ τ : L ≃ₐ[SectionDatumSenTheory.Qb] L, τ u = u ∧ τ v = ζ • v) ∧
  ∀ f : L, ∃ R : ℕ → L, (∀ i, R i ∈ IntermediateField.adjoin SectionDatumSenTheory.Qb {u}) ∧ f = ∑ i ∈ Finset.range n, R i * v ^ i
def Br : Prop := ∀ (l N : ℕ) [Fact l.Prime] (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (u v : L), IsFermatFunctionField (l ^ N) u v →
  ∃ η₀ > (0 : ℝ), ∀ a, MemOpenDiscOfRadius ι u l a → 1 ≤ ‖vl ι a v‖ → (∀ x, ‖vl ι a u - ι x‖ ≤ η₀ → ∃! z, InCoordinateDisc ι u v η₀ ((l : ℝ) ^ 2)⁻¹ a z ∧ v0 z u = x) ∧
    ∀ ε > (0 : ℝ), ∃ Q : Polynomial SectionDatumSenTheory.Qb, ∀ z, InCoordinateDisc ι u v η₀ ((l : ℝ) ^ 2)⁻¹ a z → ‖vl ι z v - ι (Q.eval (v0 z u))‖ ≤ ε
def FermatCurveDiscEstimate : Prop := ∀ (l N : ℕ) [Fact l.Prime] (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (u v : L), IsFermatFunctionField (l ^ N) u v →
  ∃ η₀ > (0 : ℝ), ∀ η ≤ η₀, 0 < η → ∀ a φ D, MemOpenDiscOfRadius ι u l a → 1 ≤ ‖vl ι a v‖ → IsDivisorOfFunction φ D → (∀ z, InCoordinateDisc ι u v η ((l : ℝ) ^ 2)⁻¹ a z → D z = 0) →
    η * ‖vl ι a (ce a φ / (φ * ce a u))‖ ≤ 1 ∧ ∀ z, InCoordinateDisc ι u v η ((l : ℝ) ^ 2)⁻¹ a z →
      η ^ 2 * ‖vl ι z φ / vl ι a φ - 1 - vl ι z (ce a u) * vl ι a (ce a φ / (φ * ce a u))‖ ≤ ‖vl ι z (ce a u)‖ ^ 2
def FermatCurveKernelBound : Prop := ∀ (l N : ℕ) [Fact l.Prime] (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (u v : L), IsFermatFunctionField (l ^ N) u v →
  ∃ K η₀ : ℝ, 0 < η₀ ∧ ∀ a z, MemOpenDiscOfRadius ι u l a → MemOpenDiscOfRadius ι u l z → B.IsUnif a (ka (l ^ N) u v a)⁻¹ ∧ (z ≠ a → ka (l ^ N) u v a ∈ z.1 ∧
    ds ι u v a z * ‖vl ι z (ka (l ^ N) u v a)‖ ≤ K ∧ (ds ι u v a z ≤ η₀ → 1 ≤ K * (ds ι u v a z * ‖vl ι z (ka (l ^ N) u v a)‖))) ∧
    (1 ≤ ‖vl ι a v‖ → InCoordinateDisc ι u v η₀ ((l : ℝ) ^ 2)⁻¹ a z → ∀ a' ≠ a, InCoordinateDisc ι u v η₀ ((l : ℝ) ^ 2)⁻¹ a a' →
      rp (l ^ N) u v a a' * ce a u / ce a' u ∈ z.1 ∧ ‖vl ι z (rp (l ^ N) u v a a' * ce a u / ce a' u) - 1‖ ≤ K * ds ι u v a a')
def FermatCurveTwoRegions : Prop := ∀ (l N : ℕ) [Fact l.Prime] (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (u v : L), IsFermatFunctionField (l ^ N) u v →
  ∃ K : ℝ, ∀ (g : Bool → L) (ε : ℝ), (∀ b z, MemOpenDiscOfRadius ι (cu u b) (rb l b) z → g b ∈ z.1) →
    (∀ ν : AbsoluteValue L ℝ, IsIrrationalGaussNorm ι u 0 (rb l false) ν → ν (g true - g false) ≤ ε) → ∃ c : SectionDatumSenTheory.Qb,
      (∀ b z, MemOpenDiscOfRadius ι (cu u b) (rb l b) z → ‖vl ι z (g b) - ι c‖ ≤ K * ε) ∧
      ∀ ν : AbsoluteValue L ℝ, IsIrrationalGaussNorm ι u 0 (rb l false) ν → ν (g false - algebraMap SectionDatumSenTheory.Qb L c) ≤ K * ε
def S0 : Prop := ∀ (l N : ℕ) [Fact l.Prime] (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (u v : L), l ≠ 2 → IsFermatFunctionField (l ^ N) u v →
  ∃ δ, IsSufficientlySmallDistance ι (l ^ N) u v δ
def CurveGaloisActionProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (k : FinitePadicSubfield l) (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (s : Au l → B.ConstantPreservingAut₃ SectionDatumSenTheory.Qb L)
    (D : CurveDivisor L) (a : Pt L), B.IsFunField SectionDatumSenTheory.Qb L → (∀ z, HoldsOnOpenSubgroup₂ fun σ => (s σ).σ z = z) →
    (∀ σ, IsIsometryFixingField k σ → (∀ τ, IsIsometryFixingField k τ → (s (σ * τ)).σ = (s σ).σ * (s τ).σ) ∧ B.HPlace.push (s σ) a = a ∧
      (∀ c c', σ (ι c) = ι c' → (s σ).σ (algebraMap SectionDatumSenTheory.Qb L c) = algebraMap SectionDatumSenTheory.Qb L c') ∧ B.HDiv.push (s σ) D - D ∈ B.Prin SectionDatumSenTheory.Qb L) →
    B.LSp D ≠ ⊥ → ∃ D', 0 ≤ D' ∧ D' - D ∈ B.Prin SectionDatumSenTheory.Qb L ∧ ∀ σ, IsIsometryFixingField k σ → B.HDiv.push (s σ) D' = D'
structure FermatCurveSectionDatum (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] where
  E : PruferCharEmbedding l
  ι : SectionDatumSenTheory.Qb →+* ℂ_[l]
  ρ : PruferNode l 2 → MarkedLineTower l a3
  N : ℕ
  k : FinitePadicSubfield l
  s : Au l → TripodTowerAut l
  j : L →+* MarkedLineTower l a3
  sL : Au l → B.ConstantPreservingAut₃ SectionDatumSenTheory.Qb L
  u : L
  v : L
  w : ℕ
  m : MarkedLineGaloisGroup l a3 → PadicIntVector l w
  A : Au l → PadicIntMatrix l w
  sec : l ≠ 2 ∧ 1 ≤ N ∧ Rts (q3 l) ρ ∧ Sec ι k s ∧ IsTowerLayer₄ k s (LevelFixingSubgroup ρ N) j sL ∧ IsFermatFunctionField (l ^ N) u v ∧ j u ^ l ^ N = tM l a3
  tb : IsUnramifiedCharacter₄ (LevelFixingSubgroup ρ N) m ∧ (∀ t, ∃ g ∈ LevelFixingSubgroup ρ N, m g = t) ∧
    (∀ r (n : MarkedLineGaloisGroup l a3 → ZMod (l ^ r)), IsUnramifiedCharacter₄ (LevelFixingSubgroup ρ N) n → ∃ a, ∀ g ∈ LevelFixingSubgroup ρ N, n g = PadicInt.toZModPow r (a ⬝ᵥ m g)) ∧
    ∀ n : MarkedLineGaloisGroup l a3 → ℂ_[l], IsUnramifiedCharacter₄ (LevelFixingSubgroup ρ N) n → ∃ a : Fin w → ℂ_[l], ∀ g ∈ LevelFixingSubgroup ρ N, n g = ∑ i, a i * zc (m g i)
  act : (∀ σ, IsIsometryFixingField k σ → (∀ τ, IsIsometryFixingField k τ → A (σ * τ) = A σ * A τ) ∧ ∀ f ∈ LevelFixingSubgroup ρ N, ∀ f', twIsConj (s σ) f f' → m f' = A σ *ᵥ m f) ∧
    ∀ ε > (0 : ℝ), HoldsOnOpenSubgroup₂ fun σ => ∀ i i', ‖(A σ - 1) i i'‖ ≤ ε
section X
variable {l : ℕ} [Fact l.Prime] {L : Type} [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L)
def ez (E : PruferCharEmbedding l) (r : ℕ) (c : ℤ_[l]) : ℂ_[l] := E.1 (l • epsilon fun y : PruferGroup l => fr y * (l : ℝ) ^ (r + 1) = 1) ^ c.appr r
def pv {ι : SectionDatumSenTheory.Qb →+* ℂ_[l]} (P : Pc ι) (y : MarkedLineTower l a3) : ℂ_[l] := if h : y ∈ P.W then P.f ⟨y, h⟩ else 0
def LiesBelowPlace (P : Pc X.ι) (a : Pt L) : Prop := ∀ z, z ∈ a.1 ↔ X.j z ∈ P.W
def Kf (a : PadicIntVector l X.w) (r : ℕ) (y : MarkedLineTower l a3) (f : L) (D : CurveDivisor L) : Prop := X.j f = y ^ l ^ r ∧ IsDivisorOfFunction f (l ^ r • D) ∧
  ∀ g ∈ LevelFixingSubgroup X.ρ X.N, ∃ c, X.ι c = ez X.E r (a ⬝ᵥ X.m g) ∧ cM l a3 c * g y = y
def IsDivisorFamilyVector (r : ℕ) {M : ℕ} (n : Fin M → ℤ) (P : Fin M → Pc X.ι) (V : Fin M → Pt L) (E : CurveDivisor L) (t : PadicIntVector l X.w) : Prop :=
  ∀ a y f D h, Kf X a r y f D → IsDivisorOfFunction h (∑ i, Finsupp.single (V i) (n i) - l ^ r • E) → (∀ i, D (V i) = 0) → Disjoint D.support E.support →
    ∏ i, pv (P i) y ^ n i = ez X.E r (a ⬝ᵥ t) * ev X.ι f E * ev X.ι h D
def Up (k' : FinitePadicSubfield l) : Prop := X.k.1 ≤ k'.1 ∧ ∀ σ, IsIsometryFixingField k' σ → (X.sL σ).σ X.u = X.u ∧ (X.sL σ).σ X.v = X.v
def IsStableDivisorClass (k' : FinitePadicSubfield l) (Z : CurveDivisor L) (c : Au l → PadicIntVector l X.w) : Prop := ∃ (M : ℕ) (n : Fin M → ℤ) (P : Fin M → Pc X.ι) (V : Fin M → Pt L) (w : _) (g : _),
  Cyc X.ι k' X.s (LevelFixingSubgroup X.ρ X.N) n P w g ∧ (∀ i, LiesBelowPlace X (P i) (V i)) ∧ Z = ∑ i, Finsupp.single (V i) (n i) ∧
  ∀ σ, c σ = ∑ i, n i • X.m (g σ i)
def dP (σ : Au l) (E : B.Pic SectionDatumSenTheory.Qb L) : B.Pic SectionDatumSenTheory.Qb L := E - B.Pic.push (X.sL σ) E
structure IsPicardTorsionPairingDatum (pc : ℕ → PadicIntVector l X.w →+ B.Pic SectionDatumSenTheory.Qb L) (J : PadicIntMatrix l X.w) : Prop where
  ker : ∀ r t, pc r t = 0 ↔ ∀ i, (l : ℤ_[l]) ^ r ∣ t i
  lev : ∀ r t, l • pc (r + 1) t = pc r t
  eqv : IsUnit J ∧ ∀ σ, IsIsometryFixingField X.k σ → (X.A σ)ᵀ * J * X.A σ = cz σ • J ∧ ∀ r t, B.Pic.push (X.sL σ) (pc r t) = pc r (X.A σ *ᵥ t)
  cyc : ∀ (k' : FinitePadicSubfield l) Z c r (E : B.Pic SectionDatumSenTheory.Qb L), X.k.1 ≤ k'.1 → IsStableDivisorClass X k' Z c → l ^ r • E = (Z : B.Pic SectionDatumSenTheory.Qb L) →
    ∃ t, ∀ σ, IsIsometryFixingField k' σ → dP X σ E = pc r (c σ + X.A σ *ᵥ t - t)
def IsExponentialOfPointPair (ex : ℂ_[l] → ℂ_[l]) (p : ChartPointPair L) (Λ : Fin X.w → ℂ_[l]) : Prop := ‖Λ‖ ≤ ((l : ℝ) ^ 2)⁻¹ ∧
  ∀ a r y f D, Kf X a r y f D → D p.2.1 = 0 → D p.2.2 = 0 → ‖vl X.ι p.2.2 f / vl X.ι p.2.1 f / PointPairDivisorValue X.ι (l ^ X.N) X.u X.v p D ^ l ^ r -
    ex (∑ i, zc (a i) * Λ i)‖ ≤ ((l : ℝ) ^ (r + 2))⁻¹
def IsCompatibleRootApproximation (p : ChartPointPair L) (P P' : Pc X.ι) (a : PadicIntVector l X.w) (x : ℕ → ℂ_[l]) : Prop := (∀ r, x (r + 1) ^ l = x r) ∧
  ∀ r y f D, Kf X a r y f D → D p.2.1 = 0 → D p.2.2 = 0 →
    ‖x r * PointPairDivisorValue X.ι (l ^ X.N) X.u X.v p D * pv P y / pv P' y - 1‖ ≤ ((l : ℝ) ^ 2)⁻¹
def IsDifferentialValueAt (z : Pt L) (ω : Fin X.w → ℂ_[l]) : Prop := ∀ η > (0 : ℝ), ∃ K : ℝ, ∀ a r y f D, Kf X a r y f D →
  (∀ z', X.u ∈ z'.1 → ds X.ι X.u X.v z z' ≤ η → D z' = 0) →
    ‖vl X.ι z (ce z f / (f * ce z X.u)) - ∑ i, zc (a i) * ω i‖ ≤ K / (l : ℝ) ^ r
def IsFixedPointPair (k' : FinitePadicSubfield l) (p : ChartPointPair L) : Prop := ∀ σ, IsIsometryFixingField k' σ → B.HPlace.push (X.sL σ) p.2.1 = p.2.1 ∧ B.HPlace.push (X.sL σ) p.2.2 = p.2.2
end X
def LayerKummerTheory₂ : Prop := ∀ (l r : ℕ) [Fact l.Prime] (H : Subgroup (MarkedLineGaloisGroup l a3)) (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (j : L →+* MarkedLineTower l a3) (f : L) D,
  IsOpen (H : Set (MarkedLineGaloisGroup l a3)) → (∀ c, j (algebraMap SectionDatumSenTheory.Qb L c) = cM l a3 c) → (∀ z, z ∈ j.range ↔ ∀ g ∈ H, g z = z) → IsDivisorOfFunction f D →
  ((∃ D', D = l ^ r • D') ↔ ∃ y, y ^ l ^ r = j f ∧ ∀ W : PuncturedLineTowerPlace l a3, ∀ g ∈ H, g ∈ twStab W → g y = y)
def UnramifiedCharacterKummerLift : Prop := ∀ (l r : ℕ) [Fact l.Prime] (H : Subgroup (MarkedLineGaloisGroup l a3)), IsOpen (H : Set (MarkedLineGaloisGroup l a3)) →
  ∀ n : MarkedLineGaloisGroup l a3 → ZMod (l ^ r), IsUnramifiedCharacter₄ H n → ∃ n' : MarkedLineGaloisGroup l a3 → ℤ_[l], IsUnramifiedCharacter₄ H n' ∧ ∀ g ∈ H, n g = PadicInt.toZModPow r (n' g)
def ExistsFermatCurveSectionDatum : Prop := ∀ (l N : ℕ) [Fact l.Prime] (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (ρ : PruferNode l 2 → MarkedLineTower l a3) (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l) (L : Type) [Field L]
    [Algebra SectionDatumSenTheory.Qb L] (j : L →+* MarkedLineTower l a3) sL, l ≠ 2 → 1 ≤ N → Rts (q3 l) ρ → Sec ι k s → IsTowerLayer₄ k s (LevelFixingSubgroup ρ N) j sL →
  ∃ X : FermatCurveSectionDatum l L, X.ι = ι ∧ X.ρ = ρ ∧ X.N = N ∧ X.k = k ∧ X.s = s ∧ X.j = j ∧ X.sL = sL
def ExistsKummerFunctionAvoiding : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), ∀ r,
  (∀ a (S : Finset (Pt L)), ∃ y f D, Kf X a r y f D ∧ ∀ z ∈ S, D z = 0) ∧ (∀ f D, IsDivisorOfFunction f (l ^ r • D) → ∃ a y, Kf X a r y f D) ∧
  ∀ a y f D, Kf X a r y f D → D.deg = 0 ∧ (D ∈ B.Prin SectionDatumSenTheory.Qb L ↔ ∀ i, (l : ℤ_[l]) ^ r ∣ a i) ∧
    (∀ y' f' D', Kf X a r y' f' D' → ∃ φ, y' = y * X.j φ ∧ IsDivisorOfFunction φ (D' - D)) ∧
    (∀ a' y' f' D', Kf X a' r y' f' D' → Kf X (a + a') r (y * y') (f * f') (D + D')) ∧
    (∀ r', r = r' + 1 → Kf X a r' (y ^ l) f (l • D)) ∧
    (∀ σ a', IsIsometryFixingField X.k σ → a' ᵥ* X.A σ = cz σ • a → Kf X a' r (X.s σ y) ((X.sL σ).σ f) (B.HDiv.push (X.sL σ) D)) ∧
    ∀ P z, LiesBelowPlace X P z → D z = 0 → y ∈ P.W ∧ pv P y ≠ 0
def FermatCurvePlaceFamilyStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), ∀ r M n (P : Fin M → Pc X.ι) V E,
  (∀ i, LiesBelowPlace X (P i) (V i)) → ∑ i, Finsupp.single (V i) (n i) - l ^ r • E ∈ B.Prin SectionDatumSenTheory.Qb L →
  ∃ t : PadicIntVector l X.w, ∀ t' E', E' - E ∈ B.Prin SectionDatumSenTheory.Qb L → (IsDivisorFamilyVector X r n P V E' t' ↔ ∀ i, (l : ℤ_[l]) ^ r ∣ t' i - t i)
def ExistsUnitPairingMatrix : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), ∃ J : PadicIntMatrix l X.w, IsUnit J ∧
  ∀ r t y f D, Kf X (J *ᵥ t) r y f D → IsDivisorFamilyVector X r (M := 0) ![] ![] ![] D (-t)
def ExistsPicardTorsionPairingDatum : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), ∃ pc J, IsPicardTorsionPairingDatum X pc J
def StableDivisorCocycle : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), ∀ (k' : FinitePadicSubfield l) Z, X.k.1 ≤ k'.1 →
  ((∀ σ, IsIsometryFixingField k' σ → B.HDiv.push (X.sL σ) Z = Z) → ∃ c, IsStableDivisorClass X k' Z c) ∧
  ∀ c, IsStableDivisorClass X k' Z c → IsContinuousMatrixCocycle₃ k' X.A c ∧ (DiffersBySplitClassAtAllLevels X.ι X.k X.ρ X.s → Sv X.A c) ∧
    ∀ t : PadicIntVector l X.w, ∃ c', IsStableDivisorClass X k' Z c' ∧ ∀ σ, IsIsometryFixingField k' σ → c' σ = c σ + X.A σ *ᵥ t - t
def U1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), ∀ ex δ p, IsPadicExponential ex → IsSufficientlySmallDistance X.ι (l ^ X.N) X.u X.v δ → IsClosePointPair X.ι X.u X.v δ p →
  (∃! Λ, IsExponentialOfPointPair X ex p Λ) ∧ ∀ Λ P P' a, IsExponentialOfPointPair X ex p Λ → LiesBelowPlace X P p.2.1 → LiesBelowPlace X P' p.2.2 →
    (∃! x, IsCompatibleRootApproximation X p P P' a x) ∧ ∀ x, IsCompatibleRootApproximation X p P P' a x → x 0 = ex (∑ i, zc (a i) * Λ i)
def FermatCurveAbelTheorem : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), ∀ ex δ (π : ChartPointPair L →₀ ℤ) (Λ : ChartPointPair L → Fin X.w → ℂ_[l]), IsPadicExponential ex →
  IsSufficientlySmallDistance X.ι (l ^ X.N) X.u X.v δ → (∀ p ∈ π.support, IsClosePointPair X.ι X.u X.v δ p ∧ IsExponentialOfPointPair X ex p (Λ p)) → bd π ∈ B.Prin SectionDatumSenTheory.Qb L → (π.sum fun p m => m • Λ p) = 0
def PointPairCocycleOrthogonality : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), ∀ δ p pc J k' c' c, IsSufficientlySmallDistance X.ι (l ^ X.N) X.u X.v δ → IsClosePointPair X.ι X.u X.v δ p →
  IsPicardTorsionPairingDatum X pc J → Up X k' → IsFixedPointPair X k' p → IsStableDivisorClass X k' (bd (Finsupp.single p 1)) c' → IsContinuousMatrixCocycle₃ k' X.A c → Sv X.A c → CupProductIsCoboundary₂ k' X.A J c' c
def FermatCurveFinitePointSet : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), ∀ S : Finset (Pt L), (∀ z ∈ S, MemOpenDiscOfRadius X.ι X.u l z) → ∃ η > (0 : ℝ), ∀ D : CurveDivisor L,
  ∃ φ D', IsDivisorOfFunction φ D' ∧ ∀ z ∈ S, ∀ z', X.u ∈ z'.1 → ds X.ι X.u X.v z z' ≤ η → D' z' = D z'
def FermatCurveDifferentialValues : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), ∀ ex δ z, IsPadicExponential ex → IsSufficientlySmallDistance X.ι (l ^ X.N) X.u X.v δ → MemOpenDiscOfRadius X.ι X.u (rb l false) z →
  ∃ (ω : _) (K η : ℝ), 0 < η ∧ IsDifferentialValueAt X z ω ∧ ∀ z' Λ, IsClosePointPair X.ι X.u X.v η (false, z, z') → IsExponentialOfPointPair X ex (false, z, z') Λ →
    ‖Λ - vl X.ι z' (ce z X.u) • ω‖ ≤ K * ‖vl X.ι z' (ce z X.u)‖ ^ 2
def FermatSectionDiscProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), ∀ ω : Pt L → Fin X.w → ℂ_[l], (∀ z, MemOpenDiscOfRadius X.ι X.u (rb l false) z → IsDifferentialValueAt X z (ω z)) →
  ∃ (g : ℕ) (z : Fin g → Pt L), X.w = 2 * g ∧ (∀ i, MemOpenDiscOfRadius X.ι X.u (rb l false) (z i)) ∧ LinearIndependent ℂ_[l] fun i => ω (z i)
def FermatCurveExponentialRank : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), ∀ ex δ, IsPadicExponential ex → IsSufficientlySmallDistance X.ι (l ^ X.N) X.u X.v δ → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
  Up X k' ∧ ∃ (M : ℕ) (p : Fin M → ChartPointPair L) (Λ : _), 2 * M = X.w * Module.finrank ℚ_[l] k'.1 ∧
    (∀ i, IsClosePointPair X.ι X.u X.v δ (p i) ∧ IsFixedPointPair X k' (p i) ∧ IsExponentialOfPointPair X ex (p i) (Λ i)) ∧ LinearIndependent ℚ_[l] Λ
def FermatCurveNearbyPoints : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), ∀ (δ : ℝ) k' a, 0 < δ → Up X k' → (∀ σ, IsIsometryFixingField k' σ → B.HPlace.push (X.sL σ) a = a) →
  ∃ M : ℕ, 0 < M ∧ ∀ E : CurveDivisor L, E.deg = 0 → (∀ σ, IsIsometryFixingField k' σ → dP X σ E = 0) →
    ∃ π : ChartPointPair L →₀ ℤ, (∀ p ∈ π.support, IsClosePointPair X.ι X.u X.v δ p) ∧ M • E - bd π ∈ B.Prin SectionDatumSenTheory.Qb L
def T0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), ∀ t, (HoldsOnOpenSubgroup₂ fun σ => X.A σ *ᵥ t = t) → t = 0
def PointPairCocycleIndependence : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), ∀ ex δ k' (M : ℕ) (p : Fin M → ChartPointPair L) Λ c, IsPadicExponential ex → IsSufficientlySmallDistance X.ι (l ^ X.N) X.u X.v δ → Up X k' →
  (∀ i, IsClosePointPair X.ι X.u X.v δ (p i) ∧ IsFixedPointPair X k' (p i) ∧ IsExponentialOfPointPair X ex (p i) (Λ i) ∧ IsStableDivisorClass X k' (bd (Finsupp.single (p i) 1)) (c i)) →
  LinearIndependent ℚ_[l] Λ → CocyclesLinearIndependent k' (Sum.elim c fun (i : Fin X.w) σ => X.A σ *ᵥ Pi.single i 1 - Pi.single i 1)
def B0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), ∀ pc J c r, IsPicardTorsionPairingDatum X pc J → DiffersBySplitClassAtAllLevels X.ι X.k X.ρ X.s → IsContinuousMatrixCocycle₃ X.k X.A c → Sv X.A c →
  ∃ E : CurveDivisor L, E.deg = 0 ∧ ∀ σ, IsIsometryFixingField X.k σ → dP X σ E = pc r (c σ)
def ExistsFixedCurvePoint : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), IsPt X.ι X.k X.s → ∃ a : Pt L, ∀ σ, IsIsometryFixingField X.k σ → B.HPlace.push (X.sL σ) a = a
end PadicSections.G.SenCyclotomicExtensions
