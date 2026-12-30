import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.Density
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.SingleWord
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.TensorSquares

noncomputable section

namespace PadicSections
namespace G
namespace Loc

section
variable {O R W : Type} [CommRing O] [CommRing R] [Algebra O R] (D : D6 O R W)

def D6.AdmissibleGlobalClauses : Prop := IsUnit (algebraMap O R D.p) ∧ Antitone D.B ∧ Antitone D.Λ ∧
  (∀ u ∈ D.U, u ∈ D.Λ 0) ∧ D.x ∈ D.B 0 ∧
  (∀ s : R, (D.p • s ∈ D.H → s ∈ D.H) ∧ (s ∈ D.H' → D.x * s ∈ D.H) ∧ (s ∈ D.H → ∃ n, s ∈ D.B n)) ∧
  (∀ n m, D.B n * D.B m ≤ D.B (n + m)) ∧
  (∀ n, D.Λ n ≤ D.H ⊓ D.B (n - D.C) ∧ (∀ s ∈ D.Λ n, D.p • s ∈ D.Λ (n + 1)) ∧
    ∀ s : R, D.p • s ∈ D.B (n + 1) ↔ s ∈ D.B n)

def D6.AdmissibleScaleClauses : Prop := ∀ n : ℕ,
  (∀ γ, n ≤ D.dp γ + D.C → D.g n γ ∈ D.Λ (n - 2 * D.C) ∧
    ∀ m ≤ n, D.g n γ - D.g m γ ∈ D.B ⌊2 * m - D.l m⌋) ∧
  (∀ s ∈ D.Λ n, ∃ k, D.HasSupportDepthGe n k ∧ s - (k.sum fun γ c => c • D.g n γ) ∈ D.B (4 * n))

def D6.AdmissibleFinalScaleClause : Prop := ∀ n : ℕ,
  ∀ k (N : ℤ), D.HasSupportDepthGe n k → (k.sum fun γ c => c • D.g n γ) ∈ D.B N ⊔ D.H'.map (LinearMap.mul O R D.x) →
    D.Z (min N (2 * n) - D.l n) k
end

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ) (ρ₀ : ℚ) (f : ℕ) [NeZero f] (R : ValuedFrobeniusRingDatum p P) (β : CyclicWittTuple p f P) (Y : CyclicFrameData p f (P := P))

def IsTruncatedFrameChoice {O W : Type} [CommRing O] [Algebra O R.B] (o : O →+* WittFractionField p P) (D : D6 O R.B W) (U : UntiltData p R)
    (z : P) (b : WittFractionField p P) (a : R.B) (G : ℕ → P → CyclicWittTuple p f P) (pt : W → P) (c₂ n₀ : ℕ) : Prop :=
  IsFrobeniusFixedRing p f o ∧ o D.p = p ∧ (∀ c, algebraMap O R.B c = R.j (o c)) ∧ D.x = a ∧ HasHeightAtRadius p R U.ρ 0 a ∧
  (D.H : Set R.B) = TwistedFrobeniusEigenvectors p f R f (b2 p f β) ∧ (D.H' : Set R.B) = TwistedFrobeniusEigenvectors p f R (f - 1) (b2 p f β / b) ∧
  (∀ (n : ℤ) (s : R.B), s ∈ D.B n ↔ HasHeightAtRadius p R U.ρ n s) ∧
  (∀ (n : ℤ) (s : R.B), s ∈ D.Λ n ↔ D.p ^ (-n).toNat • s ∈ DensityFiltrationSet p ι ρ₀ f R β Y (max n.toNat n₀)) ∧
  (∀ u, u ∈ D.U ↔ ∃ (e : ℕ) (s : R.B), p ^ c₂ ≤ e ∧ e ≤ p ^ (c₂ + f) ∧
    Og p ι ρ₀ f R β 1 (Pi.single 0 (tm p z ^ e)) s ∧ u = D.p ^ n₀ • s) ∧
  (∀ (N : ℚ) k, D.Z N k ↔ CongruentModFrobeniusCoboundary p f ⌊N⌋ (WittLinearCombination p o (Y.cl ∘ pt) k) 0) ∧
  (∀ γ, n₀ ≤ D.dp γ + c₂ ∧ IsDeepLevelZero p ι ((p : ℚ) ^ D.dp γ) (pt γ) ∧
    ∀ n : ℕ, Og p ι ρ₀ f R β 1 (G (min (max n n₀ - c₂) (D.dp γ)) (pt γ)) (D.g n γ)) ∧
  ∀ (m : ℕ) (a' : P) (E : ℚ), n₀ ≤ m + c₂ → IsDeepLevelZero p ι ((p : ℚ) ^ m) a' →
    ∃ γ, m ≤ D.dp γ ∧ IsDeepLevelZero p ι E (a' - pt γ)

def Lc {O W : Type} [CommRing O] [Algebra O R.B] (D : D6 O R.B W) (U : UntiltData p R) (z : P) : Prop :=
  ∃ la : P, la ≠ 0 ∧ ∀ (n : ℕ) (x : P), x = 1 ∨ x ^ p ^ n = z → ∃ s, D.p ^ (n + D.C) • s ∈ D.Λ n ∧
    U.w (U.sh (la * x)) + ((U.ρ / 2 : ℚ) : WithTop ℚ) ≤ U.w (U.θ s - U.sh (la * x))

def Y0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) [NeZero f] (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (β : CyclicWittTuple p f P) (Y : CyclicFrameData p f (P := P)) (U : UntiltData p R) (z : P) (b : WittFractionField p P) (a y : R.B) (c : ℕ)
    (G σ : ℕ → P → CyclicWittTuple p f P), 100 < f → ι z = HahnSeries.single 1 1 →
    (∃ ζ : P, IsPrimitiveRoot ζ (p ^ f - 1)) → Y.IsAdmissibleCyclicFrame p ι f β → 1 ≤ Y.C → DensityVectorCondition p ι ρ₀ f R β Y U b a y →
    2 * ρ₀ ≤ U.ρ → IsTruncatedFrameFamily p ι f β Y c G σ →
    ∃ c₁ : ℕ, ∀ c₂ ≥ c₁, ∃ n₁ : ℕ, ∀ n₀ ≥ n₁, ∃ C₁ : ℕ, ∀ (O W : Type) [CommRing O] [Algebra O R.B]
    (o : O →+* WittFractionField p P) (D : D6 O R.B W) (pt : W → P), IsTruncatedFrameChoice p ι ρ₀ f R β Y o D U z b a G pt c₂ n₀ → C₁ ≤ D.C →
    (D.AdmissibleGlobalClauses)))

def AdmissibleDataStatementL : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) [NeZero f] (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (β : CyclicWittTuple p f P) (Y : CyclicFrameData p f (P := P)) (U : UntiltData p R) (z : P) (b : WittFractionField p P) (a y : R.B) (c : ℕ)
    (G σ : ℕ → P → CyclicWittTuple p f P), 100 < f → ι z = HahnSeries.single 1 1 →
    (∃ ζ : P, IsPrimitiveRoot ζ (p ^ f - 1)) → Y.IsAdmissibleCyclicFrame p ι f β → 1 ≤ Y.C → DensityVectorCondition p ι ρ₀ f R β Y U b a y →
    2 * ρ₀ ≤ U.ρ → IsTruncatedFrameFamily p ι f β Y c G σ →
    ∃ c₁ : ℕ, ∀ c₂ ≥ c₁, ∃ n₁ : ℕ, ∀ n₀ ≥ n₁, ∃ C₁ : ℕ, ∀ (O W : Type) [CommRing O] [Algebra O R.B]
    (o : O →+* WittFractionField p P) (D : D6 O R.B W) (pt : W → P), IsTruncatedFrameChoice p ι ρ₀ f R β Y o D U z b a G pt c₂ n₀ → C₁ ≤ D.C →
    (D.AdmissibleScaleClauses)))

def AdmissibleDataStatementC : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) [NeZero f] (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (β : CyclicWittTuple p f P) (Y : CyclicFrameData p f (P := P)) (U : UntiltData p R) (z : P) (b : WittFractionField p P) (a y : R.B) (c : ℕ)
    (G σ : ℕ → P → CyclicWittTuple p f P), 100 < f → ι z = HahnSeries.single 1 1 →
    (∃ ζ : P, IsPrimitiveRoot ζ (p ^ f - 1)) → Y.IsAdmissibleCyclicFrame p ι f β → 1 ≤ Y.C → DensityVectorCondition p ι ρ₀ f R β Y U b a y →
    2 * ρ₀ ≤ U.ρ → IsTruncatedFrameFamily p ι f β Y c G σ →
    ∃ c₁ : ℕ, ∀ c₂ ≥ c₁, ∃ n₁ : ℕ, ∀ n₀ ≥ n₁, ∃ C₁ : ℕ, ∀ (O W : Type) [CommRing O] [Algebra O R.B]
    (o : O →+* WittFractionField p P) (D : D6 O R.B W) (pt : W → P), IsTruncatedFrameChoice p ι ρ₀ f R β Y o D U z b a G pt c₂ n₀ → C₁ ≤ D.C →
    (D.AdmissibleFinalScaleClause ∧ ∀ γ, CongruentModFrobeniusCoboundary p f ((D.dp γ : ℤ) - D.C) (Y.cl (pt γ)) 0 ∧ ∀ (n : ℕ) (k : WittFractionField p P),
      n ≤ D.dp γ + D.C → IsBoundaryClass p ι ρ₀ f R U b a (U.θ (D.g n γ * y)) k →
      CongruentModFrobeniusCoboundary p f ⌊2 * (n : ℚ) - D.l n⌋ k (Y.cl (pt γ)))))

def AdmissibleDataStatementT : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) [NeZero f] (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (β : CyclicWittTuple p f P) (Y : CyclicFrameData p f (P := P)) (U : UntiltData p R) (z : P) (b : WittFractionField p P) (a y : R.B) (c : ℕ)
    (G σ : ℕ → P → CyclicWittTuple p f P), 100 < f → ι z = HahnSeries.single 1 1 →
    (∃ ζ : P, IsPrimitiveRoot ζ (p ^ f - 1)) → Y.IsAdmissibleCyclicFrame p ι f β → 1 ≤ Y.C → DensityVectorCondition p ι ρ₀ f R β Y U b a y →
    2 * ρ₀ ≤ U.ρ → IsTruncatedFrameFamily p ι f β Y c G σ →
    ∃ c₁ : ℕ, ∀ c₂ ≥ c₁, ∃ n₁ : ℕ, ∀ n₀ ≥ n₁, ∃ C₁ : ℕ, ∀ (O W : Type) [CommRing O] [Algebra O R.B]
    (o : O →+* WittFractionField p P) (D : D6 O R.B W) (pt : W → P), IsTruncatedFrameChoice p ι ρ₀ f R β Y o D U z b a G pt c₂ n₀ → C₁ ≤ D.C →
    (D.Y2)))

def AdmissibleDataStatementG : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) [NeZero f] (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (β : CyclicWittTuple p f P) (Y : CyclicFrameData p f (P := P)) (U : UntiltData p R) (z : P) (b : WittFractionField p P) (a y : R.B) (c : ℕ)
    (G σ : ℕ → P → CyclicWittTuple p f P), 100 < f → ι z = HahnSeries.single 1 1 →
    (∃ ζ : P, IsPrimitiveRoot ζ (p ^ f - 1)) → Y.IsAdmissibleCyclicFrame p ι f β → 1 ≤ Y.C → DensityVectorCondition p ι ρ₀ f R β Y U b a y →
    2 * ρ₀ ≤ U.ρ → IsTruncatedFrameFamily p ι f β Y c G σ →
    ∃ c₁ : ℕ, ∀ c₂ ≥ c₁, ∃ n₁ : ℕ, ∀ n₀ ≥ n₁, ∃ C₁ : ℕ, ∀ (O W : Type) [CommRing O] [Algebra O R.B]
    (o : O →+* WittFractionField p P) (D : D6 O R.B W) (pt : W → P), IsTruncatedFrameChoice p ι ρ₀ f R β Y o D U z b a G pt c₂ n₀ → C₁ ≤ D.C →
    (D.G1 ∧ D.G2)))

def AdmissibleDataStatementW : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) [NeZero f] (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (β : CyclicWittTuple p f P) (Y : CyclicFrameData p f (P := P)) (U : UntiltData p R) (z : P) (b : WittFractionField p P) (a y : R.B) (c : ℕ)
    (G σ : ℕ → P → CyclicWittTuple p f P), 100 < f → ι z = HahnSeries.single 1 1 →
    (∃ ζ : P, IsPrimitiveRoot ζ (p ^ f - 1)) → Y.IsAdmissibleCyclicFrame p ι f β → 1 ≤ Y.C → DensityVectorCondition p ι ρ₀ f R β Y U b a y →
    2 * ρ₀ ≤ U.ρ → IsTruncatedFrameFamily p ι f β Y c G σ →
    ∃ c₁ : ℕ, ∀ c₂ ≥ c₁, ∃ n₁ : ℕ, ∀ n₀ ≥ n₁, ∃ C₁ : ℕ, ∀ (O W : Type) [CommRing O] [Algebra O R.B]
    (o : O →+* WittFractionField p P) (D : D6 O R.B W) (pt : W → P), IsTruncatedFrameChoice p ι ρ₀ f R β Y o D U z b a G pt c₂ n₀ → C₁ ≤ D.C →
    (D.LatticeHeightComparison ∧ D.LatticeApproximationDensity ∧ Lc p R D U z)))

end Loc
end G
end PadicSections
