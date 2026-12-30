import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.PointAndCusp
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.Extensions
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PrimitiveClasses.InductiveStep
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.ProLSectionsOverRationals
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HR
abbrev Qb := SectionDatumSenTheory.Qb
abbrev AbsoluteGaloisGroupRat₃ := HE.GK ℚ
section D
variable {l : ℕ} [Fact l.Prime] {E : PruferCharEmbedding l} (ι : Qb →+* ℂ_[l]) {e : PruferGroup l → Qb}
abbrev ProLSectionHom (l : ℕ) (W : Subgroup AbsoluteGaloisGroupRat₃) := W →* Fin0.TripodPairGroup ℚ l
def pi (a : Fin0.TripodPairGroup ℚ l) : TripodTowerAut l := a.1.2
def sg (s : ProLSectionHom l ⊤) (g : AbsoluteGaloisGroupRat₃) : TripodTowerAut l := pi (s ⟨g, trivial⟩)
def rs (σ : Au l) : AbsoluteGaloisGroupRat₃ := epsilon fun g : AbsoluteGaloisGroupRat₃ => ∀ c, ι (g c) = σ (ι c)
def IsOddPrimeMatrixDatum (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3) : Prop := l ≠ 2 ∧ (∀ y, ι (e y) = E.1 y) ∧ IsRelativeHomologyAction E e X U
def IsDegreeOneFrobeniusOff (S : Set (ValuationSubring ℚ)) (p : ℕ) (g : AbsoluteGaloisGroupRat₃) (u : ValuationSubring Qb) : Prop :=
  p.Prime ∧ u ≠ ⊤ ∧ HE.below u ∉ S ∧ HE.Fr p g u 1
def IsUnramifiedWithFrobeniusPoints (S : Set (ValuationSubring ℚ)) (s : ProLSectionHom l ⊤) : Prop := S.Finite ∧ Fin0.ContainsPlacesOverPrime l S ∧ Fin0.IsSectionInertiaCommuting l ⊤ S s ∧
  ∀ p g u, IsDegreeOneFrobeniusOff S p g u → ∃ V x, TwoAdicTowerPoints.LiesOverResiduePoint l u V x ∧ Fin0.PreservesValuationSubring (s ⟨g, trivial⟩) V
def SectionFixesRationalPoint (s : ProLSectionHom l ⊤) : Prop := ∃ (x : ℚ) (V : ValuationSubring (Fin0.TM ℚ l)), TwoAdicTowerPoints.LiesOverResiduePoint l ⊤ V (x : Qb) ∧ ∀ g, Fin0.PreservesValuationSubring (s g) V
def FixesPrimePowerRootsOfUnity (l : ℕ) (g : AbsoluteGaloisGroupRat₃) : Prop := ∀ (m : ℕ) (z : Qb), z ^ l ^ m = 1 → g z = z
def ActsOnConstantsAs (π : TripodTowerAut l) (g : AbsoluteGaloisGroupRat₃) : Prop := FixesLineCoordinate l a3 π ∧ ∀ c, π (cM l a3 c) = cM l a3 (g c)
def Og (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (π : TripodTowerAut l) (σ : Au l) : Prop :=
  Iso σ ∧ ∃ g, ActsOnConstantsAs π g ∧ ∀ y y', g (e y) = e y' → σ (E.1 y) = E.1 y'
def IsPrimePowerRootOfCoordinate (x : MarkedLineTower l a3) : Prop := ∃ j, x ^ l ^ j = tM l a3
def R2 (w : MarkedLineTower l a3) : Prop := ∃ m, IsPrimePowerRootOfCoordinate (1 - w ^ l ^ m)
def FixesKummerTower (π : TripodTowerAut l) : Prop := (∃ g, ActsOnConstantsAs π g ∧ FixesPrimePowerRootsOfUnity l g) ∧ ∀ x, IsPrimePowerRootOfCoordinate x → π x = x
def pl (x : PruferNode l 2) : PruferNode l 3 := ![x 0, -x 1, x 1]
def mb (j : ℕ) (y : PruferGroup l) : PruferNode l 2 := ![y, l ^ j • y]
def HoldsInfinitelyOftenAtLevels (P : PruferNode l 2 → Prop) : Prop := {j : ℕ | {y : PruferGroup l | P (mb j y)}.Infinite}.Infinite
structure Lc (E : PruferCharEmbedding l) (U : TripodTowerAut l → NodeMatrixFamily l 3) (s : ProLSectionHom l ⊤) (P : Pc ι) (s₀ : Au l → TripodTowerAut l) (Y : NodeMatrixFamily l 3) : Prop where
  pos : tM l a3 ∈ P.W ∧ SenCyclotomicExtensions.pv P (tM l a3) ≠ 1
  sec : ∀ k, Sec ι k s₀
  kp : ∀ σ, Iso σ → Kq P P (s₀ σ) σ ∧ (∃ c ∈ Fpp l, ∀ z, s₀ σ z = c (sg s (rs ι σ) z)) ∧
    ∀ x, Y x * U (sg s (rs ι σ)) x = U (s₀ σ) x * (Y x).map σ
  one : (∀ i j, IsIwasawaFunction₂ E fun x => Y x i j) ∧ ∀ x, (Y x).det = 1 ∧ (Wall x → Y x = 1)
def HasCommonEigenvector (U : TripodTowerAut l → NodeMatrixFamily l 3) (s : ProLSectionHom l ⊤) (x : PruferNode l 3) (P : AbsoluteGaloisGroupRat₃ → Prop) : Prop :=
  ∃ v ≠ 0, ∀ g, P g → ∃ c : ℂ_[l], U (sg s g) x *ᵥ v = c • v
def NoOpenCommonEigenvector (U : TripodTowerAut l → NodeMatrixFamily l 3) (s : ProLSectionHom l ⊤) (x : PruferNode l 3) : Prop := ∀ W : Subgroup AbsoluteGaloisGroupRat₃, IsOpen (W : Set AbsoluteGaloisGroupRat₃) → ¬ HasCommonEigenvector U s x (· ∈ W)
def Kw {ι : Qb →+* ℂ_[l]} (P : Pc ι) (π : TripodTowerAut l) : Prop := ∀ z, π z ∈ P.W ↔ z ∈ P.W
def IsProperNonvanishing {ι : Qb →+* ℂ_[l]} (P : Pc ι) : Prop := P.W ≠ ⊤ ∧ SenCyclotomicExtensions.pv P (tM l a3) ≠ 0
structure PlaneMatrixData (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3) (ρ : PruferNode l 2 → MarkedLineTower l a3) (V : TripodTowerAut l → NodeMatrixFamily l 2) : Prop where
  roots₂ : Rts (q3 l) ρ
  eq : ∀ π σ, Og E e π σ → (∀ i j, IsIwasawaFunction₂ E fun x => V π x i j) ∧
    (∀ x, (of ![![1, 0], X.d (X.γ 1) (pl x)])ᵀ * V π x = U π (pl x) * (of ![![1, 0], X.d (X.γ 1) (pl x)])ᵀ.map σ) ∧
    (∀ π' σ', Og E e π' σ' → ∀ x, V (π * π') x = V π x * (V π' x).map σ) ∧
    ∀ κ y, IsKummerCharacter₄ e ρ π κ → ∃ b ≠ (0 : ℂ_[l]), V π ![y, 0] = b • !![E.1 (κ ![y, 0]), 0; 0, 1] ∧ (σ = 1 → b = 1)
def IsCongruentToOneMatrix (E : PruferCharEmbedding l) (A N : NodeMatrixFamily l 2) : Prop := (∀ i j, IsIwasawaFunction₂ E fun x => N x i j) ∧ ∀ x, A x = 1 + S E (x 1) • N x
def ms (E : PruferCharEmbedding l) (j i : ℕ) (f : PruferNode l 2 → ℂ_[l]) : ℂ_[l] :=
  ((l : ℂ_[l]) ^ j)⁻¹ * ∑ᶠ y ∈ {y : PruferGroup l | l ^ j • y = 0}, f ![y, 0] / E.1 y ^ i
def IsKummerCocycleValue (E : PruferCharEmbedding l) (π : TripodTowerAut l) (a : MarkedLineTower l a3) (c : ℤ_[l]) : Prop :=
  ∀ m w, w ^ l ^ m = a → ∃ r, ι r = SenCyclotomicExtensions.ez E m c ∧ π w = cM l a3 r * w
end D
def H1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S s, IsUnramifiedWithFrobeniusPoints S s → H0 fun σ => U (sg s (rs ι σ))
def OddPrimeMatrixDatumProposition : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S s P s₀ Y, IsUnramifiedWithFrobeniusPoints S s → Lc ι E U s P s₀ Y →
  ∀ᶠ j in atTop, ∀ᶠ y in cofinite, NoOpenCommonEigenvector U s (pl (mb j y)) → IsProperNonvanishing P ∧ ∃ W : Subgroup AbsoluteGaloisGroupRat₃, IsOpen (W : Set AbsoluteGaloisGroupRat₃) ∧
    ∀ g ∈ W, ∀ π, ActsOnConstantsAs π g → Kw P π → Y (pl (mb j y)) * U (sg s g) (pl (mb j y)) = U π (pl (mb j y)) * Y (pl (mb j y))
def OddPrimeLawOverRat : Prop := ∀ l : ℕ, l.Prime → l ≠ 2 → ∀ S : Set (ValuationSubring ℚ), S.Finite → Fin0.ContainsPlacesOverPrime l S → PrimitiveClassesOddPrime.Lw l S
def OddPrimeLawReduction : Prop := H1 → OddPrimeMatrixDatumProposition → OddPrimeLawOverRat
section J
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k]
def CharacterJacobiSumElement (Q : ℕ) (ρ : k → ℂ_[l]) : MonoidAlgebra ℂ_[l] kˣ := -∑ᶠ u ∈ {u : kˣ | u ^ Q = u}, MonoidAlgebra.single u (ρ (1 - u))
def IsOrderLCharacter (Q : ℕ) (ρ : k → ℂ_[l]) : Prop := ρ 0 = 0 ∧ (∃ x ≠ 0, x ^ Q = x ∧ ρ x ≠ 1) ∧
  ∀ x, x ^ Q = x → (x ≠ 0 → ρ x ^ l = 1) ∧ ∀ y, y ^ Q = y → ρ (x * y) = ρ x * ρ y
def cf (Q : ℕ) (ρ : k → ℂ_[l]) (s : ℕ) (z : kˣ) : ℂ_[l] := (CharacterJacobiSumElement Q ρ ^ l ^ s).coeff z / (l : ℂ_[l]) ^ s
def IsIndexOfOneSubRoot (l p m₀ m a : ℕ) (z : k) (I : ℤ) : Prop := ∃ Z : k, Z ^ l ^ a = z ∧ (1 - Z) ^ ((p ^ l ^ a - 1) / l ^ (m₀ + a) * m) = Z ^ (m * I)
end J
def J1 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p.Prime → l ≠ 2 → ∀ (f M s : ℕ) (ρ : k → ℂ_[l]) (ind : k → ℤ), 0 < f → M ≤ s → IsOrderLCharacter (p ^ f) ρ →
  (∀ x ≠ 0, ∀ y ≠ 0, x ^ p ^ f = x → y ^ p ^ f = y → (l : ℤ) ^ M ∣ ind (x * y) - ind x - ind y) → ∀ y : kˣ, y ^ p ^ f = y → y ≠ 1 →
  ‖ind y * cf (p ^ f) ρ (s + 2) y - ((1 - ρ y) * ind (1 - y) - ind y)‖ ≤ (l : ℝ) ^ 2 / (l : ℝ) ^ M
def J2 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p.Prime → l ≠ 2 → ∀ (f : ℕ) (ρ : k → ℂ_[l]), 0 < f → IsOrderLCharacter p ρ →
  MonoidAlgebra.mapDomain (fun u : kˣ => u ^ ((p ^ f - 1) / (p - 1))) (CharacterJacobiSumElement (p ^ f) fun x => ρ (x ^ ((p ^ f - 1) / (p - 1)))) = CharacterJacobiSumElement p ρ ^ f
def J3 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p.Prime → l ≠ 2 → ∀ (m₀ m a : ℕ) (ρ : k → ℂ_[l]), p = l ^ m₀ * m + 1 → ¬ l ∣ m → IsOrderLCharacter p ρ → ∃ c : ℂ_[l],
  ∀ s ≥ m₀ + 2 * a + 2, ∀ (z : kˣ) I, z ^ p = z → ρ z ≠ 1 → IsIndexOfOneSubRoot l p m₀ m a (z : k) I → ‖m * cf p ρ s z - (1 - ρ z) * I - c‖ ≤ (l : ℝ) ^ 2 / (l : ℝ) ^ a
def J4 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p.Prime → l ≠ 2 → ∀ μ, p = l * μ + 1 → ∃ ρ : k → ℂ_[l], IsOrderLCharacter p ρ ∧ ∀ (n : ℕ) (z : Fin n → kˣ) (c : Fin n → ℤ),
  (∀ i, z i ^ p = z i ∧ z i ≠ 1) → Tendsto (fun s => ∑ i, c i * cf p ρ s (z i)) atTop (nhds 0) →
    ∑ i, (c i : k) * (1 - z i ^ (μ + 1)) / (z i - 1) = 0
def S1 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p.Prime → l ≠ 2 → ∀ (m₀ m n : ℕ) (z : Fin n → k) (c : Fin n → ℤ) (ξ : k), p = l ^ (m₀ + 1) * m + 1 → ¬ l ∣ m → ξ ≠ 1 → ξ ≠ 0 →
  (∀ i, z i ^ p = z i ∧ z i ^ (l ^ m₀ * m) = ξ) → ∑ i, c i = 0 →
  (∀ a, ∃ I : Fin n → ℤ, (∀ i, IsIndexOfOneSubRoot l p (m₀ + 1) m a (z i) (I i)) ∧ (l : ℤ) ^ a ∣ ∑ i, c i * I i) → ∑ i, (c i : k) / (1 - z i) = 0
def IsContinuousOpenSection {l : ℕ} {W : Subgroup AbsoluteGaloisGroupRat₃} (s : ProLSectionHom l W) : Prop := IsOpen (W : Set AbsoluteGaloisGroupRat₃) ∧ Continuous s ∧ ∀ g, Fin0.Tpi ℚ l (s g) = g
def SectionOpenSubgroupExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (W : Subgroup AbsoluteGaloisGroupRat₃) (s : ProLSectionHom l W), l ≠ 2 → IsContinuousOpenSection s → ∃ W' : Subgroup AbsoluteGaloisGroupRat₃, IsOpen (W' : Set AbsoluteGaloisGroupRat₃) ∧
  ∀ g : W, g.1 ∈ W' → ∃ h : W, (∀ z : Qb, z ^ l = 1 → h.1 z = z) ∧ FixesKummerTower (pi (s (g⁻¹ * h ^ l)))
def ResiduesOverPointPlace : Prop := ∀ (l p : ℕ) [Fact l.Prime] (u : ValuationSubring Qb) (V : ValuationSubring (MarkedLineTower l a3)) (x : Qb) (π : Fin0.TripodPairGroup ℚ l),
  p.Prime → p ≠ l → u ≠ ⊤ → HE.Fr p (Fin0.Tpi ℚ l π) u 1 → TwoAdicTowerPoints.LiesOverResiduePoint l u V x → Fin0.PreservesValuationSubring π V → IsAlgClosed (GenusZeroSpecialisation.ClosureResidueField u) ∧ CharP (GenusZeroSpecialisation.ClosureResidueField u) p ∧
  (∃ (O : Subring (MarkedLineTower l a3)) (r : O →+* GenusZeroSpecialisation.ClosureResidueField u), (∀ c ∈ u, ∃ h : cM l a3 c ∈ O, r ⟨_, h⟩ = GenusZeroSpecialisation.resOr u c) ∧
    (∃ h : tM l a3 ∈ O, r ⟨_, h⟩ = GenusZeroSpecialisation.resOr u x) ∧ (∀ z m, 0 < m → z ^ m ∈ O → z ∈ O) ∧ ∀ z z' : O, z'.1 = pi π z → r z' = r z ^ p) ∧
  ∃ (a : ℕ → MarkedLineTower l a3) (c : Qb) (j : ℕ), c ^ l ^ j = 1 ∧ a 0 * cM l a3 c = tM l a3 ∧ ∀ i, a (i + 1) ^ l = a i ∧ pi π (a i) = a i
def B1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (W : Subgroup AbsoluteGaloisGroupRat₃) (s s' : ProLSectionHom l W), l ≠ 2 → IsContinuousOpenSection s → IsContinuousOpenSection s' →
  (∀ g x, IsPrimePowerRootOfCoordinate x → pi (s g) x = pi (s' g) x) → (∀ g w, FixesKummerTower (pi (s g)) → R2 w → pi (s g) w = pi (s' g) w) →
  ∃ W' : Subgroup AbsoluteGaloisGroupRat₃, IsOpen (W' : Set AbsoluteGaloisGroupRat₃) ∧ ∀ (p : ℕ) (g : W) u V V' x x', g.1 ∈ W' → p.Prime → p ≠ l → u ≠ ⊤ → HE.Fr p g.1 u 1 →
    TwoAdicTowerPoints.LiesOverResiduePoint l u V x → TwoAdicTowerPoints.LiesOverResiduePoint l u V' x' → Fin0.PreservesValuationSubring (s g) V → Fin0.PreservesValuationSubring (s' g) V' → u.valuation (x - x') < 1
def B0 : Prop := ∀ (l : ℕ) [Fact l.Prime] S (s : ProLSectionHom l ⊤), l ≠ 2 → IsUnramifiedWithFrobeniusPoints S s → ∃ g w, FixesKummerTower (sg s g) ∧ R2 w ∧ sg s g w ≠ w
def G5 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → (∀ σ, Iso σ → ∀ c, ι (rs ι σ c) = σ (ι c)) ∧ (∀ g π, ActsOnConstantsAs π g → ∃ σ, Og E e π σ ∧ (FixesPrimePowerRootsOfUnity l g → σ = 1)) ∧
  (∀ π σ, Og E e π σ → (∃ φ g, X.Adm φ g σ ∧ (∀ y, φ (X.ρ ![y, 0, 0]) = X.ρ ![y, 0, 0]) ∧ ∀ z : MarkedLineTower l a3, g z = π z) ∧
    (∀ i j, IsIwasawaFunction₂ E fun x => U π x i j) ∧ U π 0 = 1 ∧ ∀ π' σ', Og E e π' σ' → Og E e (π * π') (σ * σ') ∧ ∀ x, U (π * π') x = U π x * (U π' x).map σ) ∧
  ∀ S (s : ProLSectionHom l ⊤) k, IsUnramifiedWithFrobeniusPoints S s → (∀ g, ActsOnConstantsAs (sg s g) g) ∧ Sec ι k fun σ => sg s (rs ι σ)
def P1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∃ ρ V, PlaneMatrixData X U ρ V ∧ ∀ π, FixesKummerTower π → ∃ N, IsCongruentToOneMatrix E (V π) N
def FoxDerivativeKummerMeasures : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ (j : ℕ) (b : Fin 3) (u : PruferGroup l) (c : RatFuncAlgebraicClosure₄) (w : ℕ → ℕ → MarkedLineTower l a4), b ≠ 0 → fr u * (l : ℝ) ^ (j + 1) = 1 →
  (X.W b).1.valuation (X.ρ ![u, 0, 0] - cM l a4 c) < 1 →
  (∀ i m, w i 0 = 1 - cM l a4 (cO (e (i • u)) * c) / X.ρ ![u, 0, 0] ∧ w i (m + 1) ^ l = w i m) →
  ∀ (f : MarkedLineGaloisGroup l a4) (κ : ℕ → ℤ_[l]) (α : Fin 3 → PruferNode l 2 → ℂ_[l]), (∀ y, X.κ f ![y, 0, 0] = 0) →
    (∀ i m, ∃ r, ι r = SenCyclotomicExtensions.ez E m (κ i) ∧ f (w i m) = cM l a4 (cO r) * w i m) →
    (∀ y, X.d f ![y, 0, 0] = α 1 ![y, 0] • X.d (X.γ 1) ![y, 0, 0] + α 2 ![y, 0] • ![1, 0]) →
    ∀ i, ms E (j + 1) i (α b) = -zc (κ i)
def OddPrimeMatrixDatumAuxiliary : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ ρ V, PlaneMatrixData X U ρ V → (∀ j ≠ 0, ∃ x x' : ℕ → MarkedLineTower l a3,
    Set.range x = {z | z ^ l ^ j = tM l a3} ∧ Set.range x' = Set.range x ∧ ∀ π N i, FixesKummerTower π → IsCongruentToOneMatrix E (V π) N →
      ∃ c c', IsKummerCocycleValue ι E π (1 - x i) c ∧ IsKummerCocycleValue ι E π (1 - x' i) c' ∧ ms E j i (N · 1 0) = -zc c ∧ ms E j i (N · 0 1) = zc c') ∧
  ∃ ζ : Qb, IsPrimitiveRoot ζ l ∧ ∀ π N, FixesKummerTower π → IsCongruentToOneMatrix E (V π) N →
    ∃ c, IsKummerCocycleValue ι E π (1 - cM l a3 ζ) c ∧ ms E 1 1 (fun x => N x 0 0 - N x 1 1) = -2 * zc c
def Z1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l), (∀ f : PruferNode l 1 → ℂ_[l], HasGrowthOrder E 0 f → {x | f x = 0}.Infinite → f = 0) ∧
  (∀ f : PruferNode l 2 → ℂ_[l], HasGrowthOrder E 0 f → HoldsInfinitelyOftenAtLevels (fun x => f x = 0) → f = 0) ∧ ∀ p q : PruferNode l 1 → ℂ_[l], HasGrowthOrder E 0 p → HasGrowthOrder E 0 q → q ≠ 0 →
    (∀ σ, Iso σ → ∀ x, σ (p x) * q x = p x * σ (q x)) → ∃ c : ℚ_[l], ∀ x, p x = algebraMap _ _ c * q x
def L3 : Prop := ∀ (F : Type) [Field F] [CharZero F] (W : Set (Matrix (Fin 2) (Fin 2) F)), (∀ A ∈ W, ∀ B ∈ W, A + B ∈ W ∧ (A * B - B * A).det = 0) →
  ∀ A ∈ W, ∀ B ∈ W, (∀ C ∈ W, !![A 0 0 - A 1 1, A 1 0, A 0 1; B 0 0 - B 1 1, B 1 0, B 0 1; C 0 0 - C 1 1, C 1 0, C 0 1].det = 0) ∧
    (A 1 0 * A 0 1 ≠ 0 → (A 1 0 * B 0 1 = A 0 1 * B 1 0 → A 1 0 * (B 0 0 - B 1 1) = (A 0 0 - A 1 1) * B 1 0) ∧
      ∀ τ ≠ 0, !![A 0 0, τ * A 0 1; A 1 0 / τ, A 1 1] ∈ W → !![A 0 0, τ ^ 2 * A 0 1; A 1 0 / τ ^ 2, A 1 1] ∈ W → τ ^ 6 = 1)
def SahLemmaOnValuations : Prop := ∀ (l n : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (w : Fin n → ℕ → ℂ_[l]) (κ : Au l → Fin n → ℤ_[l]) (c : Fin n → ℚ_[l]) i₀,
  (∀ i, w i 0 ∈ k.1 ∧ w i 0 ≠ 0 ∧ (‖w i 0‖ = 1 ↔ i ≠ i₀) ∧ ∀ m, w i (m + 1) ^ l = w i m) →
  (∀ σ, IsCyclotomicKernelElement k σ → (∀ i m, σ (w i m) = SenCyclotomicExtensions.ez E m (κ σ i) * w i m) ∧ ∑ i, c i * κ σ i = 0) → c i₀ = 0
def T0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S s x, IsUnramifiedWithFrobeniusPoints S s → ¬ NoOpenCommonEigenvector U s x → HasCommonEigenvector U s x (FixesPrimePowerRootsOfUnity l)
def T1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S s ρ V, IsUnramifiedWithFrobeniusPoints S s → PlaneMatrixData X U ρ V → HoldsInfinitelyOftenAtLevels (fun x => HasCommonEigenvector U s (pl x) (FixesPrimePowerRootsOfUnity l)) →
  (∃ a : ℕ → MarkedLineTower l a3, a 0 = tM l a3 ∧ ∀ i, a (i + 1) ^ l = a i ∧ ∀ g, sg s g (a i) = a i) ∧ ∃ (c c' : ℚ_[l]) (η : PruferGroup l →+ PruferGroup l),
    ∀ g N y, FixesPrimePowerRootsOfUnity l g → IsCongruentToOneMatrix E (V (sg s g)) N → N ![y, 0] 0 0 - N ![y, 0] 1 1 =
      algebraMap _ _ c * E.1 (η y) * N ![y, 0] 1 0 + algebraMap _ _ c' / E.1 (η y) * N ![y, 0] 0 1
def DerivedSubgroupsFixRoots : Prop := ∀ (l : ℕ) [Fact l.Prime], (∀ c ∈ ClosedCommutatorSubgroup l, ∀ x, IsPrimePowerRootOfCoordinate x → c x = x) ∧ ∀ c ∈ Fpp l, ∀ w, R2 w → c w = w
def A5 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S s P s₀ Y, IsUnramifiedWithFrobeniusPoints S s → Lc ι E U s P s₀ Y → ¬ HoldsInfinitelyOftenAtLevels fun x => HasCommonEigenvector U s (pl x) (FixesPrimePowerRootsOfUnity l)
def GlobalRepresentationProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S s P s₀ Y x (W : Subgroup AbsoluteGaloisGroupRat₃), IsUnramifiedWithFrobeniusPoints S s → Lc ι E U s P s₀ Y → NoOpenCommonEigenvector U s x → IsProperNonvanishing P → IsOpen (W : Set AbsoluteGaloisGroupRat₃) →
  (∀ g ∈ W, ∀ π, ActsOnConstantsAs π g → Kw P π → Y x * U (sg s g) x = U π x * Y x) →
  ∀ g π, FixesPrimePowerRootsOfUnity l g → ActsOnConstantsAs π g → Kw P π → ∃ c : ℂ_[l], Y x * U (sg s g) x = c • (U π x * Y x)
def A6 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S s P s₀ Y g π, IsUnramifiedWithFrobeniusPoints S s → Lc ι E U s P s₀ Y → FixesPrimePowerRootsOfUnity l g → ActsOnConstantsAs π g →
  (HoldsInfinitelyOftenAtLevels fun x => ∃ c : ℂ_[l], Y (pl x) * U (sg s g) (pl x) = c • (U π (pl x) * Y (pl x))) → ∀ w, IsPrimePowerRootOfCoordinate w ∨ R2 w → sg s g (π⁻¹ w) = w
def AlgebraicPointSectionProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] S (s : ProLSectionHom l ⊤) (W : Subgroup AbsoluteGaloisGroupRat₃) (y : Qb) S', IsUnramifiedWithFrobeniusPoints S s → IsOpen (W : Set AbsoluteGaloisGroupRat₃) → S'.Finite →
  (∀ p, ∀ g ∈ W, ∀ u, IsDegreeOneFrobeniusOff S' p g u → ∃ V, TwoAdicTowerPoints.LiesOverResiduePoint l u V y ∧ Fin0.PreservesValuationSubring (s ⟨g, trivial⟩) V) → SectionFixesRationalPoint s
def A7 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S s P s₀ Y, IsUnramifiedWithFrobeniusPoints S s → Lc ι E U s P s₀ Y → IsProperNonvanishing P →
  (∀ g π, FixesPrimePowerRootsOfUnity l g → ActsOnConstantsAs π g → Kw P π → ∀ w, IsPrimePowerRootOfCoordinate w ∨ R2 w → sg s g (π⁻¹ w) = w) → SectionFixesRationalPoint s
def SectionMoveProposition : Prop := ∀ (l : ℕ) [Fact l.Prime] S (s : ProLSectionHom l ⊤) (m : TripodTowerAut l), IsUnramifiedWithFrobeniusPoints S s → (∀ c, m (cM l a3 c) = cM l a3 c) →
  m (tM l a3) ∈ ({tM l a3, 1 - tM l a3, (tM l a3)⁻¹} : Set _) → ∃ s' : ProLSectionHom l ⊤, IsUnramifiedWithFrobeniusPoints S s' ∧ (∀ g, sg s' g = m * sg s g * m⁻¹) ∧ (SectionFixesRationalPoint s' → SectionFixesRationalPoint s)
def L1 : Prop := H1 → ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S (s : ProLSectionHom l ⊤), IsUnramifiedWithFrobeniusPoints S s → ∃ s' P s₀ Y, IsUnramifiedWithFrobeniusPoints S s' ∧ (SectionFixesRationalPoint s' → SectionFixesRationalPoint s) ∧ Lc ι E U s' P s₀ Y
def FamilyMemberExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∃ S s P s₀, IsUnramifiedWithFrobeniusPoints S s ∧ Lc ι E U s P s₀ 1 ∧ IsProperNonvanishing P
end PadicSections.G.ProLSectionsOverRationals
