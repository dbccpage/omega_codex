import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.UnitRootPart
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
def URv : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (N : Type) [Field N] [Algebra ℚ_[l] N] [FiniteDimensional ℚ_[l] N] [TopologicalSpace N]
    [IsModuleTopology ℚ_[l] N] (ι : HR.Qb →+* AlgebraicClosure N)
    (PP : ValuationSubring HR.Qb), PP.valuation (p : HR.Qb) < 1 →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (n : ℕ) (W : GK K →* GL (Fin n) N),
    (∀ i j, Continuous fun g => (W g : Matrix (Fin n) (Fin n) N) i j) →
    (∀ g i j, IsIntegralOverPadicInt l ((W g : Matrix (Fin n) (Fin n) N) i j)) →
  ∀ S : Set (ValuationSubring K), S.Finite →
    (∀ s : ValuationSubring (Cl K), s ≠ ⊤ → below s ∉ S → ∀ g, InertAt g s → W g = 1) →
    (∃ s₀ : ValuationSubring (Cl K), s₀ ≠ ⊤ ∧ below s₀ ∉ S ∧ ∃ g₀, FrobAt g₀ s₀ ∧
      ∃ A : Multiset HR.Qb, EigIs ι (W g₀ : Matrix (Fin n) (Fin n) N) A) →
    (∀ s : ValuationSubring (Cl K), s ≠ ⊤ → below s ∉ S → ∀ g, FrobAt g s →
      ∃ A : Multiset HR.Qb, EigIs ι (W g : Matrix (Fin n) (Fin n) N) A) ∧
    ∃ (S' : Set (ValuationSubring K)) (m Ne : ℕ), S'.Finite ∧ 1 ≤ Ne ∧ ∀ c : ℕ, 1 ≤ c →
      ∃ (Nc : Subgroup (GK K)) (m' : ℕ)
        (U₁ : GK K →* GL (Fin (m + m')) (PP ⧸ Ideal.span {((p : PP) ^ c)}))
        (U₂ : GK K →* GL (Fin m') (PP ⧸ Ideal.span {((p : PP) ^ c)})),
        IsOpen (Nc : Set (GK K)) ∧ Nc.Normal ∧ (∀ g ∈ Nc, U₁ g = 1 ∧ U₂ g = 1) ∧
        (∀ s : ValuationSubring (Cl K), s ≠ ⊤ → below s ∉ S' → ∀ g, InertAt g s → g ∈ Nc) ∧
        ∀ s : ValuationSubring (Cl K), s ≠ ⊤ → below s ∉ S' → ∀ (d : ℕ), DegIs p s d →
          ∀ g, FrobAt g s → ∀ A : Multiset HR.Qb, EigIs ι (W g⁻¹ : Matrix (Fin n) (Fin n) N) A →
            (U₁ g⁻¹ : Matrix (Fin (m + m')) (Fin (m + m')) _).charpoly =
              ((A.filter fun a => PP.valuation a = 1).map fun a => Polynomial.X - Polynomial.C (reduceModPrimePow₃ PP p c a)).prod *
                (U₂ g⁻¹ : Matrix (Fin m') (Fin m') _).charpoly ∧
            ∀ a ∈ A, PP.valuation a ≠ 1 →
              PP.valuation (a ^ Ne) ≤ PP.valuation ((p : HR.Qb) ^ d) ∨
                PP.valuation ((a ^ Ne)⁻¹) ≤ PP.valuation ((p : HR.Qb) ^ d)
structure CoordinateChart (K : Type) [Field K] where
  p : ℕ
  f : ℕ
  m : ℕ
  t : Fin m → K
variable {K : Type} [Field K] (C : CoordinateChart K)
abbrev ClosureCoordinateTuple := Fin C.m → Cl K
abbrev ValuationSubringSet (K : Type) [Field K] := Set (ValuationSubring K)
def Fx (n : ℕ) (x : Cl K) : Prop := x ^ (C.p ^ (C.f * n)) = x
def ValuationLiesOverPoint (s : ValuationSubring (Cl K)) (z : ClosureCoordinateTuple C) : Prop :=
  s ≠ ⊤ ∧ ∀ i, z i ∈ kSet (K := K) C.p ∧ s.valuation (algebraMap K (Cl K) (C.t i) - z i) < 1
def IsAdmissibleCurveCoordinates (ka : Type) [Field ka] [Algebra ka K] (S : ValuationSubringSet K) : Prop :=
  C.p.Prime ∧ Nat.card ka = C.p ^ C.f ∧ Finite ka ∧ B.IsFunField ka K ∧ S.Finite ∧
  (∀ V : ValuationSubring K, V ∉ S → (∀ i, C.t i ∈ V) ∧ ∀ a ∈ V, ∃ b ∈ Algebra.adjoin ka (Set.range C.t), ∃ c ∈ Algebra.adjoin ka (Set.range C.t), V.valuation c = 1 ∧ a * c = b) ∧
  ∀ s s' z, ValuationLiesOverPoint C s z → ValuationLiesOverPoint C s' z → ∃ g ∈ barPart C.p (⊤ : Subgroup (GK K)), act g s = s'
def RationalChartPoints (S : ValuationSubringSet K) (n : ℕ) : Set (ClosureCoordinateTuple C) := {z | (∃ s, ValuationLiesOverPoint C s z ∧ below s ∉ S) ∧ ∀ i, Fx C n (z i)}
def th (b : ℕ) (z : ClosureCoordinateTuple C) : ClosureCoordinateTuple C := fun i => z i ^ (C.p ^ (C.f * b))
def ConstantExtensionFixingSubgroup (c : ℕ) : Subgroup (GK K) := fixingSubgroup (GK K) {x | Fx C c x}
structure Sys (r : ℕ) [Fact r.Prime] (S : ValuationSubringSet K) where
  c : ℕ
  d : ℕ
  hc : 1 ≤ c
  ρ : ConstantExtensionFixingSubgroup C c →* GL (Fin d) (PadicAlgCl r)
  cont : ∀ i j, Continuous fun g => (ρ g : Matrix (Fin d) (Fin d) (PadicAlgCl r)) i j
  fin : ∃ E : IntermediateField ℚ_[r] (PadicAlgCl r), FiniteDimensional ℚ_[r] E ∧ ∀ g i j, (ρ g : Matrix (Fin d) (Fin d) _) i j ∈ E
  unr : ∀ s : ValuationSubring (Cl K), s ≠ ⊤ → below s ∉ S → ∀ g : ConstantExtensionFixingSubgroup C c, InertAt (g : GK K) s → ρ g = 1
variable {C} {r : ℕ} [Fact r.Prime] {S : ValuationSubringSet K}
def Sys.ev (R : Sys C r S) (n : ℕ) (z : ClosureCoordinateTuple C) : Multiset (PadicAlgCl r) :=
  if h : ∃ g : ConstantExtensionFixingSubgroup C R.c, ∃ s, ValuationLiesOverPoint C s z ∧ Fr C.p (g : GK K) s (C.f * n) then
    (R.ρ h.choose⁻¹).val.charpoly.roots else 0
def Sys.tr (R : Sys C r S) (n : ℕ) (z : ClosureCoordinateTuple C) : PadicAlgCl r := (R.ev n z).sum
def Sys.geo (R : Sys C r S) : Set (ConstantExtensionFixingSubgroup C R.c) := {g | (g : GK K) ∈ barPart C.p (⊤ : Subgroup (GK K))}
def Sys.Simple (R : Sys C r S) : Prop := 1 ≤ R.d ∧
  Submodule.span (PadicAlgCl r) ((fun g => (R.ρ g).val) '' R.geo) = ⊤
def Sys.GeoEq (R R' : Sys C r S) : Prop := ∀ g ∈ R.geo, ∀ g' : ConstantExtensionFixingSubgroup C R'.c, (g : GK K) = g' →
  (R.ρ g).val.trace = (R'.ρ g').val.trace
def Sys.Pure (R : Sys C r S) : Prop := ∀ (io : PadicAlgCl r →+* ℂ) n, ∀ z ∈ RationalChartPoints C S n, ∀ a ∈ R.ev n z, ‖io a‖ = 1
def IsSimplePureDistinctList {ι : Type} (R : ι → Sys C r S) : Prop := (∀ i, (R i).Simple ∧ (R i).Pure) ∧ ∀ i j, (R i).GeoEq (R j) → i = j
variable (C)
def Cyc (a : HR.Qb) : Prop := a ∈ Subring.closure {x : HR.Qb | ∃ n, 1 ≤ n ∧ x ^ n = 1}
structure Term [Fact C.p.Prime] (e : ℕ) (σ : Type) where
  a : HR.Qb
  ga : HR.Qbˣ
  M : ℕ
  L : List (AddChar (WittVector C.p (Cl K)) HR.Qb × MvPolynomial (σ ⊕ Fin M) (Cl K))
  ha : Cyc a
  hL : ∀ x ∈ L, (∃ j, ∀ w, x.1 ((C.p ^ j) • w) = 1) ∧ ∀ u, Fx C e (x.2.coeff u)
variable {C}
def Term.val [Fact C.p.Prime] {e : ℕ} {σ : Type} (T : Term C e σ) (n : ℕ) (x : σ → Cl K) : HR.Qb :=
  T.a * (T.ga : HR.Qb) ^ (n / e) * ∑ᶠ (z : Fin T.M → Cl K) (_ : ∀ i, Fx C n (z i)),
    (T.L.map fun y => y.1 (∑ i ∈ Finset.range (C.f * n),
      WittVector.teichmuller C.p ((MvPolynomial.eval (Sum.elim x z) y.2) ^ (C.p ^ i)))).prod
variable (C)
def IsFiniteSumOfTermsOnPoints [Fact C.p.Prime] (S : ValuationSubringSet K) (e s : ℕ) (h : ℕ → (Fin s → ClosureCoordinateTuple C) → HR.Qb) : Prop :=
  ∃ L : List (Term C e (Fin s × Fin C.m)), ∀ n, 1 ≤ n → e ∣ n → ∀ x : Fin s → ClosureCoordinateTuple C, (∀ i, x i ∈ RationalChartPoints C S n) →
    h n x = (L.map fun T => T.val n fun u => x u.1 u.2).sum
def exponentialPolynomialValue (P : List (HR.Qb × HR.Qbˣ)) (n : ℕ) : HR.Qb := (P.map fun x => x.1 * (x.2 : HR.Qb) ^ n).sum
def VirtualProductForAll : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) [Fact C.p.Prime]
  (S : ValuationSubringSet K) (j : HR.Qb →+* PadicAlgCl l) (s b : ℕ) (h : ℕ → (Fin s → ClosureCoordinateTuple C) → HR.Qb), IsAdmissibleCurveCoordinates C ka S → l ≠ C.p → 1 ≤ b → IsFiniteSumOfTermsOnPoints C S 1 s h →
  (∀ n, 1 ≤ n → ∀ x : Fin s → ClosureCoordinateTuple C, (∀ i, x i ∈ RationalChartPoints C S n) → ∀ i, h n (Function.update x i (th C b (x i))) = h n x) →
  ∃ (S' : ValuationSubringSet K) (N : ℕ) (R : Fin N → Sys C l S') (P : (Fin s → Fin N) → List (HR.Qb × HR.Qbˣ)) (F : MvPolynomial (Fin s × Fin C.m) (Cl K)),
    S ⊆ S' ∧ S'.Finite ∧ IsSimplePureDistinctList R ∧ (∀ I, ∀ x ∈ P I, Cyc x.1) ∧ (s ≤ 2 → F = 1) ∧
    (∃ (n : ℕ) (x : Fin s → ClosureCoordinateTuple C), 1 ≤ n ∧ (∀ i, x i ∈ RationalChartPoints C S' n) ∧ MvPolynomial.eval (fun u => x u.1 u.2) F ≠ 0) ∧
    ∀ n, 1 ≤ n → ∀ x : Fin s → ClosureCoordinateTuple C, (∀ i, x i ∈ RationalChartPoints C S' n) → MvPolynomial.eval (fun u => x u.1 u.2) F ≠ 0 →
      j (h n x) = ∑ I : Fin s → Fin N, j (exponentialPolynomialValue (P I) (n / Finset.univ.lcm fun i => (R (I i)).c)) * ∏ i, (R (I i)).tr n (x i)
def OrthogonalityOnCurve : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) (S : ValuationSubringSet K)
  (N : ℕ) (R : Fin N → Sys C l S) (io : PadicAlgCl l →+* ℂ), IsAdmissibleCurveCoordinates C ka S → l ≠ C.p → IsSimplePureDistinctList R → ∃ c de : ℝ, 0 < de ∧ ∀ n, 1 ≤ n → ∀ i i',
    (R i).c ∣ n → (R i').c ∣ n → ‖(∑ᶠ z ∈ RationalChartPoints C S n, io ((R i).tr n z) * (starRingEnd ℂ) (io ((R i').tr n z))) -
      (if i = i' then ((C.p ^ (C.f * n) : ℕ) : ℂ) else 0)‖ ≤ c * ((C.p ^ (C.f * n) : ℕ) : ℝ) ^ (1 - de)
def TestCharactersExist : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) [Fact C.p.Prime]
  (S : ValuationSubringSet K) (j : HR.Qb →+* PadicAlgCl l) (N M b : ℕ) (R : Fin N → Sys C l S), IsAdmissibleCurveCoordinates C ka S → l ≠ C.p → IsSimplePureDistinctList R →
  ∃ (S' : ValuationSubringSet K) (e₀ : ℕ), S ⊆ S' ∧ S'.Finite ∧ ∀ e, e.Prime → e₀ ≤ e →
    ∃ (ta : Fin M → Sys C l S') (tv : Fin M → ℕ → (Fin 1 → ClosureCoordinateTuple C) → HR.Qb) (N' : ℕ) (o : Fin N → Fin N') (ka' : Fin N → HR.Qbˣ) (D : Fin N' → ℕ)
      (be : (i : Fin N') → Fin M → Fin (D i) → HR.Qbˣ), Function.Surjective o ∧ (∀ i i', (R i).c = 1 → o i = o i' → i = i') ∧
      (∀ k, (ta k).c = e ∧ (ta k).d = 1 ∧ (Set.range (ta k).ρ).Finite ∧ IsFiniteSumOfTermsOnPoints C S' e 1 (tv k) ∧
        ∀ n, 1 ≤ n → e ∣ n → ∀ z ∈ RationalChartPoints C S' n, (ta k).tr n z = j (tv k n fun _ => z)) ∧ (∀ i, b < D i) ∧
      (∀ i k n, 1 ≤ n → e ∣ n → (R i).c ∣ n → ∑ᶠ z ∈ RationalChartPoints C S' n, (R i).tr n z * (ta k).tr n z =
        -∑ a, j (((ka' i : HR.Qb) * (be (o i) k a : HR.Qb)) ^ (n / e))) ∧
      ∀ u : (i : Fin N') → Fin M → Fin (D i) → ℤ, (∑ i, ∑ k, ∑ a, |u i k a|) ≤ b → u ≠ 0 →
        ¬ IsOfFinOrder (∏ i, ∏ k, ∏ a, be i k a ^ u i k a)
def HDw : Prop := ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) [Fact C.p.Prime] (S : ValuationSubringSet K)
  (j : HR.Qb →+* PadicAlgCl C.p) (e b : ℕ) (h : ℕ → (Fin 1 → ClosureCoordinateTuple C) → HR.Qb), IsAdmissibleCurveCoordinates C ka S → 1 ≤ e → IsFiniteSumOfTermsOnPoints C S e 1 h →
  ∃ (S' : ValuationSubringSet K) (N : ℕ) (U : Fin N → Sys C C.p S') (a : Fin N → HR.Qb) (ga : Fin N → HR.Qbˣ), S ⊆ S' ∧ S'.Finite ∧
    (∀ i, (U i).c = e ∧ Cyc (a i)) ∧ ∀ n, 1 ≤ n → e ∣ n → ∀ z ∈ RationalChartPoints C S' n,
      ‖j (h n fun _ => z) - ∑ i, j (a i * (ga i : HR.Qb) ^ (n / e)) * (U i).tr n z‖ ≤ ‖(C.p : PadicAlgCl C.p)‖ ^ (b * n)
def IsotypicSumOnSquare : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) [Fact C.p.Prime]
  (S : ValuationSubringSet K) (j : HR.Qb →+* PadicAlgCl l) (W : Sys C l S), IsAdmissibleCurveCoordinates C ka S → l ≠ C.p → W.c = 1 → W.Simple →
  (Set.range fun g => Matrix.GeneralLinearGroup.det (W.ρ g)).Finite →
  (∃ (E : IntermediateField ℚ HR.Qb) (b : ℕ), FiniteDimensional ℚ E ∧ ∀ n, ∀ z ∈ RationalChartPoints C S n, ∃ A : Multiset HR.Qb, W.ev n z = A.map j ∧ (∀ i, A.esymm i ∈ E) ∧
    ∀ a ∈ A, IsIntegral ℤ ((C.p : HR.Qb) ^ (b * n) * a) ∧ IsIntegral ℤ ((C.p : HR.Qb) ^ (b * n) * a⁻¹)) ∧
  ∃ (S' : ValuationSubringSet K) (N n₀ : ℕ) (R : Fin (N + 1) → Sys C l S') (h : ℕ → (Fin 2 → ClosureCoordinateTuple C) → HR.Qb) (u : Fin N → ℕ → ClosureCoordinateTuple C → PadicAlgCl l),
    S ⊆ S' ∧ S'.Finite ∧ IsSimplePureDistinctList R ∧ (R 0).c = 1 ∧ IsFiniteSumOfTermsOnPoints C S' 1 2 h ∧ ∀ n, n₀ ≤ n → ∀ x ∈ RationalChartPoints C S' n, ∀ y ∈ RationalChartPoints C S' n,
      j (h n ![x, y]) = W.tr n x * (R 0).tr n y + ∑ i : Fin N, u i n x * (R i.succ).tr n y
def HCh : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (S : ValuationSubringSet K), B.IsFunField ka K → S.Finite → (∃ V ∈ S, V ≠ ⊤) → ∃ C : CoordinateChart K, IsAdmissibleCurveCoordinates C ka S
def IsotypicSumImplication : Prop := IsotypicSumOnSquare → TestCharactersExist → HDw → URv
end PadicSections.G.FunctionFieldLanglands
