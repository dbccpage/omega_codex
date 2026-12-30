import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.VirtualRepresentations
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.MoebiusFunction
import Gln.AnabelianGeometry.Foundations.Statements.UnramifiedCorrespondence.ArtinHasseSeries
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
open HE HR
abbrev RamifiedWittVector₂ (p : ℕ) [Fact p.Prime] (E : ℤ[X]) (R : Type) [CommRing R] := AdjoinRoot (E.map (Int.castRingHom (WittVector p R)))
def Eis (p : ℕ) (E : ℤ[X]) : Prop := E.Monic ∧ 1 ≤ E.natDegree ∧ E.IsEisensteinAt (Ideal.span {(p : ℤ)})
def IsRamifiedWittMapOver {p : ℕ} [Fact p.Prime] {E : ℤ[X]} {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (F : RamifiedWittVector₂ p E R →+* RamifiedWittVector₂ p E R') : Prop :=
  F (AdjoinRoot.root _) = AdjoinRoot.root _ ∧ ∀ w, F (AdjoinRoot.of _ w) = AdjoinRoot.of _ (WittVector.map f w)
def D1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : ℤ[X]), Eis p E → ∀ (R : Type) [CommRing R] [IsDomain R] [CharP R p] [PerfectRing R p],
  (∀ (R' : Type) [CommRing R'] (f : R →+* R'), ∃! F : RamifiedWittVector₂ p E R →+* RamifiedWittVector₂ p E R', IsRamifiedWittMapOver f F) ∧ IsDomain (RamifiedWittVector₂ p E R) ∧ (AdjoinRoot.root _ : RamifiedWittVector₂ p E R) ≠ 0 ∧
  IsAdicComplete (Ideal.span {(AdjoinRoot.root _ : RamifiedWittVector₂ p E R)}) (RamifiedWittVector₂ p E R) ∧ Associated ((AdjoinRoot.root _ : RamifiedWittVector₂ p E R) ^ E.natDegree) p ∧
  ∃ red : RamifiedWittVector₂ p E R →+* R, (∀ x, red (AdjoinRoot.of _ (WittVector.teichmuller p x)) = x) ∧ RingHom.ker red = Ideal.span {AdjoinRoot.root _}
variable {K : Type} [Field K] (C : CoordinateChart K) [Fact C.p.Prime]
def RegularFixedFunctions (S : ValuationSubringSet K) (e : ℕ) : Subring (Cl K) := (⨅ s ∈ {s : ValuationSubring (Cl K) | below s ∉ S}, s.toSubring) ⊓ (FixedPoints.subfield (ConstantExtensionFixingSubgroup C e) (Cl K)).toSubring
def FrobeniusFixedConstants₂ (n : ℕ) : Subring (Cl K) := Subring.closure {x | Fx C n x}
def Val (S : ValuationSubringSet K) (e : ℕ) (z : ClosureCoordinateTuple C) (b : ℕ) (f : RegularFixedFunctions C S e →+* Cl K) : Prop := ∃ s, ValuationLiesOverPoint C s z ∧ ∀ x, f x ∈ kSet (K := K) C.p ∧ s.valuation ((x : Cl K) ^ (C.p ^ (C.f * b)) - f x) < 1
def TrIs (S : ValuationSubringSet K) (e : ℕ) (E : ℤ[X]) {ι : Type} [Fintype ι] (Φ : Matrix ι ι (RamifiedWittVector₂ C.p E (RegularFixedFunctions C S e))) (n : ℕ) (z : ClosureCoordinateTuple C) (c : ℕ) (t : RamifiedWittVector₂ C.p E (FrobeniusFixedConstants₂ C e)) : Prop :=
  ∀ (F : ℕ → RamifiedWittVector₂ C.p E (RegularFixedFunctions C S e) →+* RamifiedWittVector₂ C.p E (Cl K)) (I : RamifiedWittVector₂ C.p E (FrobeniusFixedConstants₂ C e) →+* RamifiedWittVector₂ C.p E (Cl K)), (∀ i, ∃ f, Val C S e z (e * i) f ∧ IsRamifiedWittMapOver f (F i)) → IsRamifiedWittMapOver (FrobeniusFixedConstants₂ C e).subtype I →
    (AdjoinRoot.root _ : RamifiedWittVector₂ C.p E (Cl K)) ^ c ∣ (((List.range (n / e)).map fun i => Φ.map (F i)).prod).trace - I t
def cut {R : Type} (Φ : ℕ → ℕ → R) (h : ℕ) : Matrix (Fin h) (Fin h) R := Matrix.of fun u w => Φ u w
def Dec {R : Type} [CommRing R] (π : R) (Φ : ℕ → ℕ → R) : Prop := ∀ c, ∃ h, ∀ u, h ≤ u → ∀ w, π ^ c ∣ Φ u w ∧ π ^ c ∣ Φ w u
def IsTraceFunctionOf (S : ValuationSubringSet K) (e : ℕ) (E : ℤ[X]) (em : RamifiedWittVector₂ C.p E (FrobeniusFixedConstants₂ C e) →+* PadicAlgCl C.p) (Φ : ℕ → ℕ → RamifiedWittVector₂ C.p E (RegularFixedFunctions C S e)) (g : ℕ → ClosureCoordinateTuple C → PadicAlgCl C.p) : Prop :=
  ∀ n, 1 ≤ n → e ∣ n → ∀ z ∈ RationalChartPoints C S n, ∃ t, em t = g n z ∧ ∀ c, ∃ h₀, ∀ h, h₀ ≤ h → TrIs C S e E (cut Φ h) n z c t
def IsIntegralEisensteinEmbedding (e : ℕ) (E : ℤ[X]) (em : RamifiedWittVector₂ C.p E (FrobeniusFixedConstants₂ C e) →+* PadicAlgCl C.p) : Prop := Eis C.p E ∧ ∀ x, ‖em x‖ ≤ 1
def ForAllCharts (H : (K : Type) → [Field K] → (C : CoordinateChart K) → [Fact C.p.Prime] → ValuationSubringSet K → ℕ → Prop) : Prop :=
  ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) [Fact C.p.Prime] (S : ValuationSubringSet K) e, IsAdmissibleCurveCoordinates C ka S → 1 ≤ e → H K C S e
def D2 := ForAllCharts fun _ _ C _ S e => ∀ (j : HR.Qb →+* PadicAlgCl C.p) h, IsFiniteSumOfTermsOnPoints C S e 1 h → ∃ (N : ℕ) (a : Fin N → HR.Qb) (ga : Fin N → HR.Qbˣ) (g : Fin N → ℕ → ClosureCoordinateTuple C → PadicAlgCl C.p),
  (∀ i, Cyc (a i) ∧ ∃ E em Φ, IsIntegralEisensteinEmbedding C e E em ∧ Dec (AdjoinRoot.root _) Φ ∧ IsTraceFunctionOf C S e E em Φ (g i)) ∧
  ∀ n, 1 ≤ n → e ∣ n → ∀ z ∈ RationalChartPoints C S n, j (h n fun _ => z) = ∑ i, j (a i * (ga i : HR.Qb) ^ (n / e)) * g i n z
def D3 := ForAllCharts fun K _ C _ S e => ∀ E em Φ g (b : ℕ), IsIntegralEisensteinEmbedding C e E em → Dec (AdjoinRoot.root _) Φ → IsTraceFunctionOf C S e E em Φ g → ∃ (S' : ValuationSubringSet K) (E' : ℤ[X]) (em' : RamifiedWittVector₂ C.p E' (FrobeniusFixedConstants₂ C e) →+* PadicAlgCl C.p)
  (N : ℕ) (d s : Fin N → ℕ) (U : (i : Fin N) → GL (Fin (d i)) (RamifiedWittVector₂ C.p E' (RegularFixedFunctions C S' e))), S ⊆ S' ∧ S'.Finite ∧ IsIntegralEisensteinEmbedding C e E' em' ∧ ∀ n, 1 ≤ n → e ∣ n → ∀ z ∈ RationalChartPoints C S' n,
    ∀ t : Fin N → RamifiedWittVector₂ C.p E' (FrobeniusFixedConstants₂ C e), (∀ i c, TrIs C S' e E' (U i).val n z c (t i)) →
      ‖g n z - ∑ i, em' (AdjoinRoot.root _) ^ (s i * (n / e)) * em' (t i)‖ ≤ ‖(C.p : PadicAlgCl C.p)‖ ^ (b * n)
def D4 := ForAllCharts fun _ _ C _ S e => ∀ E em d (U : GL (Fin d) (RamifiedWittVector₂ C.p E (RegularFixedFunctions C S e))), IsIntegralEisensteinEmbedding C e E em → ∃ R : Sys C C.p S, R.c = e ∧
  ∀ n, 1 ≤ n → e ∣ n → ∀ z ∈ RationalChartPoints C S n, ∃ t, (∀ c, TrIs C S e E U.val n z c t) ∧ R.tr n z = em t
end PadicSections.G.FunctionFieldLanglands.DworkTheory
