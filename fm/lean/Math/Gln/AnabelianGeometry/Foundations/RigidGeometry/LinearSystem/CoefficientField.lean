import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.KernelProjection
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientSubring
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
section Defs
variable {l : ℕ} [Fact l.Prime]
def CoeffFieldSubring (k : FinitePadicSubfield l) : Subring ℂ_[l] := k.1.toSubalgebra.toSubring
theorem isClosed_coeffFieldSubring (k : FinitePadicSubfield l) : IsClosed (CoeffFieldSubring k : Set ℂ_[l]) := by
  haveI := k.2
  exact Submodule.closed_of_finiteDimensional (k.1.toSubalgebra.toSubmodule)
variable {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
def RationalSeriesSubring₂ (S : Sv P r) : Subring S.K := CoeffSubringSeries S.C (CoeffFieldSubring k) (isClosed_coeffFieldSubring k)
def RationalOffDiscSubring (S : Sv P r) : Subring S.K := S.C.A ⊓ RationalSeriesSubring₂ S
def RationalOnDiscSubring (S : Sv P r) : Subring S.K := S.C.B ⊓ RationalSeriesSubring₂ S
abbrev PoleGeneratorIndex {O : Type} [NormedCommRing O] (D : PolarGapData r' O) (q : ℕ) : Type := Option {e : Fin (r' + 1) × Fin q // ((e.1, (e.2 : ℕ)) : PolarIndex r') ∉ D.Γ}
variable {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'}
  {S : Sv P r} {S' : Sv P r'} (X' : ModelInDiscsAtInfinity M' τ' S'.C)
def PoleGenerator (q : ℕ) : PoleGeneratorIndex S'.D q → F' := fun o => o.elim 1 (fun e => X'.fn (e.1.1, e.1.2))
def GeneratorCombination (q : ℕ) (v : PoleGeneratorIndex S'.D q → Ω) : F' := ∑ p, v p • PoleGenerator X' q p
def SeriesGeneratorCombination (W : DoubleSeries S S') (q : ℕ) (v : PoleGeneratorIndex S'.D q → S.K) : W.K := ∑ p, W.C.c (v p) * W.ψ (X'.ex (PoleGenerator X' q p))
end Defs
def SystemKernel₂ {Rg L : Type} [CommRing Rg] [Field L] (φ : Rg →+* L) {I : Type} [Fintype I] (E : Set (I → Rg)) : Set (I → L) :=
  {y | ∀ e ∈ E, ∑ i, φ (e i) * y i = 0}
def KernelTransporter {Rg L : Type} [CommRing Rg] [Field L] (φ : Rg →+* L) {IA IN IN' IA' IC : Type} [Fintype IA] [Fintype IN] [Fintype IN'] [Fintype IA']
    (Em : Set (IA → Rg)) (E' : Set (IN' → Rg)) (μ : IA → IN' → IC → Rg) (μ' : IN → IA' → IC → Rg) (s : IN → L) : Set (IA → L) :=
  {x | x ∈ SystemKernel₂ φ Em ∧ ∀ s' ∈ SystemKernel₂ φ E', ∃ x' : IA' → L, ∀ c, ∑ a, ∑ b, φ (μ a b c) * x a * s' b = ∑ a, ∑ b, φ (μ' a b c) * s a * x' b}
def FirstSubringComap {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} (S : Sv P r) : Subring (RationalSeriesSubring₂ S) :=
  S.C.A.comap (RationalSeriesSubring₂ S).subtype
def SecondSubringComap {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} (S : Sv P r) : Subring (RationalSeriesSubring₂ S) :=
  S.C.B.comap (RationalSeriesSubring₂ S).subtype

def SyP_1 : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (j : Fin (r + 1)),
  ∃ (Ph : Type) (_ : Field Ph) (π : RationalSeriesSubring₂ S →+* Ph), (∀ x, π x = 0 ↔ ∀ n, S.C.co x.1 j n = 0) ∧ (∀ x : RationalSeriesSubring₂ S, x.1 ∈ S.C.A → π x = 0 → x = 0) ∧
    (∀ x : RationalSeriesSubring₂ S, ∃ x' : RationalSeriesSubring₂ S, π x' = π x ∧ (x.1 ∈ S.C.B → x'.1 ∈ S.C.B) ∧ ∀ j' ≠ j, ∀ n, S.C.co x'.1 j' n = 0) ∧ Function.Surjective π ∧
    ∃ ev : {z : Ω // ‖b.j z‖ < 1} → RationalOnDiscSubring S →+* Ω, (∀ z x, b.j (ev z x) = S.C.ev x.1 j (b.j z.1)) ∧
      (∀ z (x x' : RationalOnDiscSubring S), π ⟨x.1, x.2.2⟩ = π ⟨x'.1, x'.2.2⟩ → ev z x = ev z x') ∧
      ∀ x : RationalOnDiscSubring S, (∃ n, S.C.co x.1 j n ≠ 0) → {z | ev z x = 0}.Finite
def GeneratorsFreeConstantSystem : Prop := ∀ (l f r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (q G0 : ℕ), (∀ p ∈ S'.D.Γ, p.2 < G0) →
  LinearIndependent Ω (PoleGenerator X' q) ∧ (∀ m ≤ q, ∃ Em : Set (PoleGeneratorIndex S'.D q → Ω), (∀ e ∈ Em, ∀ p, b.j (e p) ∈ k.1) ∧
      ∀ x, ExpansionIsSectionAtLevel X' m x ↔ ∃ v, x = GeneratorCombination X' q v ∧ ∀ e ∈ Em, ∑ p, e p * v p = 0) ∧
    ∀ (q₁ q₂ : ℕ), q₁ + q₂ + 2 * G0 ≤ q → ∀ p₁ p₂, ∃ w : PoleGeneratorIndex S'.D q → Ω, (∀ p, b.j (w p) ∈ k.1) ∧ PoleGenerator X' q₁ p₁ * PoleGenerator X' q₂ p₂ = GeneratorCombination X' q w
def SectionModuleEquations : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (r' : ℕ) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (U : Subring S.K) (T : Set S.K), (U = RationalOffDiscSubring S ∨ U = RationalOnDiscSubring S) → T ⊆ U →
    ∀ (d : ℕ) (t : Fin (d + 1) → W.K) (u : W.K) (ν : Fin (r' + 1) → ℤ), IsLineDatum W.C T ρ t u ν → ∀ (n q G0 : ℕ), (∀ p ∈ S'.D.Γ, p.2 < G0) →
    (∀ j', (n : ℤ) + ν j' + G0 ≤ q) →
  ∃ E : Set (PoleGeneratorIndex S'.D q → S.K), (∀ e ∈ E, ∀ p, e p ∈ U) ∧
    (∀ v : PoleGeneratorIndex S'.D q → S.K, (∀ p, v p ∈ RationalSeriesSubring₂ S) → SeriesGeneratorCombination X' W q v = 0 → v = 0) ∧
    (∀ v : PoleGeneratorIndex S'.D q → S.K, (∀ p, v p ∈ RationalSeriesSubring₂ S) → (IsTwistedSectionAtLevel W.C t u n (SeriesGeneratorCombination X' W q v) ↔ ∀ e ∈ E, ∑ p, e p * v p = 0)) ∧
    (∀ s : W.K, (∀ j n' j' n'', S.C.co (W.C.co s j n') j' n'' ∈ k.1) → IsTwistedSectionAtLevel W.C t u n s → ∃ v, (∀ p, v p ∈ RationalSeriesSubring₂ S) ∧ s = SeriesGeneratorCombination X' W q v) ∧
    (∀ j' (i : ℤ), ∃ lf : PoleGeneratorIndex S'.D q → S.K, (∀ p, lf p ∈ U) ∧
      (∀ v, (∀ p, v p ∈ RationalSeriesSubring₂ S) → W.C.co (SeriesGeneratorCombination X' W q v * u) j' i = ∑ p, lf p * v p) ∧
      (U = RationalOnDiscSubring S → ∀ j (z : Ω), ‖b.j z‖ < 1 → ∀ v : PoleGeneratorIndex S'.D q → Ω,
        S'.C.co (X'.ex (GeneratorCombination X' q v) * PT_ev W u j (b.j z)) j' i = ∑ p, S.C.ev (lf p) j (b.j z) * b.j (v p))) ∧
    (U = RationalOnDiscSubring S → ∀ j (z : Ω), ‖b.j z‖ < 1 → ∀ s : F', (IsTwistedSectionAtLevel S'.C (fun i => PT_ev W (t i) j (b.j z)) (PT_ev W u j (b.j z)) n (X'.ex s) ↔
      ∃ v : PoleGeneratorIndex S'.D q → Ω, s = GeneratorCombination X' q v ∧ ∀ e ∈ E, ∑ p, S.C.ev (e p) j (b.j z) * b.j (v p) = 0))
def SectionSystemTransport : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (r' : ℕ) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (d d' : ℕ) (t₁ : Fin (d + 1) → W.K) (t₂ : Fin (d' + 1) → W.K) u₁ u₂ ν, IsJoinedLineData W t₁ t₂ u₁ u₂ ν →
  ∃ γ : W.K, IsUnit γ ∧ (∀ j n j' n', S.C.co (W.C.co γ j n) j' n' ∈ k.1 ∧ S.C.co (W.C.co (Ring.inverse γ) j n) j' n' ∈ k.1) ∧
    ∀ (q : ℕ) (s : W.K), (IsTwistedSectionAtLevel W.C t₂ u₂ q s ↔ IsTwistedSectionAtLevel W.C t₁ u₁ q (γ * s)) ∧
      ∀ j (o : ℤ), ((∀ i < o, W.C.co (s * u₂) j i = 0) ↔ ∀ i < o, W.C.co (γ * s * u₁) j i = 0)

def MaximalOrderKernelLine : Prop := ∀ (R1 : Type) [CommRing R1] [IsDomain R1] (IN : Type) [Fintype IN] (E1 : ℕ → Set (IN → R1)),
  (∀ o, ∃ lf : IN → R1, E1 (o + 1) = insert lf (E1 o)) → (∃ y ∈ SystemKernel₂ (algebraMap R1 (FractionRing R1)) (E1 0), y ≠ 0) →
  (∃ o, SystemKernel₂ (algebraMap R1 (FractionRing R1)) (E1 o) = {0}) →
  ∃ (o : ℕ) (s₁ : IN → R1), s₁ ≠ 0 ∧
    SystemKernel₂ (algebraMap R1 (FractionRing R1)) (E1 o) = {y | ∃ a : FractionRing R1, y = a • fun i => algebraMap R1 _ (s₁ i)} ∧
    SystemKernel₂ (algebraMap R1 (FractionRing R1)) (E1 (o + 1)) = {0}
def PivotRowsSpanTransporter : Prop := ∀ (R1 : Type) [CommRing R1] [IsDomain R1] (IN IN' IA IA' IC : Type) [Fintype IN] [Fintype IN'] [Fintype IA] [Fintype IA'] (E1' : Set (IN' → R1)) (Em : Set (IA → R1))
    (μ : IA → IN' → IC → R1) (μ' : IN → IA' → IC → R1) (s₁ : IN → R1),
  ∃ (p : ℕ) (cn cd : Fin p → IA → R1) (piv : Fin p → IA), (∀ i q, cd i q ≠ 0) ∧
    (∀ i i', algebraMap R1 (FractionRing R1) (cn i (piv i')) / algebraMap R1 _ (cd i (piv i')) = if i = i' then 1 else 0) ∧
    (Submodule.span (FractionRing R1) (Set.range fun i q => algebraMap R1 (FractionRing R1) (cn i q) / algebraMap R1 _ (cd i q)) : Set (IA → FractionRing R1)) =
      KernelTransporter (algebraMap R1 (FractionRing R1)) Em E1' μ μ' (fun i => algebraMap R1 _ (s₁ i))
def NonzeroKernelOfInfinitePoints : Prop := ∀ (Ph L T : Type) [Field Ph] [Field L] [Infinite T] (R2 : Subring Ph) (ev : T → R2 →+* L), (∀ x ≠ 0, {t | ev t x = 0}.Finite) →
  ∀ (IN : Type) [Fintype IN] (E : Set (IN → R2)), (∀ t, ∃ y ∈ SystemKernel₂ (ev t) E, y ≠ 0) → ∃ y ∈ SystemKernel₂ R2.subtype E, y ≠ 0
def PivotRowsOnDisc : Prop := ∀ (Ph L T : Type) [Field Ph] [Field L] (R1 : Type) [CommRing R1] [IsDomain R1] (ι1 : R1 →+* Ph), Function.Injective ι1 →
  ∀ (R2 : Subring Ph) (ev : T → R2 →+* L), (∀ x ≠ 0, {t | ev t x = 0}.Finite) →
  ∀ (IN IN' IA IA' IC : Type) [Fintype IN] [Fintype IN'] [Fintype IA] [Fintype IA'] (E2 : Set (IN → R2)) (E1' : Set (IN' → R1)) (E2' : Set (IN' → R2)) (Em : Set (IA → R1)) (Em2 : Set (IA → R2))
    (μ : IA → IN' → IC → R1) (μ2 : IA → IN' → IC → R2) (μ' : IN → IA' → IC → R1) (μ2' : IN → IA' → IC → R2),
  (fun e => ι1 ∘ e) '' Em = (fun e => Subtype.val ∘ e) '' Em2 → (∀ a b c, ι1 (μ a b c) = μ2 a b c) → (∀ a b c, ι1 (μ' a b c) = μ2' a b c) →
  ∀ (s₁ : IN → R1) (y : IN → Ph), y ≠ 0 → SystemKernel₂ R2.subtype E2 = {w | ∃ a : Ph, w = a • y} →
    KernelTransporter ι1 Em E1' μ μ' (fun i => ι1 (s₁ i)) = KernelTransporter R2.subtype Em2 E2' μ2 μ2' y →
  ∀ (p : ℕ) (cn cd : Fin p → IA → R1) (piv : Fin p → IA), (∀ i q, cd i q ≠ 0) →
    (∀ i i', algebraMap R1 (FractionRing R1) (cn i (piv i')) / algebraMap R1 _ (cd i (piv i')) = if i = i' then 1 else 0) →
    (Submodule.span (FractionRing R1) (Set.range fun i q => algebraMap R1 (FractionRing R1) (cn i q) / algebraMap R1 _ (cd i q)) : Set (IA → FractionRing R1)) =
      KernelTransporter (algebraMap R1 (FractionRing R1)) Em E1' μ μ' (fun i => algebraMap R1 _ (s₁ i)) →
  ∃ (s₂ : IN → R2) (a : Ph) (cn2 cd2 : Fin p → IA → R2) (Z : Set T), a ≠ 0 ∧ (∀ i, (s₂ i : Ph) = a * y i) ∧ Z.Finite ∧
    (∀ i q, cd2 i q ≠ 0 ∧ ι1 (cn i q) * cd2 i q = ι1 (cd i q) * cn2 i q) ∧
    ∀ t ∉ Z, (fun i => ev t (s₂ i)) ≠ 0 ∧ (fun i => ev t (s₂ i)) ∈ SystemKernel₂ (ev t) E2 ∧ (∀ i q, ev t (cd2 i q) ≠ 0) ∧
      (Submodule.span L (Set.range fun i q => ev t (cn2 i q) / ev t (cd2 i q)) : Set (IA → L)) = KernelTransporter (ev t) Em2 E2' μ2 μ2' (fun i => ev t (s₂ i))

def KernelLineCoordinates : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (r' : ℕ) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (d d' : ℕ) (t₁ : Fin (d + 1) → W.K) (t₂ : Fin (d' + 1) → W.K) u₁ u₂ ν, IsJoinedLineData W t₁ t₂ u₁ u₂ ν →
  ∀ (j : Fin (r + 1)) (Ph : Type) [Field Ph] (π : RationalSeriesSubring₂ S →+* Ph), (∀ x, π x = 0 ↔ ∀ n, S.C.co x.1 j n = 0) →
  ∀ (n n' m q q' : ℕ) (o : ℤ) (E1 E2 E1' E2' : Set (PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S)) (Em : Set (PoleGeneratorIndex S'.D m → RationalSeriesSubring₂ S))
    (μ : PoleGeneratorIndex S'.D m → PoleGeneratorIndex S'.D q → PoleGeneratorIndex S'.D q' → RationalSeriesSubring₂ S) (μ' : PoleGeneratorIndex S'.D q → PoleGeneratorIndex S'.D q' → PoleGeneratorIndex S'.D q' → RationalSeriesSubring₂ S),
  (∀ v : PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S, (∀ e ∈ E1, ∑ p, e p * v p = 0) ↔
    IsTwistedSectionAtLevel W.C t₁ u₁ n (SeriesGeneratorCombination X' W q fun p => (v p).1) ∧ ∀ i < o, W.C.co (SeriesGeneratorCombination X' W q (fun p => (v p).1) * u₁) 0 i = 0) →
  (∀ v : PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S, (∀ e ∈ E2, ∑ p, e p * v p = 0) ↔
    IsTwistedSectionAtLevel W.C t₂ u₂ n (SeriesGeneratorCombination X' W q fun p => (v p).1) ∧ ∀ i < o, W.C.co (SeriesGeneratorCombination X' W q (fun p => (v p).1) * u₂) 0 i = 0) →
  (∀ v : PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S, (∀ e ∈ E1', ∑ p, e p * v p = 0) ↔ IsTwistedSectionAtLevel W.C t₁ u₁ n' (SeriesGeneratorCombination X' W q fun p => (v p).1)) →
  (∀ v : PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S, (∀ e ∈ E2', ∑ p, e p * v p = 0) ↔ IsTwistedSectionAtLevel W.C t₂ u₂ n' (SeriesGeneratorCombination X' W q fun p => (v p).1)) →
  (∀ e ∈ E1 ∪ E1', ∀ p, (e p).1 ∈ S.C.A) → (∀ e ∈ E2 ∪ E2', ∀ p, (e p).1 ∈ S.C.B) →
  (∀ v : PoleGeneratorIndex S'.D m → RationalSeriesSubring₂ S, (∀ e ∈ Em, ∑ p, e p * v p = 0) ↔ IsTwistedSectionAtLevel (d := 0) W.C 1 1 m (SeriesGeneratorCombination X' W m fun p => (v p).1)) →
  (∀ a b, W.ψ (X'.ex (PoleGenerator X' m a)) * W.ψ (X'.ex (PoleGenerator X' q b)) = SeriesGeneratorCombination X' W q' fun c => (μ a b c).1) →
  (∀ a b, W.ψ (X'.ex (PoleGenerator X' q a)) * W.ψ (X'.ex (PoleGenerator X' q' b)) = SeriesGeneratorCombination X' W q' fun c => (μ' a b c).1) →
  ∀ s₁ : PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S, (fun p => π (s₁ p)) ≠ 0 → SystemKernel₂ π E1 = {w | ∃ a : Ph, w = a • fun p => π (s₁ p)} →
  ∃ y : PoleGeneratorIndex S'.D q → Ph, y ≠ 0 ∧ SystemKernel₂ π E2 = {w | ∃ a : Ph, w = a • y} ∧
    KernelTransporter π Em E1' μ μ' (fun p => π (s₁ p)) = KernelTransporter π Em E2' μ μ' y
def GluedEntriesValues : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (x0 x1 x2 x3 : S.K), x0 ∈ RationalOffDiscSubring S → x0 ≠ 0 → x1 ∈ RationalOffDiscSubring S → x2 ∈ RationalOnDiscSubring S → x3 ∈ RationalOnDiscSubring S → IsUnit x2 →
  x1 * x2 = x0 * x3 → ∃ (c : F) (Z : Set Ω), X.ex c * x2 = x3 ∧ Z.Finite ∧ ∀ j z, z ∉ Z → ‖b.j z‖ < 1 →
    ∃ v, Val (X.Q j z) c v ∧ b.j v * S.C.ev x2 j (b.j z) = S.C.ev x3 j (b.j z)
end PadicSections.G.LocalCurveModels.Q
