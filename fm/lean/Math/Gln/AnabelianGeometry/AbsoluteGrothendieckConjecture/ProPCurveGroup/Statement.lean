import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.InertiaKummerStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure In : Prop where
  lift : PuncturedLineInertia.LiftingStatement p
  free : PuncturedLineInertia.FreenessStatement p
  zp : PuncturedLineInertia.ProPPadicPowers p
  lang : PuncturedLineInertia.LangStatement p

def DivisibilityStatement : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (e : ℕ) (D : Dv k M), (p : ℤ) ^ e ∣ deg D → ∃ f : M, f ≠ 0 ∧ ∀ V : Place k M, (p : ℤ) ^ e ∣ ord V f - D V
def CurveGroupExists : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (S : Finset (Place k M)), (∃ ε : ℕ → k, Eps p ε) ∧
    (∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
      (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (π : (Ω ≃ₐ[M] Ω) →* F), Grp p S π) ∧
    ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (π : (Ω ≃ₐ[M] Ω) →* F), Grp p S π → ProP p F ∧
      ∀ ε : ℕ → k, Eps p ε → ∀ (V : Place k M) (O : ValuationSubring Ω), O.comap (algebraMap M Ω) = V.1 →
        ∃ γ : Ω ≃ₐ[M] Ω, NuO p ε V O γ
def CuspCharacterValues : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (π : (Ω ≃ₐ[M] Ω) →* F) (S : Finset (Place k M)) (ε : ℕ → k) (n : ℕ) (b : Fin n → Place k M) (x : Fin n → F),
    Grp p S π → Eps p ε → IsCuspGeneratorFamily p ε S π b x → Vals p x ∧ CuspValuesSumZeroOnKernel p x
def FreenessStatement : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (π : (Ω ≃ₐ[M] Ω) →* F) (S : Finset (Place k M)),
    Grp p S π → S.Nonempty →
    ∃ (m : ℕ) (e : Fin m → (⊤ : Subgroup F)), FreeSys p ⊤ m e ∧ m + 1 ≤ 2 * gen k M + S.card
def CurveGroupTypeLe : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (π : (Ω ≃ₐ[M] Ω) →* F) (S : Finset (Place k M)) (ε : ℕ → k) (n : ℕ) (b : Fin n → Place k M) (x : Fin n → F),
    Grp p S π → Eps p ε → IsCuspGeneratorFamily p ε S π b x → 1 ≤ n →
    ∃ (g : ℕ) (α β : Fin g → F) (x' : Fin n → F), g ≤ gen k M ∧ (∀ c : Fin n, IsConj (x c) (x' c)) ∧ Pre p α β x'

def CupProductNondegenerate : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (n : ℕ) (x : Fin n → F) (c0 : Fin n), CuspValuesSumZeroOnKernel p x → CupProductNondegenerateAt p x c0
def AlternatingMatrixSymplecticBasis : Prop := ∀ (R : Type) [CommRing R] [IsLocalRing R] (d : ℕ) (W : Matrix (Fin d) (Fin d) R),
    (∀ i : Fin d, W i i = 0) → (∀ i j : Fin d, W j i = - W i j) → IsUnit W.det →
    ∃ (g : ℕ) (a b : Fin g → Fin d → R), d = 2 * g ∧
      (∀ i j : Fin d, W i j = ∑ l : Fin g, (a l i * b l j - a l j * b l i)) ∧
      Submodule.span R (Set.range a ∪ Set.range b) = ⊤
def MarkingTheorem : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (m n : ℕ) (e : Fin m → (⊤ : Subgroup F)) (x : Fin n → F),
    ProP p F → FreeSys p ⊤ m e → 1 ≤ n → Vals p x → (∀ c0 : Fin n, CupProductNondegenerateAt p x c0) →
    ∃ (g : ℕ) (α β : Fin g → F) (x' : Fin n → F), 2 * g + n = m + 1 ∧ (∀ c : Fin n, IsConj (x c) (x' c)) ∧
      Pre p α β x'
def WeightsZeroOrOne : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ)
    (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    (∀ U : Subgroup F, IsOpen (U : Set F) → HasHodgeTateWeightsLeOne p ρ U) → OnlyWeightsZeroOne p ρ

def RankFormula : Prop := p ≠ 2 → ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (π : (Ω ≃ₐ[M] Ω) →* F) (S : Finset (Place (Qb p) M)) (m : ℕ)
    (e : Fin m → (⊤ : Subgroup F)), Grp p S π → S.Nonempty → FreeSys p ⊤ m e →
    m + 1 = 2 * gen (Qb p) M + S.card
def CurveGroupMarkedType : Prop := p ≠ 2 → ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (π : (Ω ≃ₐ[M] Ω) →* F) (S : Finset (Place (Qb p) M)) (ε : ℕ → (Qb p)) (n : ℕ) (b : Fin n → Place (Qb p) M) (x : Fin n → F),
    Grp p S π → Eps p ε → IsCuspGeneratorFamily p ε S π b x → ProP p F ∧
    ∃ (α β : Fin (gen (Qb p) M) → F) (x' : Fin n → F), (∀ c : Fin n, IsConj (x c) (x' c)) ∧ Pre p α β x' ∧
      (1 ≤ n → 3 ≤ 2 * gen (Qb p) M + n → MarkSys p α β x')
def HomologyHodgeTateWeightsLeOne : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g n : ℕ) (x : Fin n → F),
    Act p ρ1 ρ → IsCurve1 p ρ1 x g → ∀ U : Subgroup F, IsOpen (U : Set F) → HasHodgeTateWeightsLeOne p ρ U
def CurveGroupLocalTheoremConverse : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g n : ℕ) (x : Fin n → F)
    (c0 : Fin n), 3 ≤ 2 * g + n → Act p ρ1 ρ → IsCurve1 p ρ1 x g →
    ∃ (α β : Fin g → F) (x' : Fin n → F), (∀ c : Fin n, IsConj (x c) (x' c)) ∧ x' c0 = x c0 ∧
      MarkedGaloisHypotheses p H0 F ρ α β x' ∧ Ext p ρ1 ρ x' ∧ HasHodgeTateHomology ρ1 ∧ OnlyWeightsZeroOne p ρ ∧ IsCurve1 p ρ1 x' g
def LocalTheoremIff : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g n : ℕ)
    (α β : Fin g → F) (x : Fin n → F) (c0 : Fin n), ProP p F → MarkSys p α β x → Ext p ρ1 ρ x →
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (x c0) → 2 ≤ n → NoStableNoncuspidalProcyclic p ρ1 x → ((openSubgroupHomologyHodgeTate p H0 F ρ ∧ OnlyWeightsZeroOne p ρ) ↔ IsCurve1 p ρ1 x g)
def CurveGroupWithCuspSection : Prop := ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (n : ℕ) (b : Fin n → Place (Qb p) M) (c0 : Fin n) (G2 : Subgroup (padicAbsGaloisGroup p)), Function.Injective b →
    IsOpen (G2 : Set (padicAbsGaloisGroup p)) →
    ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
      (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (x : Fin n → F)
      (π : ClassGroupPTorsion.GaM M →* F) (S : Finset (Place (Qb p) M)) (ε : ℕ → Qb p), G1 ≤ G2 ∧ Grp p S π ∧ Eps p ε ∧
      IsCuspGeneratorFamily p ε S π b x ∧ Act p ρ1 ρ ∧ IsCurve1 p ρ1 x (gen (Qb p) M) ∧ AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (x c0)
def ExistsMarkedExtensionInstance : Prop := p ≠ 2 → ∀ (g n : ℕ) (c0 : Fin n), 3 ≤ 2 * g + n →
    ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
      (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F)
      (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x ∧ OnlyWeightsZeroOne p ρ ∧ Ext p ρ1 ρ x ∧ HasHodgeTateHomology ρ1 ∧
      AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (x c0) ∧ IsCurve1 p ρ1 x g

end
end AbsoluteGrothendieck.CurveSurfaceGroup
