import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Defs

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
section
variable (p : ℕ) [Fact p.Prime] {K L Ω Ω' E : Type} [Field K] [Field L] [Field Ω] [Field Ω'] [Algebra K L] [Algebra K Ω] [Algebra L Ω]
  [Algebra K Ω'] [Group E] [TopologicalSpace E] {L' : IntermediateField K Ω'} (C' : Set (ValuationSubring L')) (A : Finset Ω)
  (e : algebraicClosure K Ω' →ₐ[K] Ω) (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω' ≃ₐ[L'] Ω') →* E)
structure HomConjectureTarget : Prop where
  odd : p ≠ 2
  sp : IsSubPadic p K
  cv : Cv L' C'
  jc : Continuous j
  js : Function.Surjective j
  jk : j.ker = (MaxProPUnramifiedKernel L' C' p).map (Ge L').subtype
  nab : ∃ x ∈ Ge L', ∃ y ∈ Ge L', j (x * y) ≠ j (y * x)
  inf : Infinite ((Ge L').map j)
structure VH : Prop where
  gen : Set.range (algebraMap L Ω) = adjoin K (A : Set Ω)
  pc : Continuous φ
  po : IsOpen (φ.range : Set E)
  unr : ∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω,
    (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1
  cmp : ∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → e y = s (e x)
def FieldHomInducesGroupHom (f : L' →ₐ[K] L) : Prop := ∃ θ : Ω' →ₐ[K] Ω, (∀ x : algebraicClosure K Ω', θ x = e x) ∧ (∀ z : L', θ z = algebraMap L Ω (f z)) ∧
  ∀ (s : Ω ≃ₐ[L] Ω) (t : Ω' ≃ₐ[L'] Ω'), (∀ x, θ (t x) = s (θ x)) → j t = φ s
end
def AV (P : ∀ (p : ℕ) [Fact p.Prime] (K K1 Ω Ω' E : Type) [Field K] [Field K1] [Field Ω] [Field Ω'] [Algebra K K1] [Algebra K1 Ω] [Algebra K Ω]
    [IsScalarTower K K1 Ω] [Algebra K Ω'] [Group E] [TopologicalSpace E] (L : IntermediateField K1 Ω) (L' : IntermediateField K Ω'),
    (algebraicClosure K Ω' →ₐ[K] Ω) → ((Ω ≃ₐ[L] Ω) →* E) → ((Ω' ≃ₐ[L'] Ω') →* E) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K K1 Ω Ω' E : Type) [Field K] [CharZero K] [Field K1] [Field Ω] [IsAlgClosed Ω] [Field Ω'] [IsAlgClosed Ω']
    [Algebra K K1] [Algebra K1 Ω] [Algebra K Ω] [IsScalarTower K K1 Ω] [Algebra K Ω'] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] (L : IntermediateField K1 Ω) (L' : IntermediateField K Ω') (C' : Set (ValuationSubring L')) (A : Finset Ω)
    (e : algebraicClosure K Ω' →ₐ[K] Ω) (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω' ≃ₐ[L'] Ω') →* E),
    HomConjectureTarget p C' j → VH A e φ j → Cv L ∅ → P p K K1 Ω Ω' E L L' e φ j
def GeometricImageTrivialOrOpen : Prop := AV fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L L' _ φ j => (∃ C, Cv L C ∧ ∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1) ∧
  ((∀ s ∈ Ge L, φ s = 1) ∨ IsOpen (((Ge L).map φ).subgroupOf ((Ge L').map j) : Set ((Ge L').map j)))
def HomConjectureOpenCase : Prop := AV fun p _ _ K1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ L L' e φ j => IsSubPadic p K1 → (∃ C, Cv L C ∧ ∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1) →
  IsOpen (((Ge L).map φ).subgroupOf ((Ge L').map j) : Set ((Ge L').map j)) → ∃! f, FieldHomInducesGroupHom e φ j f
def TrivialCaseSourceDescends : Prop := AV fun _ _ K K1 Ω Ω' E _ _ _ _ _ _ _ _ _ _ _ L _ e φ j => (⊤ : IntermediateField K K1).FG → (∀ s ∈ Ge L, φ s = 1) →
  ∃ (A1 : Finset (algebraicClosure K1 Ω)) (e1 : algebraicClosure K Ω' →ₐ[K] algebraicClosure K1 Ω)
    (φ1 : (algebraicClosure K1 Ω ≃ₐ[K1] algebraicClosure K1 Ω) →* E), VH A1 e1 φ1 j ∧ (∀ x, (e1 x : Ω) = e x) ∧
    ∀ s σ, (∀ c : algebraicClosure K1 Ω, s (c : Ω) = (σ c : Ω)) → φ1 σ = φ s
def TrivialCaseMapsIntoConstants : Prop := AV fun _ _ _ K1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ L _ e φ j => (∀ s ∈ Ge L, φ s = 1) →
  ∀ f, FieldHomInducesGroupHom e φ j f → ∀ z, IsAlgebraic K1 (f z)
def FinitelyGeneratedFieldIsCurve : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (n : ℕ), (⊤ : IntermediateField K L).FG →
  Algebra.trdeg K L = (n + 1 : ℕ) → ∃ K1 : IntermediateField K L, K1.FG ∧ Algebra.trdeg K K1 = n ∧ Algebra.trdeg K1 L = 1 ∧
    algebraicClosure K1 L = ⊥
def SubPadicOfFinitelyGenerated : Prop := ∀ (p : ℕ) [Fact p.Prime] (K K1 : Type) [Field K] [Field K1] [Algebra K K1], (⊤ : IntermediateField K K1).FG → IsSubPadic p K → IsSubPadic p K1
def allHomConjectureGroupProperty : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], LevelGenusAndFiniteGeneration p G
def allConstantFieldChange : Prop := ∀ (p : ℕ) [Fact p.Prime] (k k' : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], PlaceStabilizersUnchanged p k k' G
end ProPGrothendieck
