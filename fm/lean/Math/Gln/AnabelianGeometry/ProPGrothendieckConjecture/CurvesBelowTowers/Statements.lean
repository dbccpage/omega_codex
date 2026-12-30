import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KernelSteps

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
namespace CurvesBelowTowersStatements
def AllGenusBasicProperties : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], ProPGrothendieck.GenusBasicProperties k
def AllTowerGaloisCorrespondence : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], ProPGrothendieck.TowerGaloisCorrespondence k Q
def AllSurfaceGroupsTorsionFree : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup Q)), ProPGrothendieck.SurfaceGroupTorsionFree₂ p Q a b
def AllSurfaceTowerKummerProperty : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup Q)), ProPGrothendieck.SurfaceTowerKummerProperty p k Q a b
def AllFullTowerSolutionEqTop : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], ProPGrothendieck.FullTowerSolutionEqTop k Q
def AllTowerConstantExtensionExists : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (k' : Type) [Field k'] [CharZero k'] [IsAlgClosed k']
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], ProPGrothendieck.TowerConstantExtensionExists k k' Q
def AllLinearDisjointnessGluing : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (k' : Type) [Field k'] [CharZero k'] [IsAlgClosed k']
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], ProPGrothendieck.LinearDisjointnessGluing k k' Q
def AllSolutionAscendsConstantExtension : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (k' : Type) [Field k'] [CharZero k'] [IsAlgClosed k']
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], ProPGrothendieck.SolutionAscendsConstantExtension k k' Q
def AllSolutionDescendsConstantExtension : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (k' : Type) [Field k'] [CharZero k'] [IsAlgClosed k']
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], ProPGrothendieck.SolutionDescendsConstantExtension k k' Q
def AllSolutionsMoveAlongTwist : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], ProPGrothendieck.SolutionsMoveAlongTwist k Q
def AllPadicInertiaDescription : Prop := ∀ (p : ℕ) [Fact p.Prime], ProPGrothendieck.PadicInertiaDescription p
def AllCyclotomicActionOnSurfaceTower : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup Q)), ProPGrothendieck.CyclotomicActionOnSurfaceTower p Q a b
def AllSurfaceTowerSolutionStable : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup Q)), ProPGrothendieck.SurfaceTowerSolutionStable p Q a b
def AllPadicSurfaceTowerHasSolution : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup Q)), ProPGrothendieck.PadicSurfaceTowerHasSolution p Q a b
def AllSurfaceTowerSolutionUnique : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup Q)), ProPGrothendieck.SurfaceTowerSolutionUnique p k Q a b
def AllSurfaceTowerUniqueMorphism : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup Q)), ProPGrothendieck.SurfaceTowerUniqueMorphism p Q a b
def AllStabilityUnderConstantExtension : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup Q))
    (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], ProPGrothendieck.StabilityUnderConstantExtension p k Q a b K
def AllDescentToCountableConstants : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup Q))
    (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], ProPGrothendieck.DescentToCountableConstants p k Q a b K
def AllConstantsEmbedInPadicClosure : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], ProPGrothendieck.ConstantsEmbedInPadicClosure p k K
def AllSubPadicSurfaceTowerHasSolution : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup Q))
    (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], ProPGrothendieck.SubPadicSurfaceTowerHasSolution p k Q a b K
def AllSurfaceTowerTheorem : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup Q))
    (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], ProPGrothendieck.SurfaceTowerTheorem p k Q a b K
def AllPrimesProPKernelProperty : Prop := ∀ (p : ℕ) [Fact p.Prime], ProPGrothendieck.ProPKernelProperty p
def CountableConstantsDescent : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k] (A : Set k), A.Countable →
  ∃ (K0 : Subfield K) (k0 : Subfield k) (_ : IsAlgClosed k0) (_ : Algebra K0 k0), Algebra.IsAlgebraic K0 k0 ∧ Countable K0 ∧ A ⊆ k0 ∧
    ∀ c : Finset k, ∃ c0 : Finset k0, ∀ σ0 : k0 ≃ₐ[K0] k0, (∀ x ∈ c0, σ0 x = x) →
      ∃ σ : k ≃ₐ[K] k, (∀ x ∈ c, σ x = x) ∧ ∀ x : k0, σ (x : k) = (σ0 x : k)
def ConstantDescentSecondProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup Q)), IsOddProPSurfaceGroup p a b → ∀ T : BranchedGaloisCover k Q, ∃ (x : T.KK) (A : Set k), A.Countable ∧
  ∀ (k0 : Subfield k) [IsAlgClosed k0], A ⊆ k0 → ∃ (T0 : BranchedGaloisCover k0 Q) (J : T0.KK →+* T.KK), T0.Ext k0.subtype T J ∧
    ∀ (τ : RingAut T.KK) (σ0 : k0 ≃+* k0), τ x = x → (∀ c : k0, τ (algebraMap k T.KK c) = algebraMap k T.KK (σ0 c)) →
      ∃ τ0 : RingAut T0.KK, ∀ z, J (τ0 z) = τ (J z)
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
def GeometricFunctionField (L : IntermediateField K Ω) : IntermediateField (algebraicClosure K Ω) Ω := adjoin _ (L : Set Ω)
def geometricFunctionFieldInclusion (L : IntermediateField K Ω) : L →+* GeometricFunctionField L :=
  (algebraMap L Ω).codRestrict (GeometricFunctionField L) fun x => subset_adjoin _ _ x.2
def IsCompleteCurveBelow (L : IntermediateField K Ω) (p : ℕ) {Q : Type} [Group Q] (h : Ge L →* Q) (M : IntermediateField K Ω) : Prop :=
  M ≤ L ∧ Algebra.trdeg K M = 1 ∧ ∃ i : Ge M →* Q, i.ker = MaxProPUnramifiedKernel M ∅ p ∧ ∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → i t = h s
end
def ForallCurves (T : ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero (algebraicClosure K Ω)]
    [IsAlgClosed (algebraicClosure K Ω)] (L : IntermediateField K Ω), Set (ValuationSubring L) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)]
    [IsAlgClosed (algebraicClosure K Ω)] (L : IntermediateField K Ω) C, Cv L C → T p K Ω L C
def CurveTowerComparison : Prop := ForallCurves fun p _ K Ω _ _ _ _ _ L C => (∃ n, IsFunctionFieldOfGenus (algebraicClosure K Ω) (GeometricFunctionField L) n) ∧ Algebra.IsAlgebraic (GeometricFunctionField L) Ω ∧
  (∀ x, x ∈ GeometricFunctionField L ↔ ∀ s : Ge L, s.1 x = x) ∧
  (∀ V, IsPlaceTrivialOnConstants K V → ∀ s : Ge L, (∀ z, z ∈ V ↔ s.1 z ∈ V) ↔ ∀ x ∈ V, V.valuation (s.1 x - x) < 1) ∧
  ∃ (ψ : (Ω ≃ₐ[GeometricFunctionField L] Ω) ≃* Ge L) (S : Finset (Place (algebraicClosure K Ω) (GeometricFunctionField L))), Continuous ψ ∧ Continuous ψ.symm ∧
    (∀ γ x, (ψ γ).1 x = γ x) ∧ (∀ V, V ∈ S ↔ V.1.comap (geometricFunctionFieldInclusion L) ∈ C) ∧ ∀ γ, ψ γ ∈ MaxProPUnramifiedKernel L C p ↔ CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S γ
def CompleteQuotientIsProP : Prop := ForallCurves fun p _ _ _ _ _ _ _ _ L C => ((MaxProPUnramifiedKernel L ∅ p).map (Ge L).subtype).Normal ∧
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (h : Ge L →* G), IsStableUnramifiedProPQuotient L C p h →
    CompactSpace G ∧ TotallyDisconnectedSpace G ∧ ProP p G
def QuotientHasTower : Prop := ForallCurves fun p _ K Ω _ _ _ _ _ L C =>
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (h : Ge L →* G), IsStableUnramifiedProPQuotient L C p h →
    (∃ T e, ProPGrothendieck.Rep L h T e) ∧ ∀ T e, ProPGrothendieck.Rep L h T e → (fx (algebraicClosure K Ω) T.af ⊤).map e = GeometricFunctionField L ∧
      ((∀ (O : Place (algebraicClosure K Ω) T.KK) (d : G), ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → d = 1) ↔ MaxProPUnramifiedKernel L ∅ p ≤ h.ker)
def B3A : Prop := ForallSurfaceQuotients fun p _ K Ω _ _ _ _ L _ _ g _ _ h => ∀ [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)],
  Nonempty (algebraicClosure K Ω →+* Qb p) → ∀ T e, ProPGrothendieck.Rep L h T e → ∀ M, IsCompleteCurveBelow L p h M →
    ∃ K1, T.Sol g K1 ∧ (K1 ⊓ fx (algebraicClosure K Ω) T.af ⊤).map e = GeometricFunctionField M
def B3B : Prop := ForallSurfaceQuotients fun p _ K Ω _ _ _ _ L _ _ g _ _ h => ∀ [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)],
  Nonempty (algebraicClosure K Ω →+* Qb p) → ∀ T e, ProPGrothendieck.Rep L h T e → (∃ K1, T.Sol g K1) → ∃ M, IsCompleteCurveBelow L p h M
theorem chi_eq (p : ℕ) [Fact p.Prime] {k k' : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
    (ι : k →+* k') (σ0 : k ≃+* k) (σ : k' ≃+* k') (h : ∀ c, ι (σ0 c) = σ (ι c)) :
    cyclotomicCharacter k' p σ = cyclotomicCharacter k p σ0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p : k) := ⟨by exact_mod_cast hp.ne_zero⟩
  have : NeZero (p : k') := ⟨by exact_mod_cast hp.ne_zero⟩
  apply Units.ext
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (p ^ n)
  have h1 := cyclotomicCharacter.spec p (n := n) σ0 ζ hζ.pow_eq_one
  have h2 := cyclotomicCharacter.spec p (n := n) σ (ι ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
  rw [← h, h1, ← map_pow] at h2
  exact (ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (ι.injective h2))).symm
theorem padicCyclotomicChar_eq_cyclotomicCharacter (p : ℕ) [Fact p.Prime] (σ : padicAbsGaloisGroup p) : padicCyclotomicChar σ = cyclotomicCharacter (Qb p) p σ.toRingEquiv := rfl
theorem co_iff {K Ω Q : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (p : ℕ) [Group Q] (h : Ge L →* Q) :
    IsGroupOfUniqueCompleteCurve L p h ↔ ∃! M, IsCompleteCurveBelow L p h M := Iff.rfl
end CurvesBelowTowersStatements
end ProPGrothendieck
