import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LineCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Main

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck.L0 (Qb chi form)
section
variable (p : ℕ) [Fact p.Prime] (k G : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ)
def LevelHomologyCoordinates : Prop := Fr p G r → ∀ V : Subgroup G, IsOpen (V : Set G) → ∃ (e : Fin (rk V r) → G) (ab : G → Fin (rk V r) → ℤ_[p]),
  (∀ i, e i ∈ V) ∧ (∀ i, IsHom p V fun v => ab v i) ∧ (∀ i, ab (e i) = Pi.single i 1) ∧
  (∀ l, IsHom p V l → ∀ v ∈ V, l v = ∑ i, l (e i) * ab v i) ∧
  (∀ w : G → ℂ_[p], ContinuousOn w V → (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') → ∀ v ∈ V, w v = form (fun i => w (e i)) (ab v)) ∧
  ∀ c : G → G, (∀ v ∈ V, c v ∈ V) → ContinuousOn c V → (∀ v ∈ V, ∀ v' ∈ V, c (v * v') = c v * c v') →
    ∀ u, ActsOnExteriorPowerBy p V (rk V r) c u ↔ u = (Matrix.of fun i l => ab (c (e l)) i).det
def FreeTowerLevelGenusBound : Prop := Fr p G r → ∀ T : BranchedGaloisCover k G, Max T r → ∀ V : Subgroup G, IsOpen (V : Set G) → ∃ n, 2 * n ≤ rk V r ∧ IsFunctionFieldOfGenus k (fx k T.af V) n
def FreeTowerRestrictionToOpen : Prop := Fr p G r → Nonempty (k →+* Qb p) → ∀ (D : Subgroup G) (T : BranchedGaloisCover k G), IsOpen (D : Set G) →
  (∃ (T1 : BranchedGaloisCover k D) (e : T1.KK ≃ₐ[k] T.KK), ∀ (v : D) z, e (T1.af v z) = T.af v (e z)) ∧
  ∀ (T1 : BranchedGaloisCover k D) (e : T1.KK ≃ₐ[k] T.KK), (∀ (v : D) z, e (T1.af v z) = T.af v (e z)) → (Max T r ↔ Max T1 (rk D r))
end
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
  {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Group E] (r : ℕ) (j : Q →* E) (φ : (Ω ≃ₐ[L] Ω) →* E)
def ActsOnTopPowerByCyclotomicPower (I : (Ω ≃ₐ[L] Ω) → Prop) (O : Subgroup Q) (w : ℕ) : Prop := ∃ U : OpenSubgroup (Ω ≃ₐ[L] Ω), ∀ s ∈ U, I s → ∀ c : Q → Q,
  (∀ x, j (c x) = φ s * j x * (φ s)⁻¹) → ActsOnExteriorPowerBy p O (rk O r) c ((cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ) ^ w)
theorem iff_exists_open_actsOnTopPowerByCyclotomicPower (I : (Ω ≃ₐ[L] Ω) → Prop) : HasTopPowerWeightAboveRank p r j φ I ↔ ∀ N : OpenSubgroup Q, ∃ (O : Subgroup Q) (w : ℕ),
    O ≤ N ∧ IsOpen (O : Set Q) ∧ (O.map j).Normal ∧ rk O r < 2 * w ∧ ActsOnTopPowerByCyclotomicPower p r j φ I O w :=
  forall_congr' fun _ => ⟨fun ⟨O, w, U, a, b, c, d, e⟩ => ⟨O, w, a, b, c, d, U, e⟩, fun ⟨O, w, a, b, c, d, U, e⟩ => ⟨O, w, U, a, b, c, d, e⟩⟩
end
def ExtensionTowerCorrespondence : Prop := ForallFreeProPExtension fun p _ K Ω Q _ _ _ _ L _ _ _ r j φ => Fr p Q r ∧ IsOpen (φ.range.comap j : Set Q) ∧
  (∀ N : Subgroup Q, IsOpen (N : Set Q) → ∃ O ≤ N, IsOpen (O : Set Q) ∧ (O.map j).Normal) ∧
  (∀ D O : Subgroup Q, O ≤ D → rk (O.subgroupOf D) (rk D r) = rk O r ∧
    ∀ n (κ : D → D) (c : Q → Q) u, (∀ x : D, (κ x : Q) = c x) → (ActsOnExteriorPowerBy p (O.subgroupOf D) n κ u ↔ ActsOnExteriorPowerBy p O n c u)) ∧
  ∀ [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)],
    (∃ (h : Ge L →* φ.range.comap j) (T : BranchedGaloisCover (algebraicClosure K Ω) (φ.range.comap j)) (e : T.KK →ₐ[algebraicClosure K Ω] Ω), (∀ s, j (h s) = φ s.1) ∧ Rep L h T e) ∧
    ∀ (h : Ge L →* φ.range.comap j) T e, (∀ s, j (h s) = φ s.1) → Rep L h T e →
      (∀ R : ℤ_[p]ˣ → MulAut (φ.range.comap j) → Prop, (∀ (s : Ω ≃ₐ[L] Ω) (κ : MulAut (φ.range.comap j)), (∀ x : φ.range.comap j, j (κ x) = φ s * j x * (φ s)⁻¹) →
        R (cyclotomicCharacter Ω p s.toRingEquiv) κ) → T.SmallAutomorphismsLiftToTowers p T K R) ∧
      ∀ ι, Lc p ι → ∀ (O : Subgroup Q) w, O ≤ φ.range.comap j → IsOpen (O : Set Q) → (O.map j).Normal →
        (InertiaActsOnTopPowerTower p T ι (O.subgroupOf _) (rk O r) w ↔ ActsOnTopPowerByCyclotomicPower p r j φ (IsInducedByPadicInertia₂ p ι) O w)
def FreeProPExtensionExample : Prop := ∀ q r₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ r₀ → ¬ ForallFreeProPExtension fun p _ K _ _ _ _ _ _ L _ _ _ r j φ => p = q → r = r₀ → IsSubPadic p K → FinitelyGeneratedFields.IsFinitelyGeneratedField K →
  ∀ ι, Lc p ι → Ce p j φ → HasTopPowerWeightAboveRank p r j φ (IsInducedByPadicInertia₂ p ι) → HasTopPowerWeightAboveRank p r j φ (fun _ => True) →
    ∃ D : Set (ValuationSubring L), D.Finite ∧ φ.ker = (MaxProPUnramifiedKernel L D p).map (Ge L).subtype
def allFreeGroupClasses : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), FreeGroupClasses p G r
def allFreeGroupHomomorphisms : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), JetWeightRange p G r
def allFreeProPSchreier : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), FreeProPSchreierTorsionFree p G r
def allHomologyCoordinates : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), LevelHomologyCoordinates p G r
def allTowerSection : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), FreeTowerSectionProperty p G r
def allWeightOneForms : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), DL p G r
def allExactCocycle : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), FreeTowerWeightOneDimension p G r
def allDeterminantCharacter : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), DeterminantWeightExists p G r
def allBeyondCliffordBound : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], CliffordRefinedBound k
def allFreeTowerLevelFamilyExists : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), FreeTowerLevelFamilyExists p G r
def allFreeGaloisSubtowerOfLevelFamily : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), FreeGaloisSubtowerOfLevelFamily p k G r
def allFreeTowerIsomorphism : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), FreeTowerCupProductsVanish p k G r
def allRamificationBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), LowGenusFreeTowerIsMaximal p k G r
def allTowerLowerBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), FreeTowerLevelGenusBound p k G r
def allTowerRestriction : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), FreeTowerRestrictionToOpen p k G r
def allFreeTowerIsLargest : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), FreeTowerIsLargest p k G r
def allTowerStability : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), FreeTowerSolutionStable p G r
def allFreeTowerSolutionUnique : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), FreeTowerSolutionUnique p k G r
def allTowerTwist : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), FreeSolutionsMoveAlongTwist k G r
def allConstantExtension : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (k' : Type) [Field k'] [CharZero k'] [IsAlgClosed k']
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), FreeTowerConstantExtension k k' G r
def allLocalTowerTheorem : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ)
  (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], LocalFreeTowerTheorem p k G r K
def aTS : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ)
  (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], SubPadicFreeTowerProperty p k G r K
def allActionExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ)
  (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], FreeTowerOpenSubgroupExtension p k G r K
def allEquivarianceExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], FreeTowerEquivarianceExtends p k G
def aGK : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ), FreeQuotientOverAlgebraicClosure p G r
end ProPGrothendieck.FreeGroupTowers
