import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CompleteFibre
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.InvariantValuation

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
structure Ba {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E] (j : Y.Q →* E) (κ : E →* MulAut Y.Q) where
  (K k N : Type)
  [f0 : Field K] [f1 : Field k] [f2 : Field N] [a1 : Algebra K k] [a2 : Algebra K N] [cz : CharZero k] [cl : IsAlgClosed k] [al : Algebra.IsAlgebraic K k]
  Φ : E →* (N ≃ₐ[K] N)
  d : ℕ
  t : Fin d → N
  S : Finset N
  x : CoordinateIntegralClosure K t →ₐ[K] k
  tb : IsTranscendenceBasis K t
  fix : ∀ z, (∀ e, Φ e z = z) ↔ z ∈ adjoin K (Set.range t ∪ S)
  opn : ∀ z, IsOpen {e | Φ e z = z}
  trivialOnSurfaceGroup : ∀ q, Φ (j q) = 1
  un : ∀ m : Ideal (CoordinateIntegralClosure K t), m ≠ ⊤ → ∀ e, (∀ y z : CoordinateIntegralClosure K t, z.1 = Φ e y → z - y ∈ m) → ∃ q, κ e = MulAut.conj q
attribute [instance] Ba.f0 Ba.f1 Ba.f2 Ba.a1 Ba.a2 Ba.cz Ba.cl Ba.al
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {E : Type} [Group E] [TopologicalSpace E] {j : Y.Q →* E} {κ : E →* MulAut Y.Q} (W : Ba Y E j κ)
def Ba.IsFibreAtPoint (T : BranchedGaloisCover W.k Y.Q) (B : Finset T.KK) : Prop := T.IsFreeOnPlacesWithGenus Y.g ∧ adjoin W.k B = fx W.k T.af ⊤ ∧ ∃ c : Finset W.k, ∀ σ : W.k ≃ₐ[W.K] W.k, (∀ a ∈ c, σ a = a) →
  ∃ e τ, (∀ y z : CoordinateIntegralClosure W.K W.t, z.1 = W.Φ e y → W.x z = σ (W.x y)) ∧ T.LiesOverWithActionFixing σ τ (κ e) B
def Ba.CurveActionAgreesNearIdentity {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (i : W.N →+* Ω) (P : RingAut Ω → Prop) : Prop := ∃ (T : BranchedGaloisCover Ω Y.Q) (B : Finset T.KK) (C : Finset Ω), T.IsFreeOnPlacesWithGenus Y.g ∧ adjoin Ω B = fx Ω T.af ⊤ ∧
  ∀ (s : RingAut Ω) e, P s → (∀ z ∈ C, s z = z) → (∀ z, s (i z) = i (W.Φ e z)) → ∃ τ, T.LiesOverWithActionFixing s τ (κ e) B
def Ba.HoldsForAllEmbeddings : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (i : W.N →+* Ω), W.CurveActionAgreesNearIdentity i fun _ => True
def Ba.IsPadicBaseChange (ι : W.k →+* Qb p) {Z : Ac Y} (V : HigherBaseExtension Z) (i : W.N →+* V.Ω) (y : RationalPoints₂ (Qb p) V.t) : Prop := (∀ c, i (algebraMap W.K _ c) = algebraMap (Qb p) _ (ι (algebraMap W.K _ c))) ∧
  Set.range V.t = i '' Set.range W.t ∧ (∀ (a : CoordinateIntegralClosure W.K W.t) (b : CoordinateIntegralClosure (Qb p) V.t), b.1 = i a → y b = ι (W.x a)) ∧ ∀ e, ∃ a, (∀ z, V.π e (i z) = i (W.Φ a z)) ∧ Z.κ e = κ a
variable {Z : Ac Y} (V : HigherBaseExtension Z) [CharZero V.Ω]
def IsFamilyWithFibreAtValuation (y : RationalPoints₂ (Qb p) V.t) (U : BranchedGaloisCover (Qb p) Y.Q) : Prop := ∃ (O : ValuationSubring V.Ω) (π : V.Ω → Qb p) (T : BranchedGaloisCover V.Ω Y.Q) (u : T.KK) (R : ValuationSubring T.KK) (r : T.KK → U.KK), NodalCurveReduction.IsResidueMap₂ O π ∧
  (∀ a : CoordinateIntegralClosure (Qb p) V.t, a.1 ∈ O ∧ π a = y a) ∧ (∀ C : Finset V.Ω, ∃ c : Finset (Qb p), ∀ σ : Qb p ≃+* Qb p, (∀ a ∈ c, σ a = a) → ∃ s : RingAut V.Ω,
    (∀ a, s (algebraMap _ _ a) = algebraMap _ _ (σ a)) ∧ (∀ z ∈ C, s z = z) ∧ PreservesValuationSubring₃ s O) ∧ T.IsFreeOnPlacesWithGenus Y.g ∧ (∀ B : Finset T.KK, (∀ z ∈ B, z ∈ fx V.Ω T.af ⊤) → ∃ C : Finset V.Ω, ∀ e, (∀ z ∈ C, V.π e z = z) → ∃ τ, T.LiesOverWithActionFixing (V.π e) τ (Z.κ e) B) ∧
  u ∈ fx V.Ω T.af ⊤ ∧ LiesOverGaussPoint O u R ∧
  (∀ R', LiesOverGaussPoint O u R' → ((∀ d, PreservesValuationSubring₃ (T.af d) R') ↔ R' = R)) ∧ NodalCurveReduction.IsResidueMap₂ R r ∧ (∀ a ∈ O, r (algebraMap _ _ a) = algebraMap _ _ (π a)) ∧ ∀ d, ∀ z ∈ R, r (T.af d z) = U.af d (r z)
end
def ForAllSurfaceExtensionData (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E] (j : Y.Q →* E) (κ : E →* MulAut Y.Q), Ba Y E j κ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (j : Y.Q →* E) κ W,
    Continuous j → Function.Injective j → (∀ e q, j (κ e q) = e * j q * e⁻¹) → T p Y E j κ W
def ForAllGaloisActions (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (k F E : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra F k] [Group E] [TopologicalSpace E], (E →* (k ≃ₐ[F] k)) → (E →* MulAut Y.Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (k : Type) [Field k] [CharZero k] [IsAlgClosed k], SurfaceActionLimitTower.C.ForAllGaloisExtensionsBy p k Y.Q (tp Y.a) (tp Y.b) fun F E _ _ _ _ _ π κ => T p Y k F E π κ
def SubPadicFinitelyGenerated : Prop := ∀ (p : ℕ) [Fact p.Prime] (K F : Type) [Field K] [Field F] [Algebra K F], IsSubPadic p K → (⊤ : IntermediateField K F).FG → IsSubPadic p F
def CurveModelExists : Prop := SurfaceActionWeightCriterion.ForAllSurfaceTowers fun p _ _ k _ _ _ T => Nonempty (k →+* Qb p) → ∀ B : Finset T.KK, (∀ z ∈ B, z ∈ fx k T.af ⊤) → ∃ C : Finset k, ∀ s : k ≃+* k, (∀ a ∈ C, s a = a) → ∃ τ κ, T.LiesOverWithActionFixing s τ κ B
def FieldOfDefinitionStatement : Prop := SurfaceActionWeightCriterion.ForAllSurfaceTowers fun p _ Y k _ _ _ T => Nonempty (k →+* Qb p) → ∀ B : Finset T.KK, ∃ C : Finset k, ∀ (k₀ : Type) [Field k₀] [CharZero k₀] [IsAlgClosed k₀] (ι : k₀ →+* k), (∀ a ∈ C, a ∈ ι.range) →
  ∃ (T₀ : BranchedGaloisCover k₀ Y.Q) (J : _), T₀.Ext ι T J ∧ T₀.IsFreeOnPlacesWithGenus Y.g ∧ (∀ z ∈ B, z ∈ J.range) ∧ ∀ (s₀ : k₀ ≃+* k₀) (s : k ≃+* k) τ κ, (∀ a, ι (s₀ a) = s (ι a)) → T.LiesOverWithActionFixing s τ κ ∅ → ∃ τ₀, T₀.LiesOverWithActionFixing s₀ τ₀ κ ∅ ∧ ∀ z, J (τ₀ z) = τ (J z)
def GeneratedTowerStatement : Prop := SurfaceActionWeightCriterion.AA fun p _ Y Z A => ∀ (T : BranchedGaloisCover (Qb p) Y.Q) (B : Finset T.KK), T.IsFreeOnPlacesWithGenus Y.g → adjoin (Qb p) B = fx (Qb p) T.af ⊤ → (Z.HoldsNearOne A fun e => ∃ τ, T.LiesOverWithActionFixing (Z.pr e) τ (Z.κ e) B) → Z.ActsOnTowerNearOne A T
def G2 : Prop := ForAllGaloisActions fun p _ Y k _ _ _ _ _ _ _ _ _ π κ => SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π → ∃ T : BranchedGaloisCover k Y.Q, T.IsFreeOnPlacesWithGenus Y.g ∧ ∀ e, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) ∅
def OpenSubgroupExtension : Prop := ForAllGaloisActions fun p _ Y k F _ _ _ _ _ _ _ _ π κ => IsSubPadic p F → ∀ (T : BranchedGaloisCover k Y.Q) (C : Finset k), T.IsFreeOnPlacesWithGenus Y.g → (∀ e, (∀ z ∈ C, π e z = z) → ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) ∅) → ∀ e, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) ∅
def CountableDetectingSet : Prop := ForAllSurfaceExtensionData fun _ _ _ _ _ _ _ κ W => ∃ D : Set W.N, D.Countable ∧ (∀ z ∈ D, z ∈ CoordinateIntegralClosure W.K W.t) ∧
  ∀ e, (∃ q, κ e = MulAut.conj q) ∨ ∃ (n : ℕ) (a y : Fin n → W.N), (∀ l, a l ∈ D ∧ y l ∈ D) ∧ ∑ l, a l * (W.Φ e (y l) - y l) = 1
def SubfieldOverSmallConstants : Prop := ForAllSurfaceExtensionData fun _ _ _ _ _ _ _ _ W => ∀ D : Set W.N, D.Countable → ∃ c : Set W.K, c.Countable ∧ ∀ K₀ : Subfield W.K, c ⊆ K₀ → ∃ N₀ : IntermediateField K₀ W.N, D ∪ (Set.range W.t ∪ W.S) ⊆ N₀ ∧
  (∀ z ∈ D, z ∈ CoordinateIntegralClosure W.K W.t → z ∈ CoordinateIntegralClosure K₀ W.t) ∧ ∀ z ∈ N₀, (∀ e, W.Φ e z ∈ N₀) ∧ IsAlgebraic (adjoin K₀ (Set.range W.t)) z ∧ ((∀ e, W.Φ e z = z) → z ∈ adjoin K₀ (Set.range W.t ∪ W.S))
def X2 : Prop := ForAllSurfaceExtensionData fun p _ Y E _ _ j κ W => IsSubPadic p W.K → ∀ T B, W.IsFibreAtPoint T B → ∃ (W₀ : Ba Y E j κ) (f : W₀.N →+* W.N) (T₀ : _) (B₀ : _), Countable W₀.K ∧ IsSubPadic p W₀.K ∧ W₀.IsFibreAtPoint T₀ B₀ ∧ ∀ e z, f (W₀.Φ e z) = W.Φ e (f z)
def B0 : Prop := ForAllSurfaceExtensionData fun p _ _ _ _ _ _ _ W => ∀ ι : W.k →+* Qb p, ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra (Qb p) Ω) (_ : IsAlgClosed Ω) (i : W.N →+* Ω) (y : RationalPoints₂ (Qb p) (i ∘ W.t)), IsTranscendenceBasis (Qb p) (i ∘ W.t) ∧
  (∀ c, i (algebraMap W.K _ c) = algebraMap (Qb p) _ (ι (algebraMap W.K _ c))) ∧ (∀ (a : CoordinateIntegralClosure W.K W.t) (b : CoordinateIntegralClosure (Qb p) (i ∘ W.t)), b.1 = i a → y b = ι (W.x a)) ∧
  ∀ s : RingAut Ω, (∀ z ∈ adjoin W.K (Set.range W.t ∪ W.S), s (i z) = i z) → ∃ e, ∀ z, s (i z) = i (W.Φ e z)
def BaseChangeOfConstants : Prop := ForAllSurfaceExtensionData fun p _ Y _ _ _ _ _ W => ∀ ι : W.k →+* Qb p, FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : W.K => ι (algebraMap _ _ c))) → ∃ (Z : Ac Y) (V : HigherBaseExtension Z) (i : _) (y : _), W.IsPadicBaseChange ι V i y
def BranchedCoverFamilyProperty : Prop := ForAllSurfaceExtensionData fun p _ Y _ _ _ _ _ W => ∀ ι (Z : Ac Y) (V : HigherBaseExtension Z) i y T B (U : BranchedGaloisCover (Qb p) Y.Q) J, W.IsPadicBaseChange ι V i y → W.IsFibreAtPoint T B → T.Ext ι U J → Z.ActsOnTowerNearOne (V.De y) U
def DecompositionGroupCriterion : Prop := SurfaceActionLimitTower.M.ForAllHigherBases fun p _ _ Z V => ∀ y, Z.ExistsTowerActedOn (V.De y) → SurfaceActionLimitTower.IsCompleteCurveGroup₂ p V.π
def PadicEmbeddingReduction : Prop := SurfaceActionLimitTower.M.ForAllHigherBases fun p _ _ Z V => ∀ [CharZero V.Ω] y U, Z.ActsOnTowerNearOne (V.De y) U → SurfaceActionLimitTower.IsCompleteCurveGroup₂ p V.π → Nonempty (V.Ω →+* Qb p) ∧ IsFamilyWithFibreAtValuation V y U
def BranchedCoverRigidity : Prop := ForAllSurfaceExtensionData fun p _ Y _ _ _ _ _ W => ∀ ι (Z : Ac Y) (V : HigherBaseExtension Z) [CharZero V.Ω] i y T B (U : BranchedGaloisCover (Qb p) Y.Q) J, W.IsPadicBaseChange ι V i y → W.IsFibreAtPoint T B → T.Ext ι U J → Nonempty (V.Ω →+* Qb p) → IsFamilyWithFibreAtValuation V y U →
  W.CurveActionAgreesNearIdentity i fun s => ∃ σ : Qb p ≃+* Qb p, ∀ a, s (algebraMap _ _ a) = algebraMap _ _ (σ a)
def D1 : Prop := ∀ (K L Ω : Type) [Field K] [Field L] [IsAlgClosed L] [Field Ω] [IsAlgClosed Ω] [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] (t : Set Ω) (C : Finset Ω),
  IsTranscendenceBasis L ((↑) : t → Ω) → ∀ Ω₀, Ω₀ = algebraicClosure (adjoin K t) Ω → ∃ (n : ℕ) (Ω₁ : IntermediateField Ω₀ Ω) (u : Fin n → Ω₁), IsAlgClosed Ω₁ ∧ IsTranscendenceBasis Ω₀ u ∧ (∀ z ∈ C, z ∈ Ω₁) ∧
    ∀ s₁ : RingAut Ω₁, (∀ l, s₁ (u l) = u l) → (∀ z : Ω₁, z.1 ∈ adjoin K t → s₁ z = z) → ∃ (s : RingAut Ω) (σ : L ≃+* L), (∀ z : Ω₁, s z = s₁ z) ∧ ∀ a, s (algebraMap _ _ a) = algebraMap _ _ (σ a)
def GeneralPointExists : Prop := ∀ (k Ω : Type) [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] d (t : Fin d → Ω) (B : Finset Ω), IsTranscendenceBasis k t → 0 ∉ B →
  ∃ x : RationalPoints₂ k t, ∀ b ∈ B, ∃ v w : CoordinateIntegralClosure k t, b * v = w ∧ x v ≠ 0 ∧ x w ≠ 0
def D2 : Prop := ForAllSurfaceExtensionData fun _ _ _ _ _ _ _ _ W => ∀ (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω] (i : W.N →+* k) n (u : Fin n → Ω), IsTranscendenceBasis k u →
  (W.CurveActionAgreesNearIdentity ((algebraMap k Ω).comp i) fun _ => True) → W.CurveActionAgreesNearIdentity i fun _ => True
def AlgebraicClosureTransfer : Prop := ForAllSurfaceExtensionData fun _ _ _ _ _ _ _ _ W => ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] [Algebra W.N k] [Algebra.IsAlgebraic W.N k], (W.CurveActionAgreesNearIdentity (algebraMap W.N k) fun _ => True) → W.HoldsForAllEmbeddings
def ConstantEmbeddingProperty : Prop := ForAllSurfaceExtensionData fun p _ Y _ _ _ _ _ W => ∀ ι (Z : Ac Y) (V : HigherBaseExtension Z) [CharZero V.Ω] i y, W.IsPadicBaseChange ι V i y → Nonempty (V.Ω →+* Qb p) →
  (W.CurveActionAgreesNearIdentity i fun s => ∃ σ : Qb p ≃+* Qb p, ∀ a, s (algebraMap _ _ a) = algebraMap _ _ (σ a)) → W.HoldsForAllEmbeddings
def FibreMainStatement : Prop := ForAllSurfaceExtensionData fun p _ _ _ _ _ _ _ W => IsSubPadic p W.K → ∀ T B, W.IsFibreAtPoint T B → W.HoldsForAllEmbeddings
def CoordinatesAndPoints : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (A : Finset Ω) [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω] (m : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω)),
  m.IsMaximal → ∃ (d : ℕ) (t : Fin d → Ω) (x : CoordinateIntegralClosure K t →ₐ[K] algebraicClosure K Ω) (c : Finset (algebraicClosure K Ω)), IsTranscendenceBasis K t ∧ (∀ l, t l ∈ adjoin K (A : Set Ω)) ∧
    (∀ z, z ∈ CoordinateIntegralClosure K t ↔ z ∈ integralClosure (Algebra.adjoin K (A : Set Ω)) Ω) ∧ ∀ σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω, (∀ a ∈ c, σ a = a) →
      ∃ s : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω, (∀ y z, z.1 = s y.1 → (z ∈ m ↔ y ∈ m)) ∧ (∀ a, (σ a : Ω) = s a) ∧ ∀ y z : CoordinateIntegralClosure K t, z.1 = s y → x z = σ (x y)
def OfS : Prop := (CountableDetectingSet → SubfieldOverSmallConstants → FieldOfDefinitionStatement → X2) ∧ (B0 → BaseChangeOfConstants) ∧ (DecompositionGroupConj → GeneratedTowerStatement → BranchedCoverFamilyProperty) ∧ (DecompositionGroupConj → WeightsSpreadOverPoints → HigherBaseCore → DecompositionGroupCriterion) ∧ (InvariantValuationAtPoint → DecompositionGroupConj → G2 → CurveFamilyReduction.NoFiniteOrbitClass → CurveFamilyReduction.ReducesToFullTower → PadicEmbeddingReduction) ∧ (CurveModelExists → BranchedCoverRigidity) ∧ (InvariantValuationAtPoint → GeneralPointExists → D2) ∧ (FieldOfDefinitionStatement → D1 → D2 → AlgebraicClosureTransfer → ConstantEmbeddingProperty) ∧
  (X2 → BaseChangeOfConstants → BranchedCoverFamilyProperty → DecompositionGroupCriterion → PadicEmbeddingReduction → BranchedCoverRigidity → ConstantEmbeddingProperty → FibreMainStatement) ∧ (SubPadicFinitelyGenerated → CoordinatesAndPoints → OpenSubgroupExtension → FibreMainStatement → SurfaceActionLimitTower.OneFibreCriterionSubPadic)
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
