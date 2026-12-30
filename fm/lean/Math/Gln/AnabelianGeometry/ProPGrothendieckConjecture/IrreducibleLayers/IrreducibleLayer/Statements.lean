import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FinitelyFixedStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.DenseActionStatements

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.IR.J2 Cardinal
open ProPGrothendieck.MarkedExtensions₂ (FrobeniusGroupData₂ WK IsFrobeniusOffSet)
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap GaussPoints₂ PowerBasisAtGaussPoints DecompositionGroupResidueField)
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology
section
variable {Q E k Ω : Type} [Group Q] [TopologicalSpace Q] [Group E] [Field k] [Field Ω] [Algebra k Ω] {F : IntermediateField k Ω} (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω))
def ConjugatesActionBy (s : Ω → Ω) (c : MulAut Q) : Prop := Continuous c ∧ ∀ e, ∃ e', (∀ z, π e' (s z) = s (π e z)) ∧ ∀ y y', j y' = e * j y * e⁻¹ → j (c y') = e' * j (c y) * e'⁻¹
def FiniteSetStabilizerKeepsAction : Prop := ∃ S : Finset Ω, ∀ (s : Ω ≃+* Ω) (σ : k ≃+* k), (∀ z ∈ S, s z = z) → (∀ z, s (algebraMap k Ω z) = algebraMap k Ω (σ z)) → ∃ c, ConjugatesActionBy j π s c
def FixingSetKeepsAction (T : Set k) : Prop := ∃ S : Finset Ω, ∀ s : Ω ≃+* Ω, (∀ z ∈ S, s z = z) → (∀ z ∈ T, s (algebraMap k Ω z) = algebraMap k Ω z) → ∃ c, ConjugatesActionBy j π s c
end
def ComplexBaseSingleLayerCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k], p ≠ 2 → #k ≤ 𝔠 → MarkedSurfaceGroups.ForallProfiniteExtension k fun _ Q E _ _ _ _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (FiniteSetStabilizerKeepsAction j π ∧ G1 p {c | ∃ e, ∀ y, j (c y) = e * j y * e⁻¹} ↔ SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π ∧ (j.range ⊔ Subgroup.centralizer (j.range : Set E)).index = 0)
def IsFiniteOverPurelyTranscendental₂ (K : Type) [Field K] [CharZero K] : Prop := #K ≤ 𝔠 ∧ ∃ T : Set K, AlgebraicIndependent ℚ ((↑) : T → K) ∧ FiniteDimensional (adjoin ℚ T) K
def SingleIrreducibleLayerTheorem : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K], p ≠ 2 → IsFiniteOverPurelyTranscendental₂ K → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q _ _ _ F _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → G1 p {k | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹} → SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π
def FiniteOverTranscendentalClosure : Prop := ∀ (K : Type) [Field K] [CharZero K], ((⊤ : IntermediateField ℚ K).FG → IsFiniteOverPurelyTranscendental₂ K) ∧ (IsFiniteOverPurelyTranscendental₂ K → ∀ (L : Type) [Field L] [CharZero L] [Algebra K L], FiniteDimensional K L → IsFiniteOverPurelyTranscendental₂ L)
def MapActsOnSecondHomologyBy (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (a b : Fin g → Q) (c : Q → Q) (u : ℤ_[p]ˣ) : Prop :=
  ∀ l l' : Q →* Multiplicative ℤ_[p], Continuous l → Continuous l' → om p (c ∘ a) (c ∘ b) l l' = u * om p a b l l'
def IsWeightedBase (p : ℕ) [Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] [Pf B] (Γ : Subgroup B) (a : B) : Prop := ∃ (B' : Type) (_ : Group B') (_ : TopologicalSpace B') (_ : Pf B') (W : FrobeniusGroupData₂ p B') (t : B' →ₜ* B),
  W.Ax ∧ W.Z = ⊥ ∧ W.G.map t.toMonoidHom = Γ ∧ t.toMonoidHom.range ≤ (Γ ⊔ Subgroup.zpowers a).topologicalClosure
def ForallWeightedSurfaceAction (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E], FrobeniusGroupData₂ p E → (E →* MulAut Y.Q) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E] [Pf E]
  (W : FrobeniusGroupData₂ p E) (j : Y.Q →* E) (κ : E →* MulAut Y.Q), W.Ax → Continuous j → W.Z = j.range → (∀ q, κ (j q) = MulAut.conj q) → (Continuous fun z : E × Y.Q => κ z.1 z.2) → T p Y E W κ
def E0 : Prop := ForallSurfaceLayer fun p _ _ _ _ _ O h _ χ => ∀ ψ : O →* DualNumber (PadicAlgCl p), Continuous ψ → ∃ ev : SurfacePowerSeriesRing p h →+* _, Continuous ev ∧ ev.toMonoidHom.comp χ = ψ
def GeneralTorsionPointsSuffice : Prop := ForallSurfaceLayer fun p _ Q _ _ G O _ _ _ => ∀ l : Q →ₜ* Multiplicative (PadicAlgCl p), ActsIrreduciblyOnLayer p G O → (∀ (ψ : O →* DualNumber (PadicAlgCl p)) (φ : O →* PadicAlgCl p) n, Continuous ψ → φ ≠ 1 → φ ^ p ^ n = 1 →
  (∀ y, (ψ y).fst = φ y ∧ (ψ y).snd = φ y * (l y).toAdd) → Submodule.span (PadicAlgCl p) {A | ∃ k ∈ HomologyTrivialStabilizer₂ p G O, IsActionOnCohomology φ k A} = ⊤ → ∀ k ∈ HomologyTrivialStabilizer₂ p G O, ∀ γ, IsTracePowerOverDet ψ k γ → γ.snd = 0) → IsTraceRatioConstantAlong p G O (fun _ => True) fun y => algebraMap _ ℂ_[p] (l y).toAdd
def CupProductPrimitivesExist : Prop := ForallSurfaceLayer fun p _ _ _ _ _ O _ _ _ => ∀ φ : O →* PadicAlgCl p, Continuous φ → φ ≠ 1 → ∃ S : ContinuousTwistedCocycles (1 : O →* PadicAlgCl p) →ₗ[PadicAlgCl p] ContinuousTwistedCocycles φ →ₗ[PadicAlgCl p] O → PadicAlgCl p, ∀ l c, Continuous (S l c) ∧
  (∀ x y, S l c (x * y) = S l c x + φ x * S l c y + l.1 x * φ x * c.1 y) ∧ (c.1 = ⇑φ - 1 → S l c = l.1 * ⇑φ)
def InnerDerivationScalarDeformation : Prop := ∀ (K M : Type) [Field K] [AddCommGroup M] [Module (DualNumber K) M] r (e : Module.Basis (Fin r) (DualNumber K) M) (A : Module.End (DualNumber K) M) (Z : Matrix _ _ K) (t : K) γ u D, IsUnit A →
  u = (LinearMap.toMatrix e e A).map (·.fst) → D = (LinearMap.toMatrix e e A).map (·.snd) → D = Z * u - u * Z + t • u → γ * A.det = A.trace _ _ ^ r → γ.snd = 0
def LowWeightStableSpaceIsDirections : Prop := ForallWeightedSurfaceAction fun p _ Y _ _ _ W κ => ∀ (O : Subgroup Y.Q) (A : Submodule (PadicAlgCl p) (Y.Q → PadicAlgCl p)) (w : ℝ), IsOpenCharacteristicSubgroup O → A ≤ ContinuousTwistedCocycles (1 : Y.Q →* PadicAlgCl p) → w < 1 → (∀ x, ∀ l ∈ A, l ∘ κ x ∈ A) →
  (∀ x q α, ∀ l ∈ A, (x, q) ∈ W.Ph → l ≠ 0 → l ∘ κ x = α • l → ‖W.ι α‖ ^ 2 = q ^ w) → ∀ l ∈ A, ∀ (ψ : O →* DualNumber (PadicAlgCl p)) (φ : O →* PadicAlgCl p) n, Continuous ψ → φ ≠ 1 → φ ^ p ^ n = 1 →
    (∀ y, (ψ y).fst = φ y ∧ (ψ y).snd = φ y * l y) → Submodule.span (PadicAlgCl p) {B | ∃ k ∈ HomologyTrivialStabilizer₂ p (cs (W.G.map κ)) O, IsActionOnCohomology φ k B} = ⊤ → ∀ k ∈ HomologyTrivialStabilizer₂ p (cs (W.G.map κ)) O, ∀ γ, IsTracePowerOverDet ψ k γ → γ.snd = 0
def LargeEigenvaluesLargeMultiplier : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (c : MulAut Y.Q) (ι : PadicAlgCl p →+* ℂ), Continuous c → (∃! u, MapActsOnSecondHomologyBy p Y.a Y.b c u) ∧ ∀ u, MapActsOnSecondHomologyBy p Y.a Y.b c u →
  (∀ α, ∀ l ∈ ContinuousTwistedCocycles (1 : Y.Q →* PadicAlgCl p), l ≠ 0 → l ∘ c = α • l → 1 < ‖ι α‖) → ¬ IsOfFinOrder u
def MultiplierFiniteOnGeometricGroup : Prop := ForallWeightedSurfaceAction fun p _ Y _ _ _ W κ => (∀ e ∈ W.G, ∀ u, MapActsOnSecondHomologyBy p Y.a Y.b (κ e) u → IsOfFinOrder u) ∧ (G1 p (cs (W.G.map κ)) → ∃ e u, MapActsOnSecondHomologyBy p Y.a Y.b (κ e) u ∧ ¬ IsOfFinOrder u)
def ForallUnramifiedProfiniteMap (T : ∀ (k Ω B : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] (F : IntermediateField k Ω) [Group B] [TopologicalSpace B] [Pf B], ((Ω ≃ₐ[F] Ω) →ₜ* B) → Prop) : Prop :=
  ∀ (k Ω B : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (F : IntermediateField k Ω) [Algebra.IsAlgebraic F Ω] (A : Finset Ω) [Group B] [TopologicalSpace B] [Pf B] (ρ : (Ω ≃ₐ[F] Ω) →ₜ* B),
    #k ≤ 𝔠 → F = adjoin k A → (∀ m : Ideal (integralClosure (Algebra.adjoin k (A : Set Ω)) Ω), m.IsMaximal → ∀ s : Ω ≃ₐ[F] Ω, (∀ y z : integralClosure (Algebra.adjoin k (A : Set Ω)) Ω, z.1 = s y → z - y ∈ m) → ρ s = 1) → T k Ω B F ρ
def LineHasNoCover : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (v : Ω) [Algebra.IsAlgebraic k⟮v⟯ Ω] [IsAlgClosed Ω] (N : Subgroup (Ω ≃ₐ[k⟮v⟯] Ω)), #k ≤ 𝔠 → IsClosed (N : Set (Ω ≃ₐ[k⟮v⟯] Ω)) →
  (∀ V, IsPlaceTrivialOnConstants k V → v ∈ V → ∀ s : Ω ≃ₐ[k⟮v⟯] Ω, IsInertiaMap V s → s ∈ N) → N = ⊤
def GenericFibreSurjective : Prop := ForallUnramifiedProfiniteMap fun k _ _ _ _ _ _ F _ _ _ ρ => 2 ≤ Algebra.trdeg k F → ∃ v ∈ F, Transcendental k v ∧ ∀ g, ∃ g', ρ g' = ρ g ∧ ∀ z, IsAlgebraic k⟮v⟯ z → g' z = z
def CurveCaseImageFinitelyGenerated : Prop := ForallUnramifiedProfiniteMap fun k Ω _ _ _ _ _ F _ _ _ ρ => ∀ (p : ℕ) [Fact p.Prime], Algebra.trdeg k F = 1 → (∀ U : OpenSubgroup ρ.toMonoidHom.range, ∃ e, U.toSubgroup.index = p ^ e) → ∃ z : Ω, ∀ D : Subgroup (Ω ≃ₐ[F] Ω), IsClosed (D : Set (Ω ≃ₐ[F] Ω)) →
  (∀ g : Ω ≃ₐ[F] Ω, ∃ d ∈ D, d z = g z) → D.map ρ.toMonoidHom = ρ.toMonoidHom.range
def SpecializationOfConstantField : Prop := ∀ (k : Type) [Field k] [CharZero k] (T : Set k) (c : Finset k), #k ≤ 𝔠 → IsTranscendenceBasis ℚ ((↑) : T → k) → ∃ (l : ℕ) (O : ValuationSubring k), l.Prime ∧ (c : Set k) ⊆ O ∧ O.valuation l < 1 ∧
  ∀ a ∈ adjoin ℚ T, a ∈ O → ∃ m : ℕ, O.valuation (a - m) < 1
def DiscHasNoDegreePCover : Prop := ∀ (p : ℕ) [Fact p.Prime] (k Ω B : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (x z : Ω) [Algebra.IsAlgebraic k⟮x⟯ Ω] [IsAlgClosed Ω] [Group B] [TopologicalSpace B] [Pf B]
  (ρ : MulAction.stabilizer (Ω ≃ₐ[k⟮x⟯] Ω) z →ₜ* B) (N : Subgroup (Ω ≃ₐ[k⟮x⟯] Ω)) (O : ValuationSubring k) (R V : ValuationSubring Ω) (a : k), Transcendental k x → (∀ U : OpenSubgroup ρ.toMonoidHom.range, ∃ e, U.toSubgroup.index = p ^ e) → N = ρ.toMonoidHom.ker.map (Subgroup.subtype _) →
    O.valuation p = 1 → LiesOverGaussPoint O x R → (∀ g : Ω ≃ₐ[k⟮x⟯] Ω, ∃ d : Ω ≃ₐ[k⟮x⟯] Ω, SurfaceActionWeightCriterion.PreservesValuationSubring₃ d R ∧ d⁻¹ * g ∈ N) → V.comap (algebraMap k Ω) = O → a ∈ O → V.valuation (x - algebraMap k Ω a) < 1 →
    IsIntegral (Subring.closure (insert x (algebraMap k Ω '' O))) z → (∀ g : Ω ≃ₐ[k⟮x⟯] Ω, V.valuation (g z - z) < 1 → g z = z) →
    (∀ P a', IsPlaceTrivialOnConstants k P → O.valuation (a' - a) < 1 → P.valuation (x - algebraMap k Ω a') < 1 → ∀ s : Ω ≃ₐ[k⟮x⟯] Ω, IsInertiaMap P s → s ∈ N) → ∀ s : Ω ≃ₐ[k⟮x⟯] Ω, IsInertiaMap V s → s ∈ N
def GeometricMapExtendsByFrobenius : Prop := ∀ (p : ℕ) [Fact p.Prime] (k K Ω B : Type) [Field k] [Finite k] [Field K] [Algebra k K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group B] [TopologicalSpace B] [Pf B] (S : Set (ValuationSubring K))
  (ρ : fixingSubgroup (Ω ≃ₐ[K] Ω) {y : Ω | IsOfFinOrder y} →ₜ* B) (φ : Ω ≃ₐ[K] Ω) (a : B), (p : k) ≠ 0 → (⊤ : IntermediateField k K).FG → Algebra.trdeg k K = 1 → S.Finite → (∀ y, IsOfFinOrder y → φ y = y ^ Nat.card k) →
    (∀ g, IsFrobeniusOffSet S g.1 1 → ρ g = 1) → (∀ g g', g'.1 * φ = φ * g.1 → ρ g' * a = a * ρ g) → IsWeightedBase p ρ.toMonoidHom.range a
def WeightedBaseInDimension (C : Cardinal → Prop) : Prop := ForallUnramifiedProfiniteMap fun k Ω _ _ _ _ _ F _ _ _ ρ => ∀ (p : ℕ) [Fact p.Prime] (T : Set k) (S : Finset Ω), C (Algebra.trdeg k F) → IsTranscendenceBasis ℚ ((↑) : T → k) → (∀ U : OpenSubgroup ρ.toMonoidHom.range, ∃ e, U.toSubgroup.index = p ^ e) →
  ∃ s : Ω ≃+* Ω, (∀ z ∈ S, s z = z) ∧ (∀ z ∈ T, s (algebraMap k Ω z) = algebraMap k Ω z) ∧ ∀ a, (∀ g g' : Ω ≃ₐ[F] Ω, (∀ z, g' (s z) = s (g z)) → ρ g' * a = a * ρ g) → IsWeightedBase p ρ.toMonoidHom.range a
def WeightedBaseCurveCase : Prop := WeightedBaseInDimension (· = 1)
def R0 : Prop := WeightedBaseInDimension (· = 0)
def WeightedBaseAllDimensions : Prop := WeightedBaseInDimension fun _ => True
def ForallTranscendenceBasisSetting (P : (_ _ _ _ _ _ : Prop) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (T : Set k), p ≠ 2 → #k ≤ 𝔠 → IsTranscendenceBasis ℚ ((↑) : T → k) →
  MarkedSurfaceGroups.ForallProfiniteExtension k fun Ω Q _ _ _ _ _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → P (FixingSetKeepsAction j π T) (G1 p {c | ∃ e, ∀ y, j (c y) = e * j y * e⁻¹})
    (IrreducibleOnCofinalLayers p {c | ∃ e, ∀ y, j (c y) = e * j y * e⁻¹}) (∀ e u, J2.ElementActsOnSecondHomologyBy p j a b e u → IsOfFinOrder u)
    (∀ S : Finset Ω, ∃ s : Ω ≃+* Ω, (∀ z ∈ S, s z = z) ∧ (∀ z ∈ T, s (algebraMap k Ω z) = algebraMap k Ω z) ∧ ∀ c u, ConjugatesActionBy j π s c → MapActsOnSecondHomologyBy p a b c u → ¬ IsOfFinOrder u) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π)
def FiniteGeometricInfiniteFrobenius : Prop := ForallTranscendenceBasisSetting fun r s _ f i _ => r → s → f ∧ i
def F0 : Prop := ForallTranscendenceBasisSetting fun r _ s f _ c => r → s → f → c
def ForallPadicUnitCharacter (T : ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω], ((Ω ≃ₐ[K] Ω) →ₜ* ℤ_[p]ˣ) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω] (ψ : (Ω ≃ₐ[K] Ω) →ₜ* ℤ_[p]ˣ), p ≠ 2 → #K ≤ 𝔠 → T p K Ω ψ
def OneVariableCharacterStatement : Prop := ForallPadicUnitCharacter fun _ _ K Ω _ _ _ _ _ ψ => ∀ (T : Set K), ∀ t ∈ T, AlgebraicIndependent ℚ ((↑) : T → K) → FiniteDimensional (adjoin ℚ T) K → ∀ g : Ω ≃ₐ[K] Ω,
  (∀ z, IsAlgebraic (adjoin ℚ (algebraMap K Ω '' (T \ {t}))) z → g z = z) → IsOfFinOrder (ψ g)
def FreeFieldsLinearlyDisjoint : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (T T' : Set Ω) (z : Ω), Disjoint T T' → AlgebraicIndependent k ((↑) : ↥(T ∪ T') → Ω) → IsAlgebraic (adjoin k T) z →
  z ∈ adjoin k (T ∪ {y | IsAlgebraic (adjoin k T') y}) → z ∈ adjoin k T
def CharacterFiniteOrderOverAlgebraic : Prop := ForallPadicUnitCharacter fun _ _ K Ω _ _ _ _ _ ψ => IsFiniteOverPurelyTranscendental₂ K → ∀ g : Ω ≃ₐ[K] Ω, (∀ z, IsAlgebraic ℚ z → g z = z) → IsOfFinOrder (ψ g)
def RamifiedPlaceExists : Prop := ForallPadicUnitCharacter fun p _ K Ω _ _ _ _ _ ψ => IsFiniteOverPurelyTranscendental₂ K → ∀ g, ¬ IsOfFinOrder (ψ g) → ∃ (ι : Ω →+* PadicAlgCl p) (g : Ω ≃ₐ[K] Ω), FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap _ _ c))) ∧
  (∀ y, ‖ι y‖ ≤ 1 → ‖ι (g y) - ι y‖ < 1) ∧ ¬ IsOfFinOrder (ψ g)
def SingleLayerImplications : Prop := (E0 → GeneralTorsionPointsSuffice ∧ CupProductPrimitivesExist) ∧ (E0 → CupProductPrimitivesExist → InnerDerivationScalarDeformation → LowWeightStableSpaceIsDirections) ∧ (GeneralTorsionPointsSuffice → LowWeightStableSpaceIsDirections → LargeEigenvaluesLargeMultiplier → MultiplierFiniteOnGeometricGroup) ∧ (LineHasNoCover → GenericFibreSurjective) ∧ (WK → GeometricMapExtendsByFrobenius) ∧ (CurveCaseImageFinitelyGenerated → SpecializationOfConstantField → DiscHasNoDegreePCover → GeometricMapExtendsByFrobenius → WeightedBaseCurveCase) ∧ (GeometricMapExtendsByFrobenius → R0) ∧ (GenericFibreSurjective → WeightedBaseCurveCase → R0 → WeightedBaseAllDimensions) ∧ (LargeEigenvaluesLargeMultiplier → MultiplierFiniteOnGeometricGroup → WeightedBaseAllDimensions → FiniteGeometricInfiniteFrobenius) ∧
  (WeightedBaseCurveCase → OneVariableCharacterStatement) ∧ (OneVariableCharacterStatement → FreeFieldsLinearlyDisjoint → CharacterFiniteOrderOverAlgebraic) ∧ (CharacterFiniteOrderOverAlgebraic → RamifiedPlaceExists) ∧ (InfiniteInertiaCriterion → FiniteOverTranscendentalClosure → LargeEigenvaluesLargeMultiplier → FiniteGeometricInfiniteFrobenius → RamifiedPlaceExists → SingleIrreducibleLayerTheorem) ∧ (FiniteOverTranscendentalClosure → SingleIrreducibleLayerTheorem → F0) ∧ (LargeEigenvaluesLargeMultiplier → FiniteGeometricInfiniteFrobenius → F0 → ComplexBaseSingleLayerCriterion)
end ProPGrothendieck.IR.SingleIrreducibleLayer
