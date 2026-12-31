import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedProPGroupDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.ZariskiDenseImageDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Matrix ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.C (isBasePointData EventuallyMatrixRelation)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong Fr)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
section
variable (p : ℕ) [Fact p.Prime] {E K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} (π : E → (Ω ≃ₐ[F] Ω)) (R : Subalgebra K Ω)
def HoldsOnInertiaAtPoint (P : E → Prop) : Prop := ∃ (ι : algebraicClosure K Ω →+* PadicAlgCl p) (m : Ideal (integralClosure R Ω)) (C : Finset (algebraicClosure K Ω)), m.IsMaximal ∧
  FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap _ _ c))) ∧ ∀ e, (∀ y z : integralClosure R Ω, z.1 = π e y → (z ∈ m ↔ y ∈ m)) → (∀ y ∈ C, π e y = y) →
    (∀ y z : algebraicClosure K Ω, (z : Ω) = π e y → ‖ι y‖ ≤ 1 → ‖ι z - ι y‖ < 1) → P e
end
def AllTypesMarkedCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → ForallProfiniteExtension K fun Ω Q _ _ _ F _ _ _ _ _ R j π => ∀ g n (a b : Fin g → Q) (x : Fin (n + 1) → Q), MarkSys p a b x →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (∀ e c, ∃ q, e * j (x c) * e⁻¹ ∈ (Cyc (q * x c * q⁻¹)).map j) → MarkedSurfaceGroups.MovesEnough p a b x {k | ∃ e, π e ∈ ProPGrothendieck.Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹} →
  (HoldsOnInertiaAtPoint p π R fun e => ∃ q w, MarkedGraphOfGroups.IsPadicPower₄ p (x 0) (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) w ∧ e * j (x 0) * e⁻¹ = j (q * w * q⁻¹)) → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (In x) j π
def IsCyclotomicFrameOnInertia {p : ℕ} [Fact p.Prime] {X : Fr p} {Γ E : Type} [Group Γ] [TopologicalSpace Γ] [Group E] [TopologicalSpace E] (r : Γ →* padicAbsGaloisGroup p) (B : Subgroup Γ) (In : Γ → Prop) (pr : E →* X.E) (π : E →* Γ)
    (rb : X.E →* padicAbsGaloisGroup p) (V : OpenSubgroup (padicInertiaSubgroup p)) : Prop := isBasePointData r B In ∧ Continuous pr ∧ Continuous π ∧ Continuous rb ∧ Function.Surjective pr ∧ IsOpenMap π ∧ (∀ e, rb (pr e) = r (π e)) ∧
  (∀ e, π e ∈ B → ∀ t ∈ V, r (π e) = t.1 → X.χ (pr e) = padicCyclotomicChar t.1) ∧ X.G ≤ rb.ker ∧ (∀ a, X.κ a = 1 → rb a = 1 → a = 1) ∧ (∀ q, ∃ e, pr e = X.j q ∧ π e = 1) ∧ ∀ e, In (π e) → ∃ q, X.κ (pr e) = X.κ (X.j q)
def PI : Prop := SurfaceGroupOuterActions.K.ForAllFreeProPFrames fun p _ X => ∀ (Γ E : Type) [Group Γ] [TopologicalSpace Γ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] r (B : Subgroup Γ) In (pr : E →* X.E) π rb V, IsCyclotomicFrameOnInertia r B In pr π rb V →
  (∃ (H : Subgroup (padicInertiaSubgroup p)) (s : H →* X.E), H ≤ V ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧ Continuous s ∧ ∀ t, rb (s t) = t ∧ ∃ e, pr e = s t ∧ π e ∈ B) ∧ ∀ (H : Subgroup (padicInertiaSubgroup p)) (s : H →* X.E), H ≤ V →
    IsOpen (H : Set (padicInertiaSubgroup p)) → Continuous s → (∀ t, rb (s t) = t ∧ ∃ e, pr e = s t ∧ π e ∈ B) → ∃ Θ, SurfaceGroupOuterActions.K.IsInertiaSectionWithSenOperators₂ s Θ ∧ SurfaceGroupOuterActions.K.IsRigidFamily₃ Θ ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (ρ : X.E →* Matrix n n ℚ_[p]), SurfaceGroupOuterActions.K.IsVirtuallyOuterRep ρ →
      ∀ (w : n → ℤ) (P : GL n ℂ_[p]), Θ n ρ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) → EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) fun c P P' => P' = P * diagonal fun i => c ^ w i
def ForallMarkedExtensionWithSubset (T : ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p) (E : Type) [Group E] [TopologicalSpace E], (M.Q →* E) → (E →* MulAut M.Q) → (E → padicAbsGaloisGroup p) → Set E → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p) (Γ E : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    r (B : Subgroup Γ) In (j : M.Q →* E) (π : E →* Γ) (κ : E →* MulAut M.Q) (η : E → ℤ_[p]ˣ) (V : OpenSubgroup (padicInertiaSubgroup p)), isBasePointData r B In → Continuous j → Function.Injective j → Continuous π → Function.Surjective π →
    π.ker = j.range → (∀ e q, j (κ e q) = e * j q * e⁻¹) → (∀ e, In (π e) → ∃ q, κ e = MulAut.conj q) → (∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (η e) τ) → (∀ e, π e ∈ B → ∀ t ∈ V, r (π e) = t.1 → η e = padicCyclotomicChar t.1) →
    MarkedSurfaceGroups.MovesEnough p M.a M.b M.x ((κ ·) '' {e | r (π e) = 1}) → T p M E j κ (r ∘ π) (π ⁻¹' B)
def J0 : Prop := ForallMarkedExtensionWithSubset fun p _ M _ _ _ j κ r S => NoFiniteOrbitOffMarks M.x j ∧ (M.g = 0 → HasWeightsZeroOneAlong p (κ ·) r S)
def J1 : Prop := ForallMarkedExtensionWithSubset fun p _ M _ _ _ _ κ r S => M.g = 1 → M.n = 0 → HasWeightsZeroOneAlong p (κ ·) r S
def J2 : Prop := ForallMarkedExtensionWithSubset fun p _ _ _ _ _ _ κ r S => HasWeightsZeroOneAlong p (κ ·) r S → W1 p κ r S
def ExponentCyclotomicOverPadics : Prop := ForallUnramifiedExtension fun p _ _ _ W Q _ _ _ _ _ _ _ π κ r => ∀ g n (a b : Fin g → Q) (y : Fin (n + 1) → Q) x, Function.Surjective π → ProP p Q → MarkSys p a b y → g ≤ 1 → (∀ e c, ∃ q, κ e (y c) ∈ Cyc (q * y c * q⁻¹)) →
  MarkedSurfaceGroups.MovesEnough p a b y ((κ ·) '' {e | r e = 1}) → (∀ᶠ e in 𝓝 1, e ∈ DecompositionPreimage W π x → r e ∈ padicInertiaSubgroup p → ∃ t w, MarkedGraphOfGroups.IsPadicPower₄ p (y 0) (padicCyclotomicChar (r e) : ℤ_[p]ˣ) w ∧ κ e (y 0) = t * w * t⁻¹) → MarksRaisedToCyclotomicPower p κ r y
def BaseChangeToPadics : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → ForallProfiniteExtension K fun Ω Q E _ _ F _ _ _ _ _ R j π => ∀ (κ : E →* MulAut Q) P, (∀ e q, j (κ e q) = e * j q * e⁻¹) → HoldsOnInertiaAtPoint p π R P →
  ∃ (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (W : HigherBaseExtension Z) (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E') (_ : T2Space E') (j' : Q →* E') (π' : E' →* _) (f : E' →* E) (ρ : _) (i : Ω →+* W.Ω) (x : _),
    IsUnramifiedOverBaseCovering W π' ρ j' (κ.comp f) ∧ Function.Surjective π' ∧ Continuous f ∧ f.comp j' = j ∧ (∀ e z, π' e (i z) = i (π (f e) z)) ∧ (ρ.comp π').ker.map f ≤ (ProPGrothendieck.Ge F).comap π ∧ ((ρ.comp π').ker.map f).relIndex ((ProPGrothendieck.Ge F).comap π) ≠ 0 ∧
      ∀ᶠ e in 𝓝 1, e ∈ DecompositionPreimage W π' x → ρ (π' e) ∈ padicInertiaSubgroup p → ∃ e₀, P e₀ ∧ π (e₀⁻¹ * f e) ∈ ProPGrothendieck.Ge F ∧ ∃ q, κ (e₀⁻¹ * f e) = MulAut.conj q
def NormalSubgroupDescentSubPadic : Prop := TowerLevels₃.ForAllLevelExtensions fun p _ k Q F _ _ _ _ _ _ _ _ _ _ j π κ => ∀ (L : IntermediateField F k) (N : Subgroup _) (i : Q →* N) (ρ : N →* (k ≃ₐ[L] k)) 𝓘, Function.Surjective π → N.Normal → N = L.fixingSubgroup.comap π → IsSubPadic p L →
  N.subtype.comp i = j → (∀ e y, ρ e y = π e y) → TowerLevels₃.IsStableUnderAction κ (⋃₀ 𝓘) → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 i ρ → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π
def OfJ : Prop := (PI → J0 ∧ J1) ∧ (J0 → J1 → J2 → MarkedProPFibreCriterion → MarkRaisedToCyclotomicPower → ExponentCyclotomicOverPadics) ∧ (BaseChangeToPadics → ExponentCyclotomicOverPadics → NormalSubgroupDescentSubPadic → DenseImpliesOpenScalarSplits → GenusTwoInertiaCriterion → AllTypesOverSubPadicField → AllTypesMarkedCriterion)
end ProPGrothendieck.MarkedSurfaceGroups
