import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CyclotomicSecondHomology
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Defs

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open Filter Topology
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
section
variable (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] {n : ℕ} (x : Fin n → Q) (j : Q →* E)
def MarkInertiaGroups : Set (Set Q) := insert {1} {S | ∃ c q, S = Cyc (q * x c * q⁻¹)}
def NoFiniteProPOrbitOffMarks : Prop := ∀ y ≠ 1, y ∉ Cusp x → Tendsto (fun k : ℕ => y ^ p ^ k) atTop (𝓝 1) → ∀ U : OpenSubgroup E, ∃ e ∈ U, ∀ q, e * j y * e⁻¹ ∉ (Cyc (q * y * q⁻¹)).map j
def ActsOnMarksAsRootsOfUnity {Ω : Type} [Monoid Ω] (π : E → Ω → Ω) : Prop := ∀ e c, ∃ f y, j y = e * j (x c) * e⁻¹ ∧ ∀ (N : OpenNormalSubgroup Q) (a : ℕ), (∀ ζ, ζ ^ N.toSubgroup.index = 1 → π e ζ = ζ ^ a) → f * y * f⁻¹ * (x c ^ a)⁻¹ ∈ N
section
variable {K Ω : Type} [NormedField K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} (π : E →* (Ω ≃ₐ[F] Ω)) {R : Subalgebra K Ω} (m : Ideal (integralClosure R Ω))
def WeightOneOccursAt : Prop := ∃ (ι : algebraicClosure K Ω →+* ℂ_[p]) (ψ : Q → ℂ_[p]) (U : OpenSubgroup E), (∀ c, ‖ι c‖ = spectralNorm K _ c) ∧ Continuous ψ ∧ ψ ≠ 0 ∧ (∀ u v, ψ (u * v) = ψ u + ψ v) ∧
  ∀ e ∈ U, SurfaceActionLimitTower.StabilisesPoint m (π e) → ∀ σ : ℂ_[p] ≃+* ℂ_[p], Isometry σ → (∀ x y : algebraicClosure K Ω, (y : Ω) = π e x → ι y = σ (ι x)) →
    ∀ u v, j v = e * j u * e⁻¹ → ψ v = algebraMap ℚ_[p] ℂ_[p] ((cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) * σ (ψ u)
variable (R) in
def WeightsZeroOneWithOneOccurring : Prop := ∃ m : Ideal (integralClosure R Ω), m.IsMaximal ∧ SurfaceActionLimitTower.HasHodgeTateWeightsZeroOne p j π m ∧ WeightOneOccursAt p j π m
end
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} (π : E →* (Ω ≃ₐ[F] Ω)) {R : Subalgebra K Ω} (m : Ideal (integralClosure R Ω))
def FibreIsCurveWithInertia (P : Set ℕ) (𝓘 : Set (Set Q)) : Prop := ∃ k : IntermediateField K (algebraicClosure K Ω), FiniteDimensional K k ∧ SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p P 𝓘 fun (σ : algebraicClosure K Ω ≃ₐ[k] algebraicClosure K Ω) c =>
  ∃ e, (∀ y z : integralClosure R Ω, z.1 = π e y → (z ∈ m ↔ y ∈ m)) ∧ (∀ y, (σ y : Ω) = π e y) ∧ ∀ q, j (c q) = e * j q * e⁻¹
variable (R) in
def CyclotomicOnInertiaAtPoint {g : ℕ} (a b : Fin g → Q) : Prop := ∃ (ι : algebraicClosure K Ω →+* PadicAlgCl p) (m : Ideal (integralClosure R Ω)) (C : Finset (algebraicClosure K Ω)), m.IsMaximal ∧
  FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap _ _ c))) ∧ ∀ (e : E) (c : Q → Q), (∀ y z : integralClosure R Ω, z.1 = π e y → (z ∈ m ↔ y ∈ m)) → (∀ y ∈ C, π e y = y) →
    (∀ y z : algebraicClosure K Ω, (z : Ω) = π e y → ‖ι y‖ ≤ 1 → ‖ι z - ι y‖ < 1) → (∀ y, j (c y) = e * j y * e⁻¹) → ∀ l l' : Q →* Multiplicative ℤ_[p], Continuous l → Continuous l' →
      om p (c ∘ a) (c ∘ b) l l' = (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) * om p a b l l'
end
def ForallProfiniteExtension (K : Type) [Field K] (T : ∀ (Ω Q E : Type) [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E],
    Subalgebra K Ω → (Q →* E) → (E →* (Ω ≃ₐ[F] Ω)) → Prop) : Prop :=
  ∀ (Ω Q E : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω] (A : Finset Ω) (R : Subalgebra K Ω)
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)),
    F = IntermediateField.adjoin K A → R = Algebra.adjoin K A → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range →
    (∀ m : Ideal (integralClosure R Ω), m.IsMaximal → ∀ s : Ω ≃ₐ[F] Ω, (∀ y z : integralClosure R Ω, z.1 = s y → z - y ∈ m) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) → T Ω Q E F R j π
def ClosedProPCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K], p ≠ 2 → ForallProfiniteExtension K fun _ Q _ _ _ _ _ _ _ _ _ R j π => ∀ g (a b : Fin g → Q),
  IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π ↔ WeightsZeroOneWithOneOccurring p j π R ∧ SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j)
def ForallOpenImageExtension (T : ℕ → ℕ → Cardinal → (_ _ _ : Prop) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → ForallProfiniteExtension K fun _ Q _ _ _ F _ _ _ _ _ R j π => ∀ g (a b : Fin g → Q),
  IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → T p g (Algebra.trdeg K F) (CyclotomicOnInertiaAtPoint p j π R a b) (SurfaceActionLimitTower.HasOpenSymplecticImage₃ p j π a b) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π)
def CurveOfOpenImageAndInertia : Prop := ForallOpenImageExtension fun _ _ _ h s c => h → s → c
def ExistsConverseMarkedExample : Prop := ∀ q r d : ℕ, q.Prime → q ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ ForallOpenImageExtension fun p g t h s _ => p = q → g = r → t = d → h → ¬ s
def ForallHyperbolicProfiniteExtension (T : ℕ → ℕ → ℕ → Cardinal → (_ _ _ : Prop) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K], p ≠ 2 →
  ForallProfiniteExtension K fun _ Q _ _ _ F _ _ _ _ _ R j π => ∀ g n (a b : Fin g → Q) (x : Fin n → Q), 3 ≤ 2 * g + n → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b x → ActsOnMarksAsRootsOfUnity x j (π ·) →
    T p g n (Algebra.trdeg K F) (WeightsZeroOneWithOneOccurring p j π R) (NoFiniteProPOrbitOffMarks p x j) (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ (MarkInertiaGroups x) j π)
def ProfiniteGroupCurveLaw : Prop := ForallHyperbolicProfiniteExtension fun _ _ _ _ w f c => c ↔ w ∧ f
def ExistsProfiniteMemberAllTypes : Prop := ∀ q r k d : ℕ, q.Prime → q ≠ 2 → 3 ≤ 2 * r + k → ¬ ForallHyperbolicProfiniteExtension fun p g n t _ _ c => p = q → g = r → n = k → t = d → ¬ c
def ClosedFibresAreCurves : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K : Type) [Field K], p ≠ 2 → p ∈ P → IsSubPadic p K → ForallProfiniteExtension K fun Ω _ _ _ _ _ _ _ _ _ _ R j π => ∀ 𝓘, SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P 𝓘 j π →
  ∀ m : Ideal (integralClosure R Ω), m.IsMaximal → FibreIsCurveWithInertia p j π m P 𝓘
def WeightsNoFiniteOrbitOfCurve : Prop := ForallMarkedExtensionOverPadicField fun _ _ _ _ w f _ c => c → w ∧ f
end ProPGrothendieck.MarkedSurfaceGroups
