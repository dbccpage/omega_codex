import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PointStabiliser
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp)
section
variable (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] {g n : ℕ} (a b : Fin g → Q) (x : Fin (n + 1) → Q) (G : Set (Q → Q))
def ClosedSurfaceCharacters : Set (Q →* Multiplicative ℤ_[p]) := {l | Continuous l ∧ ∀ c, l (x c) = 1}
def HasOpenSymplecticImage₂ : Prop := ∃ N : ℕ, ∀ v w : Fin g → Q, (∀ l ∈ ClosedSurfaceCharacters p x, ∀ m ∈ ClosedSurfaceCharacters p x, om p v w l m = om p a b l m) →
  (∀ l ∈ ClosedSurfaceCharacters p x, ∀ i, (p : ℤ_[p]) ^ N ∣ (l (v i / a i)).toAdd ∧ (p : ℤ_[p]) ^ N ∣ (l (w i / b i)).toAdd) → ∃ k ∈ G, ∀ l ∈ ClosedSurfaceCharacters p x, ∀ i, l (k (a i)) = l (v i) ∧ l (k (b i)) = l (w i)
def D1 : Prop := ∀ c c', c ≠ c' → ∃ k ∈ G, ∃ t t', (∀ l ∈ ClosedSurfaceCharacters p x, ∀ y, l (k y) = l y) ∧ k (x c) = t * x c * t⁻¹ ∧ k (x c') = t' * x c' * t'⁻¹ ∧ ∃ l ∈ ClosedSurfaceCharacters p x, l t ≠ l t'
def HasPointPushes : Prop := ∀ i ≠ .last n, ∃ k ∈ G, ∃ (t : Fin (n + 1) → Q) (s : ℤ_[p]), s ≠ 0 ∧ ∀ c, k (x c) = t c * x c * (t c)⁻¹ ∧ ∀ l : Q →* Multiplicative ℤ_[p], Continuous l →
  (l (t c)).toAdd = if c = i then s * (l (x (.last n))).toAdd else if c = .last n then s * (l (x i)).toAdd else 0
def MovesEnough : Prop := g = 0 ∧ 3 ≤ n ∧ HasPointPushes p x G ∨ 1 ≤ g ∧ HasOpenSymplecticImage₂ p a b x G ∧ D1 p x G
def NoFiniteOrbitOffMarks (j : Q →* E) : Prop := ∀ y, MaxCyc y → y ∉ Cusp x → ∀ U : OpenSubgroup E, ∃ e ∈ U, ∀ q, e * j y * e⁻¹ ∉ (Cyc (q * y * q⁻¹)).map j
def In : Set (Set Q) := insert {1} {S | ∃ c q, S = Cyc (q * x c * q⁻¹)}
end
def ForallMarkedProPExtension (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (T : ∀ (Ω Q E : Type) [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω) [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E],
    Subalgebra K Ω → (Q →* E) → (E →* (Ω ≃ₐ[F] Ω)) → ℕ → ℕ → Cardinal → (_ _ _ : Prop) → Prop) : Prop :=
  ∀ (Ω Q E : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω] (A : Finset Ω) (R : Subalgebra K Ω)
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (g n : ℕ) (a b : Fin g → Q) (x : Fin (n + 1) → Q) (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) (u : Fin (n + 1) → Multiplicative ℤ_[p] →* Q),
    F = IntermediateField.adjoin K A → R = Algebra.adjoin K A → MarkSys p a b x → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Continuous j → Function.Injective j → Continuous π →
    Function.Surjective π → π.ker = j.range →
    (∀ m : Ideal (integralClosure R Ω), m.IsMaximal → ∀ s : Ω ≃ₐ[F] Ω, (∀ y z : integralClosure R Ω, z.1 = s y → z - y ∈ m) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) →
    (∀ c, Continuous (u c) ∧ u c (.ofAdd 1) = x c ∧ ∀ e, ∃ q, e * j (x c) * e⁻¹ = j (q * u c (.ofAdd (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ)) * q⁻¹)) →
    T Ω Q E F R j π g n (Algebra.trdeg K F) (NoFiniteOrbitOffMarks x j) (MovesEnough p a b x {k | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹}) (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (In x) j π)
def ForallMarkedExtensionOverPadicField (T : ℕ → ℕ → ℕ → Cardinal → (_ _ _ _ : Prop) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K], p ≠ 2 →
  ForallMarkedProPExtension p K fun Ω _ _ _ _ _ _ _ _ _ R j π g n d f s c => T p g n d (∃ m : Ideal (integralClosure R Ω), m.IsMaximal ∧ SurfaceActionLimitTower.HasHodgeTateWeightsZeroOne p j π m) f s c
def CurveOfWeightsNoFiniteOrbit : Prop := ForallMarkedExtensionOverPadicField fun _ _ _ _ w f _ c => w → f → c
def MotionGivesWeightsNoFiniteOrbit : Prop := ForallMarkedExtensionOverPadicField fun _ _ _ _ w f s _ => s → w ∧ f
def AllTypesOverSubPadicField : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K → ForallMarkedProPExtension p K fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s c => s → c
def ExistsMemberOneMark : Prop := ∀ q r d : ℕ, q.Prime → q ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ ForallMarkedExtensionOverPadicField fun p g n t w f _ _ => p = q → g = r → n = 0 → t = d → w → ¬ f
def ExistsMemberAllMovingTypes : Prop := ∀ (p : ℕ) [Fact p.Prime] (r k d : ℕ), p ≠ 2 → (r = 0 → 3 ≤ k) → 1 ≤ d → ¬ ForallMarkedProPExtension p ℚ_[p] fun _ _ _ _ _ _ _ _ _ _ _ _ _ g n t _ s _ => g = r → n = k → t = d → ¬ s
end ProPGrothendieck.MarkedSurfaceGroups
