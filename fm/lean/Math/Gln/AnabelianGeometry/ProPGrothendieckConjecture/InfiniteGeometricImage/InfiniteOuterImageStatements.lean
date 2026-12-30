import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TreeOrbitStatements

noncomputable section
namespace ProPGrothendieck.SO.M
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.U (PairingVanishesOn)
def InfiniteOuterImageStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K → MarkedSurfaceGroups.ForallProfiniteExtension K fun Ω Q E _ _ F _ _ _ _ _ _ j π => ∀ g n (a b : Fin g → Q) (x : Fin (n + 1) → Q) (u : Fin (n + 1) → Multiplicative ℤ_[p] →* Q),
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkSys p a b x → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
  (∀ c, Continuous (u c) ∧ u c (.ofAdd 1) = x c ∧ ∀ e, ∃ q, e * j (x c) * e⁻¹ = j (q * u c (.ofAdd (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ)) * q⁻¹)) →
  (j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0 → (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (MarkedSurfaceGroups.In x) j π ↔ MarkedSurfaceGroups.NoFiniteOrbitOffMarks x j)
def A1 : Prop := ForallMarkedCurves fun p _ M => ∃ N : OpenNormalSubgroup M.Q, ∀ l : MarkedLevel M, l.O ≤ N → ∀ k τ d, M.RaisesMarksToPower k 1 τ → (∀ y, y⁻¹ * k y ∈ l.O) → l.In k (MulAut.conj d) → ∀ f : M.Q → ℤ_[p], IsZeroExtendedHom l.O.toSubgroup f → f ∘ k = f
def A2 : Prop := ForallMarkedCurves fun _ _ M => ∃ (O : OpenNormalSubgroup M.Q) (a b : M.Q), ¬ PairingVanishesOn (O.toSubgroup.comap M.r) (M.i a) (M.i b)
def A3 : Prop := ForallMarkedCurves fun p _ M => ∀ (E Γ : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ]
  (j : M.Q →* E) (κ : E →* MulAut M.Q) (π : E →* Γ), Continuous j → Function.Injective j → Continuous π → π.ker = j.range → (∀ e q, j (κ e q) = e * j q * e⁻¹) → (∀ e, ∃ τ, M.RaisesMarksToPower (κ e) 1 τ) →
  (∀ N : OpenNormalSubgroup M.Q, ∃ O ≤ N, ∀ᶠ e in nhds 1, ∀ f : M.Q → ℤ_[p], IsZeroExtendedHom O.toSubgroup f → f ∘ κ e = f) → MulAut.conj.range.relIndex κ.range ≠ 0
def OfA : Prop := (U.V1 → A2 → A3) ∧ (MarkedPointsCurveCriterion → ExistsDeepLevels₂ → A1 → A3 → InfiniteOuterImageStatement)
end ProPGrothendieck.SO.M
