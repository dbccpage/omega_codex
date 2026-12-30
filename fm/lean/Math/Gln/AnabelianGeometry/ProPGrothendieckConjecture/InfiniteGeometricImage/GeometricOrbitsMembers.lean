import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeometricOrbitsStatement

namespace ProPGrothendieck.SO
open ProPGrothendieck.IR
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
def GeometricOrbitPadicMembers : Prop := ∀ (p : ℕ) [Fact p.Prime] (r d : ℕ), p ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ MarkedSurfaceGroups.ForallProfiniteExtension ℚ_[p] fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ a b : Fin r → Q, IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → SurfaceActionLimitTower.ActsCyclotomicallyOnSecondHomology p j π a b →
  Algebra.trdeg ℚ_[p] F = d → (j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0 →
    ¬ ∀ x ≠ 1, ∀ U : OpenSubgroup E, ∃ e ∈ U, π e ∈ Ge F ∧ ∀ q : Q, e * j x * e⁻¹ ∉ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure.map j
def M0M : Prop := ∃ K : Subfield ℂ, SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K ∧ ∀ (p : ℕ) [Fact p.Prime] (r d : ℕ), p ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ a b : Fin r → Q, IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
  Algebra.trdeg K F = d → (j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0 → ¬ (SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j ∧ ∃ O, IsOpenCharacteristicSubgroup O ∧ ¬ VirtuallySolubleAction.IsVirtuallySolubleOnHomology p j O)
def GeometricOrbitComplexMembers : Prop := ∀ (p : ℕ) [Fact p.Prime] (r d : ℕ), p ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ MarkedSurfaceGroups.ForallProfiniteExtension ℂ fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ a b : Fin r → Q, IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
  Algebra.trdeg ℂ F = d → (j.range ⊔ Subgroup.centralizer (j.range : Set E)).index = 0 → ¬ (SingleIrreducibleLayer.FiniteSetStabilizerKeepsAction j π ∧ SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j ∧ ∃ O, IsOpenCharacteristicSubgroup O ∧ ¬ VirtuallySolubleAction.IsVirtuallySolubleOnHomology p j O)
def GeometricOrbitMarkedMembers : Prop := ∀ (p : ℕ) [Fact p.Prime] (d : ℕ), p ≠ 2 → 1 ≤ d → ¬ MarkedSurfaceGroups.ForallProfiniteExtension ℚ_[p] fun Ω Q E _ _ F _ _ _ _ _ _ j π => ∀ 𝓘, IR.IsHyperbolicCurveGroup p {p} 𝓘 → (∀ e, ∀ x ∈ ⋃₀ 𝓘, e * j x * e⁻¹ ∈ j '' ⋃₀ 𝓘) → Algebra.trdeg ℚ_[p] F = d → 𝓘 ≠ {{1}} →
  ¬ ∀ U : OpenSubgroup Q, ∃ l : ProPLevel p (⋃₀ 𝓘), l.O.toOpenSubgroup ≤ U ∧ IR.HasInfiniteOuterImageOnLevel j π l ∧ (∀ e c, IR.InducesOnLevel j l e c → SingleIrreducibleLayer.MapActsOnSecondHomologyBy p l.Y.a l.Y.b c (cyclotomicCharacter Ω p (π e).toRingEquiv)) ∧
    ∀ x ≠ 1, ∀ V : OpenSubgroup E, ∃ e ∈ V, ∃ c, IR.InducesOnLevel j l e c ∧ ∀ q : l.Y.Q, c x ∉ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure
theorem padic_satisfies_base_condition (p : ℕ) [Fact p.Prime] : IsSubPadic p ℚ_[p] := ⟨ℚ_[p], _, inferInstance, IntermediateField.fg_of_noetherian ⊤, ⟨.id _⟩⟩
theorem geometricOrbitPadicMembers_of (h : GeometricGroupOrbits) (f : IR.IrreducibleLayersCriterion) (m : IR.IrreducibleLayersExample) : GeometricOrbitPadicMembers := fun p _ r d h1 h2 h3 H => m p r d h1 h2 h3 (by
  rintro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π a1 a2 a3 a4 a5 a6 a7 a8 g a b b1 b2 b3 rfl e s
  obtain ⟨c, i⟩ := (f p _ h1 (padic_satisfies_base_condition p) Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 g a b b1 b2 b3).1 s
  exact H Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 a b b1 b2 b3 e i ((h p _ h1 (padic_satisfies_base_condition p) Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 g a b b1 b2 b3 i).1 c))
theorem m0m_of (h : M0) (f : SingleIrreducibleLayer.SingleLayerCurveCriterion) (m : SingleIrreducibleLayer.PurelyTranscendentalExample) : M0M := m.imp fun K m => ⟨m.1, fun p _ r d h1 h2 h3 H => m.2 p r d h1 h2 h3 (by
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π a1 a2 a3 a4 a5 a6 a7 a8 a b b1 b2 e s
  obtain ⟨c, i⟩ := (f p K h1 (.inl m.1) Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 r a b b1 b2).1 s
  exact H Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 a b b1 b2 e i ((h p K h1 (.inl m.1) Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 r a b b1 b2 i).1 c))⟩
theorem geometricOrbitComplexMembers_of (h : GeometricOrbitsComplexBase) (f : SingleIrreducibleLayer.ComplexBaseSingleLayerCriterion) (m : SingleIrreducibleLayer.CurveCriterionExample) : GeometricOrbitComplexMembers := fun p _ r d h1 h2 h3 H => m p r d h1 h2 h3 (by
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π a1 a2 a3 a4 a5 a6 a7 a8 a b b1 b2 e k s
  obtain ⟨c, i⟩ := (f p ℂ h1 Cardinal.mk_complex.le Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 r a b b1 b2).1 ⟨k, s⟩
  exact H Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 a b b1 b2 e i ((h p ℂ h1 Cardinal.mk_complex.le Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 r a b b1 b2 i).1 c))
theorem geometricOrbitMarkedMembers_of (h : GeometricOrbitsForPrimeSet) (f : IK) (m : HyperbolicCurveExample) : GeometricOrbitMarkedMembers := fun p _ d h1 h3 H => m p d h1 h3 (by
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π a1 a2 a3 a4 a5 a6 a7 a8 𝓘 b1 b2 e u s
  exact H Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 𝓘 b1 b2 e u ((h p {p} _ h1 rfl (padic_satisfies_base_condition p) Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 𝓘 b1 b2).2 ((f p {p} _ h1 rfl (padic_satisfies_base_condition p) Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 𝓘 b1 b2).1 s)))
end ProPGrothendieck.SO
