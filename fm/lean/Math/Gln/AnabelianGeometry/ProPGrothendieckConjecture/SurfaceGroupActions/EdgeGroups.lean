import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Defs

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
section
variable (p : ℕ) [Fact p.Prime] {Q E F Ω : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] [Field F] [Field Ω] [Algebra F Ω]
  (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω))
def EdgeGroupConjugates {k : ℕ} (G : CuspidalGraphOfGroups Q k 0) (v : Fin (G.r + 1)) : Set (Set (G.D v)) := insert {1} {H | ∃ b, G.vx b = v ∧ ∃ d ∈ G.D v, H = Subtype.val ⁻¹' Cyc (d * G.y b * d⁻¹)}
def IsHyperbolicVertexNormaliser (D : Subgroup Q) (𝓘 : Set (Set D)) : Prop := ∃ (L : IntermediateField F Ω) (i : D →* Subgroup.normalizer (D.map j : Set E)) (ρ : Subgroup.normalizer (D.map j : Set E) →* (Ω ≃ₐ[L] Ω)),
  FiniteDimensional F L ∧ (∀ d, (i d : E) = j d) ∧ (∀ e y, ρ e y = π e y) ∧ IsHyperbolicCurveArithmeticGroup p {p} 𝓘 i ρ
def IsMarkedGraphGroupAction (g : ℕ) : Prop := ∃ (k : ℕ) (G : CuspidalGraphOfGroups Q k 0), 0 < k ∧ G.Good p Fin.elim0 g ∧
  (∀ z, MaxCyc z → ((∃ U : OpenSubgroup E, ∀ e ∈ U, ∃ q, e * j z * e⁻¹ ∈ (Cyc (q * z * q⁻¹)).map j) ↔ ∃ i, ConjCyc (G.c i) z)) ∧
  (∀ (e : E) (c : Q ≃* Q), (∀ q, j (c q) = e * j q * e⁻¹) → ∃ I, G.NatBy p G c (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) I) ∧ ∀ v, IsHyperbolicVertexNormaliser p j π (G.D v) (EdgeGroupConjugates G v)
end
def ForAllWeightCriterionSettings (T : ℕ → ℕ → (_ _ _ _ : Prop) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) D
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (g : ℕ) (a b : Fin g → Q) (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)),
    p ≠ 2 → Cv F D → IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range →
    (∀ U, LiesOverPointOutsideDivisor D U → ∀ s : Ω ≃ₐ[F] Ω, (∀ y ∈ U, U.valuation (s y - y) < 1) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) →
    T p g (ActsOnSecondHomologyByCharacter p j π a b ∧ ∃ V, LiesOverPointOutsideDivisor D V ∧ IsHodgeTateWeightsZeroOne p j π V) (HasNoFiniteCyclicOrbit j) (IsCompleteCurveGroup₂ p π) (IsMarkedGraphGroupAction p j π g)
def CurveOrGraphOfCurves : Prop := ForAllWeightCriterionSettings fun _ _ w n c d => w → (n ∧ c) ∨ (¬ n ∧ d)
def MarkedGraphExamples : Prop := ∀ q r : ℕ, q.Prime → q ≠ 2 → 2 ≤ r → ¬ ForAllWeightCriterionSettings fun p g w n _ _ => p = q → g = r → w → n
end ProPGrothendieck.SurfaceActionLimitTower
