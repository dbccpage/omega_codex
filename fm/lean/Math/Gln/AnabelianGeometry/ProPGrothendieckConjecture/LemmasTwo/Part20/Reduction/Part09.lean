import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.IR ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] {k : ℕ} (G : CuspidalGraphOfGroups Q k 0) (α : E →* MulAut Q) (P : Set (E × padicAbsGaloisGroup p)) {F : ClosedCurveField p} (W : CurveWithCusps F) (h : F.Au → Q)
variable {O : Subgroup Q} (l : O →* Multiplicative ℤ_[p]) (m : ℕ)
def AllTailsMovedAsDeckMaps (e : E) (S : Set ℤ_[p]) : Prop := ∃ (r c : ℕ) (g : _) (q : O) (χ : F.Au → ZMod (p ^ m * p)) (v : Fin r → SheetVertexData F), W.RankCuspCondition r c ∧ ActsUpToConjugation α P W h g e q ∧ F.res g ∈ padicInertiaSubgroup p ∧ (∃ o ∈ W.J, χ o = 1) ∧ (∃ t, Transcendental (Qb p) t ∧ W.J ≤ F.PointwiseFixingSubgroup {t} ∧ g t = t) ∧
  (∀ s ∈ W.J, ∀ (y : O) (a : ℤ), y = h s → (χ s = a ↔ (p : ℤ_[p]) ^ (m + 1) ∣ (l y).toAdd - a)) ∧ ∀ i, IsArtinSchreierVertex W (v i) χ ∧ (∀ j, ∀ s ∈ W.J, ∀ V ∈ (v i).P, s • V ∈ (v j).P → i = j) ∧
    ∃ u ∈ W.J, (v i).ShiftsReductionBy (u⁻¹ * g) 0 ∧ ∀ y : O, y = h u → (l (q⁻¹ * y)).toAdd ∈ S
def Tm (D : Subgroup Q) (b : ℕ) : Prop := ∃ (s : E) (S S' : Set ℤ_[p]), (∃ c ∈ HomologyTrivialStabilizer₂ p {⇑(α s)} O, ∀ y, (c y).1 = α s y) ∧ (∀ x ∈ S, ∀ x' ∈ S', ¬ (p : ℤ_[p]) ^ (m + 1) ∣ b * (x - x')) ∧
  ∀ A T, A = D ∧ T = S ∨ A ∈ OtherVertexGroups G O D ∧ T = S' → ∃ (F : ClosedCurveField p) (W : CurveWithCusps F) (h : _), IsProPGroupOfCurve G α P W h A ∧ AllTailsMovedAsDeckMaps α P W h l m s T
end
def AllTailsOnBall : Prop := ForallTailData fun p _ Y _ _ _ _ G α P _ => ∀ (N : OpenSubgroup Y.Q) v, ∃ O ≤ N, ∃ (l₀ : O.toSubgroup →* Multiplicative ℤ_[p]) (n : ℕ), Continuous l₀ ∧ ∀ l : O.toSubgroup →* Multiplicative ℤ_[p], Continuous l →
  (∀ y, (p : ℤ_[p]) ^ n ∣ (l y).toAdd - (l₀ y).toAdd) → (∀ i g (y : O.toSubgroup), g * y.1 * g⁻¹ ∈ Cyc (G.c i) → l y = 1 → y = 1) ∧ ∀ b ≠ 0, ∀ᶠ m in atTop, Tm G α P l m (O.toSubgroup ⊓ G.D v) b
def AllTailsAndMotivesGiveMember : Prop := ForallTailData fun p _ Y _ _ _ _ G α P x => x → ∀ (O : OpenSubgroup Y.Q) (l : O.toSubgroup →* Multiplicative ℤ_[p]), ∀ D ∈ LayerVertexGroups G O.toSubgroup, Continuous l → (∀ i g (y : O.toSubgroup), g * y.1 * g⁻¹ ∈ Cyc (G.c i) → l y = 1 → y = 1) →
  ∀ᶠ m in atTop, ∀ b (θ : ℂ_[p]) ψ, IsPrimitiveRoot θ (p ^ (m + 1)) → (∀ y, ψ y = θ ^ (l y).toAdd.appr (m + 1)) → Tm G α P l m D b → ProjectorCommutes G D α ψ b
theorem localReduction_graphOfCurvesImplications' (tv : CurveAtEachPlace.AllTailsOnBall) (se : CurveAtEachPlace.AllTailsAndMotivesGiveMember) : MembersOnDeepLayers := fun p _ Y k G a b c K Ω E _ _ _ _ _ _ _ _ X ι α d e f x g N v => by
  obtain ⟨O, o, l₀, n, c₀, H⟩ := tv p Y k G a b c K Ω E X ι α d e f g N v
  refine ⟨O, o, l₀, n, c₀, fun l u w => ⟨(H l u w).1, fun r t => ?_⟩⟩
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [(H l u w).2 r t, se p Y k G a b c K Ω E X ι α d e f g x O l (O.toSubgroup ⊓ G.D v) ⟨v, 1, congrArg _ (by ext; simp)⟩ u (H l u w).1] with m y z θ ψ i j using z r θ ψ i j y
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
