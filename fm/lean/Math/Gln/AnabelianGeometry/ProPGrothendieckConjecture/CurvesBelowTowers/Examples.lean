import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Example

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField Cardinal
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
def CurvesBelowTowersStatements.SurfaceTowerExample : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ g, 2 ≤ g → IsSubPadic p ℚ ∧ IsSubPadic p ℚ_[p] ∧ ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q)
  (_ : IsTopologicalGroup Q) (_ : CompactSpace Q) (_ : T2Space Q) (_ : TotallyDisconnectedSpace Q) (a b : Fin g → (⊤ : Subgroup Q))
  (T : BranchedGaloisCover (Qb p) Q), IsOddProPSurfaceGroup p a b ∧ T.IsFreeOnPlacesWithGenus g ∧ T.Ext (RingHom.id _) T (RingHom.id _) ∧
    FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : ℚ_[p] => RingHom.id _ (algebraMap ℚ_[p] (Qb p) c))) ∧
    T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (fun u κ => ActsOnSecondHomologyBy p a b κ u) ∧ T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p) ∧ T.Mvd p a b (RingHom.id _)
def CurvesBelowTowersStatements.SurfaceQuotientExample : Prop := ∀ q g₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ g₀ → ¬ ForallSurfaceQuotients fun p _ K Ω _ _ _ _ L _ _ g _ _ h => p = q → g = g₀ →
  ∀ [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)],
    Nonempty (algebraicClosure K Ω →+* Qb p) → ∀ T e, ¬ ProPGrothendieck.Rep L h T e
theorem tower_example_of_stable_of_inertia (hS : CurvesBelowTowersStatements.AllSurfaceTowerSolutionStable) (hI : CurvesBelowTowersStatements.AllPadicInertiaDescription) : CurvesBelowTowersStatements.SurfaceTowerExample := by
  classical
  intro p _ hp g hg
  have h0 : (⊤ : IntermediateField ℚ_[p] ℚ_[p]).FG := ⟨∅, Subsingleton.elim _ _⟩
  obtain ⟨Q, _, _, _, _, _, _, a, b, T, h1, h2, h3, h4, h5⟩ := mem_of p (hS p) (hI p) hp g hg
  refine ⟨⟨_, _, _, h0, ⟨algebraMap _ _⟩⟩, ⟨_, _, _, h0, ⟨RingHom.id _⟩⟩, Q, _, _, inferInstance, inferInstance, inferInstance,
    inferInstance, a, b, T, h1, h2, ⟨fun _ => rfl, fun _ _ => rfl, eq_top_iff.2 fun z _ => subset_adjoin _ _ ⟨z, rfl⟩⟩, ?_, fun B B' => ?_, h4, h5⟩
  · rw [adjoin_eq_bot_iff.2 (by rintro _ ⟨c, rfl⟩; exact ⟨c, rfl⟩)]
    infer_instance
  · obtain ⟨-, B0, h6⟩ := hS p Q g a b h1 T ⊤ h3
    obtain ⟨c, hc⟩ := h4 (B ∪ B0) B'
    refine ⟨c, fun σ hσ => ?_⟩
    obtain ⟨τ, τ', κ, u, v, -⟩ := hc σ hσ
    exact ⟨τ, τ', κ, ⟨u.1, u.2.1, fun z hz => u.2.2 z (Finset.mem_union_left _ hz)⟩, v,
      (h6 σ τ κ ⟨u.1, u.2.1, fun z hz => u.2.2 z (Finset.mem_union_right _ hz)⟩).2⟩
theorem example_of_surface_quotient_comparison (im : SurfaceQuotientExamples) (h1 : SurfaceQuotientTowerComparison) : CurvesBelowTowersStatements.SurfaceQuotientExample := fun q g₀ hq h2 hg H =>
  im q g₀ hq h2 hg fun p _ K Ω Q _ _ _ _ _ L C _ _ _ _ g a b h o c s t e1 e2 _ => by
    have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
    have : IsAlgClosure K (algebraicClosure K Ω) := algebraicClosure.isAlgClosure K Ω
    have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
    obtain ⟨T, e, hT⟩ := (h1 p K Ω Q L C g a b h o c s t).1
    obtain ⟨φ, -⟩ := emb_ext (E := K) (algebraMap ℚ K).injective (algebraMap ℚ (Qb p)) (algebraMap ℚ _).injective
    obtain ⟨ψ, -⟩ := emb_ext (E := algebraicClosure K Ω) (algebraMap K _).injective φ φ.injective
    exact (H p K Ω Q L C g a b h o c s t e1 e2 ⟨ψ⟩ T e hT).elim
end ProPGrothendieck
