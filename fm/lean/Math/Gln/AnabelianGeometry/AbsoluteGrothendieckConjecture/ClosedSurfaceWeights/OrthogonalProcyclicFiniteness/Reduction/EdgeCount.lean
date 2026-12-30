import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]
def isLocallyConstantHomZMod (G : Subgroup F) (l : F → ZMod p) : Prop :=
  IsLocallyConstant (fun x : G => l x) ∧ ∀ x ∈ G, ∀ y ∈ G, l (x * y) = l x + l y

def hasTwoIndependentHomsZMod (G : Subgroup F) : Prop :=
  ∃ l l' : F → ZMod p, isLocallyConstantHomZMod p G l ∧ isLocallyConstantHomZMod p G l' ∧
    ∀ s s' : ZMod p, (∀ x ∈ G, s * l x + s' * l' x = 0) → s = 0 ∧ s' = 0
end

def procyclicOfNoTwoHoms : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → ∀ G : Subgroup F, IsClosed (G : Set F) →
      ¬ hasTwoIndependentHomsZMod p G → ∃ x : F, G ≤ Cyc x

def countOfTwoIndependentHoms : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    orthogonalProcyclicHypotheses p g a b c → ∀ (V : Type) [TopologicalSpace V] [CompactSpace V] [T2Space V]
      [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V),
      isProfiniteTreeModP p c V o t → isReducedTree c V o t →
      (∀ i, hasTwoIndependentHomsZMod p (MulAction.stabilizer F (o (baseEdge c i))) ∧
        hasTwoIndependentHomsZMod p (MulAction.stabilizer F (t (baseEdge c i)))) → k + 2 ≤ 4 * g

theorem smul_baseEdge_of_mem_cyc {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ}
    (c : Fin k → F) (i : Fin k) (x : F) (hx : x ∈ Cyc (c i)) : x • baseEdge c i = baseEdge c i := by
  have h : (x • (QuotientGroup.mk 1 : F ⧸ Cyc (c i))) = QuotientGroup.mk 1 := by
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
    simpa using (Cyc (c i)).inv_mem hx
  show (⟨i, x • (QuotientGroup.mk 1 : F ⧸ Cyc (c i))⟩ : procyclicCosetSpace c) = ⟨i, (QuotientGroup.mk 1 : F ⧸ Cyc (c i))⟩
  rw [h]

theorem edgeCount_of_procyclic_of_independent_homs (hnpc : procyclicOfNoTwoHoms p) (hm : countOfTwoIndependentHoms p) : reducedTreeEdgeOrbitBound p := by
  intro F _ _ _ _ _ _ g a b k c H V _ _ _ _ _ _ o t ht hr
  refine hm F g a b k c H V o t ht hr ?_
  obtain ⟨-, -, heo, het, -⟩ := ht
  have key : ∀ (i : Fin k) (w : V), (∀ x ∈ Cyc (c i), x • w = w) →
      (∃ x ∉ Cyc (c i), x • w = w) → hasTwoIndependentHomsZMod p (MulAction.stabilizer F w) := by
    intro i w hw ⟨x0, hx0, hx0w⟩
    by_contra hT
    have hcl : IsClosed (MulAction.stabilizer F w : Set F) := by
      have : (MulAction.stabilizer F w : Set F) = {z : F | z • w = w} := by
        ext z; simp [MulAction.mem_stabilizer_iff]
      rw [this]
      exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
    obtain ⟨x, hx⟩ := hnpc F H.1 _ hcl hT
    have h1 : Cyc (c i) ≤ Cyc x := fun z hz => hx (MulAction.mem_stabilizer_iff.2 (hw z hz))
    exact hx0 ((H.2.2.1 i).2 x h1 (hx (MulAction.mem_stabilizer_iff.2 hx0w)))
  intro i
  refine ⟨key i _ (fun x hx => ?_) (hr i).1, key i _ (fun x hx => ?_) (hr i).2⟩
  · rw [← heo, smul_baseEdge_of_mem_cyc c i x hx]
  · rw [← het, smul_baseEdge_of_mem_cyc c i x hx]
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
