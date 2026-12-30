import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.EdgeMatching.TreeRelations

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.EdgeMatching
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open AbsoluteGrothendieck.ProfiniteNodalTheorem AbsoluteGrothendieck.ProfiniteNodalTheorem.TreeMatching AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalHomomorphismCount
noncomputable section

section
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {g m : ℕ}

theorem gens_iff_castSucc_of_last_eq_one (α β : Fin g → D) {z : Fin (m + 1) → D} (h : z (Fin.last m) = 1) :
    Gens α β z ↔ Gens α β fun j : Fin m => z j.castSucc := by
  have h1 : rel α β z = rel α β fun j : Fin m => z j.castSucc := by
    unfold rel
    rw [List.ofFn_succ' z, List.prod_concat, h, mul_one]
  have h2 : Subgroup.closure (Set.range α ∪ Set.range β ∪ Set.range z) =
      Subgroup.closure (Set.range α ∪ Set.range β ∪ Set.range fun j : Fin m => z j.castSucc) := by
    refine le_antisymm ((Subgroup.closure_le _).2 ?_) (Subgroup.closure_mono ?_)
    · rintro x (hx | ⟨j, rfl⟩)
      · exact Subgroup.subset_closure (Or.inl hx)
      · induction j using Fin.lastCases with
        | last => rw [h]; exact one_mem _
        | cast j => exact Subgroup.subset_closure (Or.inr ⟨j, rfl⟩)
    · rintro x (hx | ⟨j, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨_, rfl⟩
  unfold Gens
  rw [h1, h2]

theorem sys_snoc_one {y : Fin m → D} {Y : Fin (m + 1) → D} (h1 : Y (Fin.last m) = 1)
    (h2 : ∀ j : Fin m, Y j.castSucc = y j) (h : Sys g y) : Sys g Y := by
  obtain ⟨α, β, z, z1, z2⟩ := h
  refine ⟨α, β, Fin.snoc (α := fun _ => D) z 1, (gens_iff_castSucc_of_last_eq_one α β (Fin.snoc_last _ _)).2 ?_, fun j => ?_⟩
  · simpa only [Fin.snoc_castSucc] using z1
  · induction j using Fin.lastCases with
    | last => exact ⟨1, by rw [h1, Fin.snoc_last, mul_one, mul_inv_cancel]⟩
    | cast j => rw [h2, Fin.snoc_castSucc]; exact z2 j

theorem cyc_castSucc_eq_of_cyc_eq {Y Z : Fin (m + 1) → D} (h : Cyc Y = Cyc Z) :
    Cyc (fun j : Fin m => Y j.castSucc) = Cyc fun j : Fin m => Z j.castSucc :=
  procyclic_map_eq_of_eq (MonoidHom.pi fun j : Fin m => Pi.evalMonoidHom (fun _ : Fin (m + 1) => D) j.castSucc)
    (continuous_pi fun j => continuous_apply j.castSucc) h

theorem eq_one_of_mem_cyc_one [T2Space D] {x : D} (h : x ∈ Cyc (1 : D)) : x = 1 :=
  procyclic_le_of_isClosed (K := ⊥) (by rw [Subgroup.coe_bot]; exact isClosed_singleton) (one_mem _) h
end

variable {k : ℕ}
def leglessFlagInclusion (n : ℕ) : GraphFlag k 0 → GraphFlag k n
  | Sum.inl a => Sum.inl a
  | Sum.inr j => j.elim0

variable (S : Sk k 0)
def vertexOfFlagWithLegs : GraphFlag k (S.r + 1) → Fin (S.r + 1)
  | Sum.inl a => S.vx (Sum.inl a)
  | Sum.inr v => v

theorem trivialLegs_vertex_eq_vx (b : GraphFlag k 0) : vertexOfFlagWithLegs S (leglessFlagInclusion _ b) = S.vx b := by
  rcases b with a | j
  · rfl
  · exact j.elim0

def flagsAtVertexOptionEquiv (v : Fin (S.r + 1)) :
    Option {b : GraphFlag k 0 // S.vx b = v} ≃ {b : GraphFlag k (S.r + 1) // vertexOfFlagWithLegs S b = v} where
  toFun
    | none => ⟨Sum.inr v, rfl⟩
    | some b => ⟨leglessFlagInclusion _ b.1, (trivialLegs_vertex_eq_vx S b.1).trans b.2⟩
  invFun
    | ⟨Sum.inl a, h⟩ => some ⟨Sum.inl a, h⟩
    | ⟨Sum.inr _, _⟩ => none
  left_inv := by
    rintro (_ | ⟨a | j, h⟩)
    · rfl
    · rfl
    · exact j.elim0
  right_inv := by
    rintro ⟨a | j, h⟩
    · rfl
    · exact Subtype.ext (congrArg Sum.inr (show v = j from h.symm))

abbrev shapeWithTrivialLegs : Sk k (S.r + 1) :=
  ⟨S.r, vertexOfFlagWithLegs S, S.gv, fun v => S.nv v + 1,
    fun v => finSuccEquivLast.trans ((Equiv.optionCongr (S.ev v)).trans (flagsAtVertexOptionEquiv S v))⟩

theorem shapeWithTrivialLegs_ev_last (v : Fin (S.r + 1)) : ((shapeWithTrivialLegs S).ev v (Fin.last (S.nv v))).1 = Sum.inr v := by
  simp only [Equiv.trans_apply, finSuccEquivLast_last]
  rfl

theorem trivialLegs_ev_castSucc (v : Fin (S.r + 1)) (j : Fin (S.nv v)) : ((shapeWithTrivialLegs S).ev v j.castSucc).1 = leglessFlagInclusion _ (S.ev v j).1 := by
  simp only [Equiv.trans_apply, finSuccEquivLast_castSucc]
  rfl

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.EdgeMatching
