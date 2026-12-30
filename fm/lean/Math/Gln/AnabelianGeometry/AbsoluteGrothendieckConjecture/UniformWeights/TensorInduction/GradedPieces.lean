import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.Filtration

namespace AbsoluteGrothendieck.UniformWeights.TensorInduction₃
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod p) M] {U : Subgroup G} {F : normalisedCyclicCharacter p G U}
  {ρ : Representation (ZMod p) G M} {P : Finset (ZMod p) → Module.End (ZMod p) M}
variable (hP : isGradedProjectorFamily F ρ P)
include hP

def filtrationRep (j : ℕ) : Representation (ZMod p) G (factorFiltration P j) :=
  stableSubmoduleRep ρ (factorFiltration P j) (fun g m hm => action_mem_factorFiltration hP j g m hm)

omit hP in
def nextFiltrationStep (P : Finset (ZMod p) → Module.End (ZMod p) M) (j : ℕ) : Submodule (ZMod p) (factorFiltration P j) :=
  (factorFiltration P (j + 1)).comap (factorFiltration P j).subtype

theorem filtrationRep_mem_Ns (j : ℕ) (g : G) (m : factorFiltration P j) (hm : m ∈ nextFiltrationStep P j) : filtrationRep hP j g m ∈ nextFiltrationStep P j :=
  action_mem_factorFiltration hP (j + 1) g m hm

def filtrationGradedRep (j : ℕ) : Representation (ZMod p) G (factorFiltration P j ⧸ nextFiltrationStep P j) :=
  stableQuotientRep (filtrationRep hP j) (nextFiltrationStep P j) (filtrationRep_mem_Ns hP j)

def gradedPieceProjector (j : ℕ) (S : Finset (ZMod p)) : Module.End (ZMod p) (factorFiltration P j ⧸ nextFiltrationStep P j) :=
  (nextFiltrationStep P j).mapQ (nextFiltrationStep P j) ((P S).restrict (fun m hm => projector_mem_factorFiltration hP j S m hm))
    (fun m hm => projector_mem_factorFiltration hP (j + 1) S m hm)

omit hP in
theorem nextFiltrationStep_mkQ_eq_iff (j : ℕ) (a b : factorFiltration P j) :
    (nextFiltrationStep P j).mkQ a = (nextFiltrationStep P j).mkQ b ↔ (a : M) - b ∈ factorFiltration P (j + 1) := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  rfl

theorem hasE_q (j : ℕ) (hj0 : 0 < j) (hjp : j < p) : IdIsNormOfEndomorphism p U F.x (filtrationGradedRep hP j) := by
  apply hasE_of F (filtrationGradedRep hP j) j hj0 hjp (gradedPieceProjector hP j)
  · intro g S hS
    apply LinearMap.ext; intro m
    induction m using Submodule.Quotient.induction_on with
    | H m =>
      change (nextFiltrationStep P j).mkQ _ = (nextFiltrationStep P j).mkQ _
      rw [nextFiltrationStep_mkQ_eq_iff]
      exact tensorInduction_key1 hP j g S hS m m.2
  · apply LinearMap.ext; intro m
    induction m using Submodule.Quotient.induction_on with
    | H m =>
      rw [LinearMap.sum_apply, Module.End.one_apply]
      change ∑ S ∈ Finset.powersetCard j Finset.univ, (nextFiltrationStep P j).mkQ _ = (nextFiltrationStep P j).mkQ m
      rw [← map_sum, nextFiltrationStep_mkQ_eq_iff, Submodule.coe_sum]
      exact tensorInduction_key2 hP j m m.2

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem smooth_filtrationRep (hs : HasOpenStabilizers p ρ) (j : ℕ) : HasOpenStabilizers p (filtrationRep hP j) := smooth_subrepresentation _ _ _ hs

theorem smooth_gradedPieceRep (hs : HasOpenStabilizers p ρ) (j : ℕ) : HasOpenStabilizers p (filtrationGradedRep hP j) := smooth_quotientRepresentation _ _ _ (smooth_filtrationRep hP hs j)

theorem filtrationRep_mem_thick_class (hs : HasOpenStabilizers p ρ) (T : ModuleClass p G) (hT : Thick p U F.x T) (h1 : T (factorFiltration P 1) (filtrationRep hP 1)) :
    ∀ j, 1 ≤ j → j ≤ p → T (factorFiltration P j) (filtrationRep hP j) := by
  intro j hj1 hjp
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; exact h1
    have hTj := ih hpos (by omega)
    have hE := hT.1 _ (filtrationGradedRep hP j) (smooth_gradedPieceRep hP hs j) (hasE_q hP j hpos (by omega))
    refine ((hT.2 _ _ _ (filtrationRep hP (j + 1)) (filtrationRep hP j) (filtrationGradedRep hP j)
      (Submodule.inclusion (factorFiltration_succ_le j)) (nextFiltrationStep P j).mkQ (smooth_filtrationRep hP hs _) (smooth_filtrationRep hP hs _)
      (smooth_gradedPieceRep hP hs _) (Submodule.inclusion_injective _) (Submodule.mkQ_surjective _) ?_ ?_ ?_).2.2
      hTj hE)
    · intro y
      constructor
      · intro hy
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
        exact ⟨⟨y, hy⟩, rfl⟩
      · rintro ⟨z, rfl⟩
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact z.2
    · intro y m; rfl
    · intro y m; rfl

end
end AbsoluteGrothendieck.UniformWeights.TensorInduction₃
