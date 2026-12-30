import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Defs
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismGroups.PointwiseTopology

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B Polynomial

variable {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))

theorem continuous_galois_apply_discrete (c : HE.Cl K) :
    @Continuous (HE.GK K) (HE.Cl K) _ ⊥ (fun g => g c) := by
  let : TopologicalSpace (HE.Cl K) := ⊥
  have : DiscreteTopology (HE.Cl K) := ⟨rfl⟩
  refine continuous_discrete_rng.2 fun d => isOpen_iff_forall_mem_open.2 fun g0 hg0 => ?_
  have : FiniteDimensional K (IntermediateField.adjoin K {c}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic c).isIntegral
  let H := (IntermediateField.adjoin K {c}).fixingSubgroup
  have hH : IsOpen (H : Set (HE.GK K)) := IntermediateField.fixingSubgroup_isOpen _
  refine ⟨(fun h => g0 * h) '' (H : Set (HE.GK K)), ?_, isOpenMap_mul_left g0 _ hH,
    ⟨1, H.one_mem, mul_one g0⟩⟩
  rintro _ ⟨h, hh, rfl⟩
  have hc : h c = c :=
    (mem_fixingSubgroup_iff _).mp hh c (IntermediateField.mem_adjoin_simple_self K c)
  show g0 (h c) = d
  rw [hc]
  exact hg0

theorem isClosed_range_ringAutPairInvEmbedding :
    @IsClosed _ (@instTopologicalSpaceProd _ _ _ (@instTopologicalSpaceProd _ _
      (@Pi.topologicalSpace (MarkedLineTower l a) (fun _ => MarkedLineTower l a) (fun _ => ⊥))
      (@Pi.topologicalSpace (MarkedLineTower l a) (fun _ => MarkedLineTower l a) (fun _ => ⊥))))
      (Set.range (ringAutPairInvEmbedding (TowerAutPairSubgroup l a))) := by
  let : TopologicalSpace (MarkedLineTower l a) := ⊥
  have : DiscreteTopology (MarkedLineTower l a) := ⟨rfl⟩
  let : TopologicalSpace (HE.Cl K) := ⊥
  have : DiscreteTopology (HE.Cl K) := ⟨rfl⟩
  have hR : Set.range (ringAutPairInvEmbedding (TowerAutPairSubgroup l a)) =
      {p : HE.GK K × (MarkedLineTower l a → MarkedLineTower l a) × (MarkedLineTower l a → MarkedLineTower l a) | (∀ z, p.2.1 (p.2.2 z) = z) ∧
        (∀ z, p.2.2 (p.2.1 z) = z) ∧ (∀ q : MarkedLineTower l a × MarkedLineTower l a, p.2.1 (q.1 * q.2) = p.2.1 q.1 * p.2.1 q.2) ∧
        (∀ q : MarkedLineTower l a × MarkedLineTower l a, p.2.1 (q.1 + q.2) = p.2.1 q.1 + p.2.1 q.2) ∧
        (∀ _ : Unit, p.2.1 (tM l a) = tM l a) ∧
        ∀ c, p.2.1 (cM l a c) = cM l a (p.1 c)} := by
    ext p
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨fun z => e.1.2.apply_symm_apply z, fun z => e.1.2.symm_apply_apply z,
        fun q => map_mul e.1.2 _ _, fun q => map_add e.1.2 _ _, fun _ => e.2.1, e.2.2⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      let f : RingAut (MarkedLineTower l a) :=
        { toFun := p.2.1, invFun := p.2.2, left_inv := h2, right_inv := h1,
          map_mul' := fun a b => h3 (a, b), map_add' := fun a b => h4 (a, b) }
      exact ⟨⟨(p.1, f), h5 (), h6⟩, rfl⟩
  rw [hR]
  have hq : ∀ {ι : Type} {f g : ι → HE.GK K × (MarkedLineTower l a → MarkedLineTower l a) × (MarkedLineTower l a → MarkedLineTower l a) → MarkedLineTower l a},
      (∀ i, Continuous (f i)) → (∀ i, Continuous (g i)) → IsClosed {p | ∀ i, f i p = g i p} := by
    intro ι f g hf hg
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (hf i) (hg i)
  have e1 : ∀ w, Continuous fun p : HE.GK K × (MarkedLineTower l a → MarkedLineTower l a) × (MarkedLineTower l a → MarkedLineTower l a) => p.2.1 w :=
    fun w => (continuous_apply w).comp (continuous_fst.comp continuous_snd)
  have e2 : ∀ w, Continuous fun p : HE.GK K × (MarkedLineTower l a → MarkedLineTower l a) × (MarkedLineTower l a → MarkedLineTower l a) => p.2.2 w :=
    fun w => (continuous_apply w).comp (continuous_snd.comp continuous_snd)
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ ?_))))
  · exact hq (fun z => continuous_apply_comp_of_discrete (F := fun p y => p.2.1 y) e1 (e2 z)) fun _ => continuous_const
  · exact hq (fun z => continuous_apply_comp_of_discrete (F := fun p y => p.2.2 y) e2 (e1 z)) fun _ => continuous_const
  · exact hq (fun q => e1 _) fun q =>
      (continuous_of_discreteTopology (f := fun r : MarkedLineTower l a × MarkedLineTower l a => r.1 * r.2)).comp ((e1 q.1).prodMk (e1 q.2))
  · exact hq (fun q => e1 _) fun q =>
      (continuous_of_discreteTopology (f := fun r : MarkedLineTower l a × MarkedLineTower l a => r.1 + r.2)).comp ((e1 q.1).prodMk (e1 q.2))
  · exact hq (fun _ => e1 _) fun _ => continuous_const
  · exact hq (fun c => e1 _) fun c =>
      (continuous_of_discreteTopology (f := cM l a)).comp ((continuous_galois_apply_discrete c).comp continuous_fst)

end HR
end G
end PadicSections
