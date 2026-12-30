import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.OpenSubgroupClasses.DualPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.TreeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.PowerAutomorphism.FreeSystemExtension

namespace AbsoluteGrothendieck.ProPTreeDecomposition.FreeSystemCharacters
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

def zmodExtendByZero (G : Subgroup F) (ψ : G → ZMod p) : F → ZMod p := by
  classical exact fun z => if h : z ∈ G then ψ ⟨z, h⟩ else 0

theorem zmodExtendByZero_coe (G : Subgroup F) (ψ : G → ZMod p) (x : G) : zmodExtendByZero p G ψ x = ψ x := by
  simp [zmodExtendByZero]

theorem hat_hom (G : Subgroup F) (ψ : G → ZMod p) (hψ : ψ ∈ locallyConstantHomsZMod p G) :
    isLocallyConstantHomZMod p G (zmodExtendByZero p G ψ) := by
  classical
  refine ⟨?_, fun x hx y hy => ?_⟩
  · have e : (fun x : G => zmodExtendByZero p G ψ x) = ψ := funext fun x => zmodExtendByZero_coe p G ψ x
    rw [e]; exact hψ.1
  · simp only [zmodExtendByZero, dif_pos hx, dif_pos hy, dif_pos (G.mul_mem hx hy)]
    exact hψ.2 ⟨x, hx⟩ ⟨y, hy⟩

theorem restrict_mem_modPHom_of_le (U V : Subgroup F) (hVU : V ≤ U) (l : F → ZMod p) (hl : isLocallyConstantHomZMod p U l) :
    (fun v : V => l v) ∈ locallyConstantHomsZMod p V :=
  ⟨hl.1.comp_continuous (f := fun v : V => (⟨v, hVU v.2⟩ : U)) (continuous_subtype_val.subtype_mk _),
    fun x y => hl.2 x (hVU x.2) y (hVU y.2)⟩
end

theorem exists_continuous_hom_of_free_system {X : Type} [Group X] [TopologicalSpace X] {R : ℕ} (v : Fin R → (⊤ : Subgroup X))
    (hv : FreeSys p ⊤ R v) (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] (hP : ProP p P) (z : Fin R → P) :
    ∃ t : X →* P, Continuous t ∧ ∀ k, t (v k) = z k := by
  let J := {N : Subgroup P // IsOpen (N : Set P) ∧ N.Normal}
  have hn : ∀ i : J, (i.1).Normal := fun i => i.2.2
  have : ∀ i : J, Finite (P ⧸ i.1) := fun i => (proP_quotient_finite_and_isPGroup p hP i.1 i.2.1).1
  have : Nonempty J := ⟨⟨⊤, by simp, inferInstance⟩⟩
  exact exists_continuous_hom_of_freeSystem p v hv (fun i : J => i.1) (fun i => (proP_quotient_finite_and_isPGroup p hP i.1 i.2.1).2) (fun i => i.2.1)
    (fun i j => ⟨⟨i.1 ⊓ j.1, by rw [Subgroup.coe_inf]; exact i.2.1.inter j.2.1,
      Subgroup.normal_inf_normal _ _⟩, le_rfl⟩)
    (fun w hw => eq_one_of_mem_all_open_normal₂ w fun N hN hNn => hw ⟨N, hN, hNn⟩)
    (fun U hU' => by
      obtain ⟨N, hN, hNn, hNU⟩ := exists_open_normal_subset_of_mem_nhds U hU'
      exact ⟨⟨N, hN, hNn⟩, hNU⟩) z
end
end AbsoluteGrothendieck.ProPTreeDecomposition.FreeSystemCharacters
