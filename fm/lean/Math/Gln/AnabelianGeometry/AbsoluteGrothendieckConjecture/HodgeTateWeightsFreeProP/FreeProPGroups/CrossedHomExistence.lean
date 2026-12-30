import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.CompactLattice

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂

open AbsoluteGrothendieck.FreeProPHodgeTateWeights Topology Filter

noncomputable section

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem mem_crossedHomSubmodule_iff {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F}
    {ψ : V →* ℂ_[p]ˣ} {φ : V → ℂ_[p]} :
    φ ∈ crossedHomSubmodule p V ψ ↔ Continuous φ ∧ ∀ v w, φ (v * w) = φ v + (ψ v : ℂ_[p]) * φ w :=
  Iff.rfl

theorem loc_disc {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology Y]
    {f : X → Y} (hf : Continuous f) : IsLocallyConstant f :=
  IsLocallyConstant.iff_isOpen_fiber.2 fun y => (isOpen_discrete {y}).preimage hf

theorem roots_pgroup : IsPGroup p (rootsOfUnity (p ^ n) ℂ_[p]) := fun u =>
  ⟨n, Subtype.ext ((mem_rootsOfUnity _ _).1 u.2)⟩

def affineLinearPart : rootsOfUnityAffineGroup p n →* rootsOfUnity (p ^ n) ℂ_[p] where
  toFun x := x.2
  map_one' := rfl
  map_mul' _ _ := rfl

theorem affineLinearPart_cont : Continuous (affineLinearPart (p := p) (n := n)) := by
  show Continuous (fun x : ℂ_[p] × rootsOfUnity (p ^ n) ℂ_[p] => x.2)
  exact continuous_snd

def affineOfRootOfUnity : rootsOfUnity (p ^ n) ℂ_[p] →* rootsOfUnityAffineGroup p n :=
  MonoidHom.mk' (fun u => (show rootsOfUnityAffineGroup p n from ((0 : ℂ_[p]), u)))
    (fun u v => rootsOfUnityAffineGroup_ext (show (0 : ℂ_[p]) = 0 + rootOfUnityVal u * 0 by ring) rfl)

section

variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F}

def charToRootsOfUnity (ψ : V →* ℂ_[p]ˣ) (hn : ∀ v, ψ v ^ (p ^ n) = 1) :
    V →* rootsOfUnity (p ^ n) ℂ_[p] :=
  ψ.codRestrict _ (fun v => (mem_rootsOfUnity _ _).2 (hn v))

theorem charToRootsOfUnity_cont (ψ : V →* ℂ_[p]ˣ) (hψ : IsLocallyConstant ψ)
    (hn : ∀ v, ψ v ^ (p ^ n) = 1) : Continuous (charToRootsOfUnity ψ hn) :=
  hψ.continuous.subtype_mk _

theorem charToRootsOfUnity_unique {d : ℕ} {g : Fin d → V} (hV : IsFreeProPBasis p V d g) (ψ : V →* ℂ_[p]ˣ)
    (hψ : IsLocallyConstant ψ) (hn : ∀ v, ψ v ^ (p ^ n) = 1)
    (h : V →* rootsOfUnity (p ^ n) ℂ_[p]) (hh : IsLocallyConstant h)
    (hg : ∀ i, h (g i) = charToRootsOfUnity ψ hn (g i)) : h = charToRootsOfUnity ψ hn :=
  (hV _ roots_pgroup (fun i => charToRootsOfUnity ψ hn (g i))).unique ⟨hh, hg⟩
    ⟨loc_disc (charToRootsOfUnity_cont ψ hψ hn), fun _ => rfl⟩

theorem cross_exists {d : ℕ} {g : Fin d → V} (hV : IsFreeProPBasis p V d g)
    (ψ : V →* ℂ_[p]ˣ) (hψ : IsPPowerOrderChar p V ψ) (c : Fin d → ℂ_[p]) :
    ∃ φ : V → ℂ_[p], φ ∈ crossedHomSubmodule p V ψ ∧ ∀ i, φ (g i) = c i := by
  obtain ⟨hloc, n, hn⟩ := hψ
  set ψ' := charToRootsOfUnity (n := n) ψ hn with hψ'
  set M := (rootsOfUnityLatticeMap (n := n) c).range with hMdef
  have hM : ∀ u : rootsOfUnity (p ^ n) ℂ_[p], ∀ m ∈ M, rootOfUnityVal u * m ∈ M :=
    fun u => rootsOfUnityLatticeMap_stab c u
  have := affineSubgroupOfLattice_compact M hM (rootsOfUnityLatticeMap_compact c)
  set K := affineSubgroupOfLattice M hM
  let a : Fin d → K := fun i =>
    ⟨(show rootsOfUnityAffineGroup p n from (c i, ψ' (g i))), rootsOfUnityLatticeMap_mem c i⟩
  obtain ⟨f, ⟨hfc, hfa⟩, -⟩ := existsUnique_continuous_hom_proP_of_freeBasis (P := K) hV (sub_proP K) a
  have hpr : (affineLinearPart.comp K.subtype).comp f = ψ' := by
    refine charToRootsOfUnity_unique hV ψ hloc hn _
      (loc_disc (affineLinearPart_cont.comp (continuous_subtype_val.comp hfc))) (fun i => ?_)
    simp only [MonoidHom.comp_apply, hfa]
    rfl
  have h2 : ∀ v, ((f v : K) : rootsOfUnityAffineGroup p n).2 = ψ' v := fun v => DFunLike.congr_fun hpr v
  refine ⟨fun v => ((f v : K) : rootsOfUnityAffineGroup p n).1, mem_crossedHomSubmodule_iff.2 ⟨?_, fun v w => ?_⟩, fun i => ?_⟩
  · exact (continuous_fst (X := ℂ_[p]) (Y := rootsOfUnity (p ^ n) ℂ_[p])).comp
      ((continuous_subtype_val (p := fun x : rootsOfUnityAffineGroup p n => x ∈ K)).comp hfc)
  · show ((f (v * w) : K) : rootsOfUnityAffineGroup p n).1 = _
    rw [map_mul, Subgroup.coe_mul, rootsOfUnityAffineGroup_mul_fst, h2]
    rfl
  · show ((f (g i) : K) : rootsOfUnityAffineGroup p n).1 = c i
    rw [hfa]

end

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂
