import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.ProPCriterion

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂

open AbsoluteGrothendieck.FreeProPHodgeTateWeights Topology Filter

noncomputable section

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

abbrev padicIntInclusionCp (a : ℤ_[p]) : ℂ_[p] := algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p])

theorem padicIntInclusionCp_cont : Continuous (padicIntInclusionCp (p := p)) :=
  (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val

noncomputable instance fintype_rootsOfUnity_prime_pow_padicComplex : Fintype (rootsOfUnity (p ^ n) ℂ_[p]) :=
  Fintype.ofFinite _

def rootsOfUnityLatticeMap {d : ℕ} (c : Fin d → ℂ_[p]) :
    (Fin d × rootsOfUnity (p ^ n) ℂ_[p] → ℤ_[p]) →+ ℂ_[p] where
  toFun a := ∑ j, padicIntInclusionCp (a j) * (rootOfUnityVal j.2 * c j.1)
  map_zero' := by simp [padicIntInclusionCp]
  map_add' a b := by simp [padicIntInclusionCp, PadicInt.coe_add, add_mul, Finset.sum_add_distrib]

theorem rootsOfUnityLatticeMap_apply {d : ℕ} (c : Fin d → ℂ_[p]) (a : Fin d × rootsOfUnity (p ^ n) ℂ_[p] → ℤ_[p]) :
    rootsOfUnityLatticeMap c a = ∑ j, padicIntInclusionCp (a j) * (rootOfUnityVal j.2 * c j.1) := rfl

theorem rootsOfUnityLatticeMap_stab {d : ℕ} (c : Fin d → ℂ_[p]) (u : rootsOfUnity (p ^ n) ℂ_[p]) :
    ∀ m ∈ (rootsOfUnityLatticeMap (n := n) c).range, rootOfUnityVal u * m ∈ (rootsOfUnityLatticeMap (n := n) c).range := by
  rintro _ ⟨a, rfl⟩
  refine ⟨fun j => a (j.1, u⁻¹ * j.2), ?_⟩
  rw [rootsOfUnityLatticeMap_apply, rootsOfUnityLatticeMap_apply, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft u)) _ _
    (fun j => ?_)).symm
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.coe_mulLeft,
    inv_mul_cancel_left, rootOfUnityVal_mul, Prod.mk.eta]
  ring

theorem rootsOfUnityLatticeMap_mem {d : ℕ} (c : Fin d → ℂ_[p]) (i : Fin d) :
    c i ∈ (rootsOfUnityLatticeMap (n := n) c).range := by
  classical
  refine ⟨Pi.single (i, 1) 1, ?_⟩
  rw [rootsOfUnityLatticeMap_apply, Fintype.sum_eq_single (i, 1) (fun j hj => by simp [hj])]
  simp [rootOfUnityVal_one, padicIntInclusionCp]

theorem rootsOfUnityLatticeMap_compact {d : ℕ} (c : Fin d → ℂ_[p]) :
    IsCompact ((rootsOfUnityLatticeMap (n := n) c).range : Set ℂ_[p]) := by
  have hc : Continuous (rootsOfUnityLatticeMap (n := n) c) := by
    show Continuous (fun a : Fin d × rootsOfUnity (p ^ n) ℂ_[p] → ℤ_[p] =>
      ∑ j, padicIntInclusionCp (a j) * (rootOfUnityVal j.2 * c j.1))
    refine continuous_finsetSum _ (fun j _ => ?_)
    exact (padicIntInclusionCp_cont.comp (continuous_apply j)).mul continuous_const
  rw [AddMonoidHom.coe_range]
  exact isCompact_range hc

def affineSubgroupOfLattice (M : AddSubgroup ℂ_[p])
    (hM : ∀ u : rootsOfUnity (p ^ n) ℂ_[p], ∀ m ∈ M, rootOfUnityVal u * m ∈ M) :
    Subgroup (rootsOfUnityAffineGroup p n) where
  carrier := {x | x.1 ∈ M}
  mul_mem' {_ _} hx hy := M.add_mem hx (hM _ _ hy)
  one_mem' := M.zero_mem
  inv_mem' {_} hx := M.neg_mem (hM _ _ hx)

theorem affineSubgroupOfLattice_compact (M : AddSubgroup ℂ_[p])
    (hM : ∀ u : rootsOfUnity (p ^ n) ℂ_[p], ∀ m ∈ M, rootOfUnityVal u * m ∈ M)
    (hMc : IsCompact (M : Set ℂ_[p])) : CompactSpace (affineSubgroupOfLattice M hM) := by
  have hK : IsCompact ((M : Set ℂ_[p]) ×ˢ (Set.univ : Set (rootsOfUnity (p ^ n) ℂ_[p]))) :=
    hMc.prod isCompact_univ
  have he : ((affineSubgroupOfLattice M hM : Subgroup (rootsOfUnityAffineGroup p n)) : Set (rootsOfUnityAffineGroup p n)) =
      (M : Set ℂ_[p]) ×ˢ (Set.univ : Set (rootsOfUnity (p ^ n) ℂ_[p])) := by
    ext x
    exact ⟨fun h => Set.mem_prod.2 ⟨h, Set.mem_univ _⟩, fun h => (Set.mem_prod.1 h).1⟩
  exact isCompact_iff_compactSpace.1 (by rw [he]; exact hK)

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂
