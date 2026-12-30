import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.FiniteOrbits

noncomputable section

namespace PadicSections
namespace G
namespace TowerPreservesConstants

open B HR AffineCurveCorrespondences ConstantCompositumTower CompositumPlaceCompat CompositumOrbitFinite

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K}

theorem coe_algebraMap_tower (x : CompositumWithConstants₂ p X.F) :
    ((algebraMap (CompositumWithConstants₂ p X.F) (ProLTowerField p l X) x : ProLTowerField p l X) : HE.Cl K) = (x : HE.Cl K) := by
  rw [IntermediateField.coe_algebraMap_apply, Subfield.algebraMap_ofSubfield, Subfield.coe_subtype]

def PreservesConstantField (g : HE.GK K) : Prop := ∀ c ∈ HE.kSet (K := K) p, g c ∈ HE.kSet (K := K) p ∧ g⁻¹ c ∈ HE.kSet (K := K) p

theorem ks_inv_of_ks {g : HE.GK K} (hg : PreservesConstantField (p := p) g) : PreservesConstantField (p := p) g⁻¹ := fun c hc => by
  rw [inv_inv]; exact ⟨(hg c hc).2, (hg c hc).1⟩

theorem ks_of_frobenius_on_kSet (g : HE.GK K) (n : ℕ) (hg : ∀ c ∈ HE.kSet (K := K) p, g c = c ^ p ^ n) : PreservesConstantField (p := p) g :=
  fun c hc => ⟨by rw [hg c hc]; exact kSet_pow hc n, kSet_of_map g (by
    change g (g.symm c) ∈ _; rw [AlgEquiv.apply_symm_apply]; exact hc)⟩

theorem map_mem_constantField (g : HE.GK K) (hk : ∀ c ∈ HE.kSet (K := K) p, g c ∈ HE.kSet (K := K) p) :
    ∀ x ∈ kF (K := K) p, g x ∈ kF (K := K) p := by
  intro x hx
  have h : kF (K := K) p ≤ (kF (K := K) p).comap (g : HE.Cl K →+* HE.Cl K) := by
    rw [kF, Subfield.closure_le]
    intro y hy; exact Subfield.subset_closure (hk y hy)
  exact h hx

theorem mapL (g : X.G) (hk : PreservesConstantField (p := p) g.1) (x : CompositumWithConstants₂ p X.F) : g.1 x ∈ CompositumWithConstants₂ p X.F :=
  map_mem_compositum X g.1 g.2 (fun c hc => (hk c hc).1) x x.2

theorem iter (h : Stab p l X) (g : X.G) (m : ℕ) (t : ProLTowerField p l X) :
    (((⇑(rs p l X h g))^[m] t : ProLTowerField p l X) : HE.Cl K) = (g.1 ^ m) t := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', coe_towerRestriction_apply, ih, pow_succ', AlgEquiv.mul_apply]

theorem fwd (h : Stab p l X) (g : X.G) (hk : PreservesConstantField (p := p) g.1) (x : CompositumWithConstants₂ p X.F) :
    rs p l X h g (algebraMap (CompositumWithConstants₂ p X.F) (ProLTowerField p l X) x) = algebraMap (CompositumWithConstants₂ p X.F) (ProLTowerField p l X) ⟨g.1 x, mapL g hk x⟩ :=
  Subtype.ext (by rw [coe_towerRestriction_apply, coe_algebraMap_tower, coe_algebraMap_tower])

theorem bwd (h : Stab p l X) (g : X.G) (hk : PreservesConstantField (p := p) g.1) (x : CompositumWithConstants₂ p X.F) :
    (rs p l X h g).symm (algebraMap (CompositumWithConstants₂ p X.F) (ProLTowerField p l X) x) =
      algebraMap (CompositumWithConstants₂ p X.F) (ProLTowerField p l X) ⟨g.1⁻¹ x, mapL g⁻¹ (ks_inv_of_ks hk) x⟩ := by
  rw [RingEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [coe_towerRestriction_apply, coe_algebraMap_tower, coe_algebraMap_tower]
  change (x : HE.Cl K) = g.1 (g.1⁻¹ x)
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

end TowerPreservesConstants
end G
end PadicSections
