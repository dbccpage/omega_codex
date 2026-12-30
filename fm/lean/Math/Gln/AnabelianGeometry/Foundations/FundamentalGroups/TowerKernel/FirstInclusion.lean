import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKernel.PrimePowerOrder

noncomputable section

namespace PadicSections
namespace G
namespace TowerKernelAdmissible

open B HR AffineCurveCorrespondences ConstantCompositumTower TowerPreservesConstants

theorem towerFixedByAdmissible_holds : TowerFixedByAdmissible := by
  classical
  intro p l _ _ hpl ka K _ _ _ _ _ hK X hX hS t ht
  have hst := pStab_holds p l hpl ka K hK X hX hS
  haveI : FiniteDimensional K X.F := hX
  haveI : Algebra.IsAlgebraic X.F (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) X.F
  set R : Set (HE.Cl K) := {r | ∃ g : X.G, g.1 t = r} with hRdef
  have hti : IsIntegral X.F t := Algebra.IsIntegral.isIntegral t
  have hRfin : R.Finite := by
    apply (Polynomial.rootSet_finite (minpoly X.F t) (HE.Cl K)).subset
    rintro r ⟨g, rfl⟩
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero hti, ?_⟩
    let g' : HE.Cl K ≃ₐ[X.F] HE.Cl K := AlgEquiv.ofRingEquiv (f := g.1.toRingEquiv)
      (fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).1 g.2 x x.2)
    have h1 := Polynomial.aeval_algHom_apply (g' : HE.Cl K →ₐ[X.F] HE.Cl K) t (minpoly X.F t)
    rw [minpoly.aeval, map_zero] at h1
    exact h1
  have hRT : ∀ r ∈ R, r ∈ ProLTowerField p l X := by
    rintro r ⟨g, rfl⟩; exact hst g t ht
  let U : Subgroup (HE.GK K) := X.G ⊓ fixingSubgroup (HE.GK K) R
  refine ⟨U, ⟨?_, inf_le_left, ?_, ?_, ?_⟩, fun h hh => ?_⟩
  · haveI : Finite R := hRfin.to_subtype
    set E := IntermediateField.adjoin K R
    haveI : FiniteDimensional K E :=
      IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
    apply Subgroup.isOpen_mono (H₁ := (X.F ⊔ E).fixingSubgroup) _ (X.F ⊔ E).fixingSubgroup_isOpen
    intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    refine ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => hσ x (le_sup_left (b := E) hx),
      (mem_fixingSubgroup_iff _).2 fun y hy => ?_⟩
    rw [AlgEquiv.smul_def]
    exact hσ y (le_sup_right (a := X.F) (IntermediateField.subset_adjoin K R hy))
  · intro h hh u hu
    refine ⟨X.G.mul_mem (X.G.mul_mem hh hu.1) (X.G.inv_mem hh), (mem_fixingSubgroup_iff _).2 fun y hy => ?_⟩
    have hy' : h⁻¹ • y ∈ R := by
      obtain ⟨g, rfl⟩ := hy
      refine ⟨⟨h⁻¹, X.G.inv_mem hh⟩ * g, ?_⟩
      rw [AlgEquiv.smul_def]
      rfl
    have h2 := (mem_fixingSubgroup_iff _).1 hu.2 _ hy'
    rw [mul_smul, mul_smul, h2, ← mul_smul, mul_inv_cancel, one_smul]
  · intro w hw i hi hin
    refine ⟨hi, (mem_fixingSubgroup_iff _).2 fun y hy => ?_⟩
    rw [AlgEquiv.smul_def]
    exact inertia_fixes_tower_of_good w hw i hi hin y (hRT y hy)
  · intro h hh
    have hex : ∀ r ∈ R, ∃ e : ℕ, (h ^ l ^ e) r = r := fun r hr => exists_prime_pow_fixes_of_mem_geometric h hh r (hRT r hr)
    choose! f hf using hex
    refine ⟨hRfin.toFinset.sup f, X.G.pow_mem hh.1 _, (mem_fixingSubgroup_iff _).2 fun y hy => ?_⟩
    rw [AlgEquiv.smul_def]
    have hle : f y ≤ hRfin.toFinset.sup f := Finset.le_sup (hRfin.mem_toFinset.2 hy)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk, pow_add, pow_mul]
    exact algEquiv_pow_apply_of_fixed _ y (hf y hy) _
  · have h1 := (mem_fixingSubgroup_iff _).1 hh.2 t ⟨1, rfl⟩
    rwa [AlgEquiv.smul_def] at h1

theorem pKer_of_B (hB : TowerFixerMemAdmissible) : TowerRestrictionKernel₃ := pKer_of towerFixedByAdmissible_holds hB

end TowerKernelAdmissible
end G
end PadicSections
