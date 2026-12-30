import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.AutomorphismLift
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.PowerInKernel
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open HE KummerReductionSourceData

section

variable {p : ℕ} {F : Type} [Field F] {c : F}

theorem geometricRestrict_inv (g : GK (RatFunc F)) (hg : ∀ x ∈ kSet (K := RatFunc F) p, g x = x) :
    ∀ x ∈ kSet (K := RatFunc F) p, g⁻¹ x = x := by
  intro x hx
  conv_lhs => rw [← hg x hx]
  exact g.symm_apply_apply x

def GeometricAutRestrictTame (g : GK (RatFunc F)) (hg : ∀ x ∈ kSet (K := RatFunc F) p, g x = x) :
    MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c where
  toFun x := ⟨g (x : Cl (RatFunc F)), inertiaStable_mv c g hg x x.2⟩
  invFun x := ⟨g⁻¹ (x : Cl (RatFunc F)), inertiaStable_mv c g⁻¹ (geometricRestrict_inv g hg) x x.2⟩
  left_inv x := Subtype.ext (g.symm_apply_apply (x : Cl (RatFunc F)))
  right_inv x := Subtype.ext (g.apply_symm_apply (x : Cl (RatFunc F)))
  map_mul' x y := Subtype.ext (map_mul g (x : Cl (RatFunc F)) (y : Cl (RatFunc F)))
  map_add' x y := Subtype.ext (map_add g (x : Cl (RatFunc F)) (y : Cl (RatFunc F)))
  commutes' r := Subtype.ext (g.commutes r)

theorem geometricAutRestrictTame_apply (g : GK (RatFunc F)) (hg : ∀ x ∈ kSet (K := RatFunc F) p, g x = x)
    (x : MaximalSolvablePrimeToPExtension₂ p c) : ((GeometricAutRestrictTame (c := c) g hg x : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) = g x := rfl

theorem geometricRestrict_idx [Fact p.Prime] {K' : Type} [Field K'] (K'' : IntermediateField K' (Cl K'))
    [FiniteDimensional K' K''] (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c))
    (hU : ∃ U : Set (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c), IsOpen U ∧ 1 ∈ U ∧
      ∀ s ∈ U, (∀ x : MaximalSolvablePrimeToPExtension₂ p c, (x : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p → s x = x) →
        ∃ g ∈ barPart (K := K') p ⊤, th g = s) :
    ∃ M : ℕ, ∀ h : GK (RatFunc F), (∀ z ∈ kSet (K := RatFunc F) p, h z = z) →
      ∃ e : ℕ, 1 ≤ e ∧ e ≤ M ∧ ∃ u : Cl K' ≃ₐ[K''] Cl K',
        ∀ x ∈ MaximalSolvablePrimeToPExtension₂ p c, (h ^ e) x = LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' u)) x := by
  obtain ⟨U, hUo, h1U, hUs⟩ := hU
  obtain ⟨E0, hE0f, hE0U⟩ :=
    (krullTopology_mem_nhds_one_iff (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) U).1 (hUo.mem_nhds h1U)
  haveI := hE0f
  let E0' : IntermediateField (RatFunc F) (Cl (RatFunc F)) := E0.map (MaximalSolvablePrimeToPExtension₂ p c).val
  haveI : FiniteDimensional (RatFunc F) E0' :=
    LinearEquiv.finiteDimensional (E0.equivMap (MaximalSolvablePrimeToPExtension₂ p c).val).toLinearEquiv
  haveI : CompactSpace (GK (RatFunc F)) := absoluteGaloisCompact_holds _
  haveI : CompactSpace (GK K') := absoluteGaloisCompact_holds _
  haveI : E0'.fixingSubgroup.FiniteIndex := by
    have := Subgroup.quotient_finite_of_isOpen _ E0'.fixingSubgroup_isOpen
    exact Subgroup.finiteIndex_of_finite_quotient
  haveI : K''.fixingSubgroup.FiniteIndex := by
    have := Subgroup.quotient_finite_of_isOpen _ K''.fixingSubgroup_isOpen
    exact Subgroup.finiteIndex_of_finite_quotient
  refine ⟨E0'.fixingSubgroup.index * K''.fixingSubgroup.index, fun h hh => ?_⟩
  obtain ⟨e1, he1, he1M, hV⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := E0'.fixingSubgroup)) h
  have hh1 := pow_fixes_constants h hh e1
  let r := GeometricAutRestrictTame (c := c) (h ^ e1) hh1
  have hrE : r ∈ E0.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply Subtype.ext
    rw [geometricAutRestrictTame_apply]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hV _
      ((IntermediateField.mem_map E0).2 ⟨x, hx, rfl⟩)
  obtain ⟨g, hgb, hgr⟩ := hUs r (hE0U hrE) fun x hx => Subtype.ext (hh1 _ hx)
  obtain ⟨e2, he2, he2M, hW⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := K''.fixingSubgroup)) g
  obtain ⟨u, hu⟩ := restrictScalarsGaloisHom₂_surj K'' (g ^ e2) hW
  refine ⟨e1 * e2, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)),
    Nat.mul_le_mul he1M he2M, u, fun x hx => ?_⟩
  have key : ∀ k : ℕ, ∀ y : MaximalSolvablePrimeToPExtension₂ p c, ((h ^ e1) ^ k) (y : Cl (RatFunc F)) = ((r ^ k) y : Cl (RatFunc F)) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← geometricAutRestrictTame_apply (c := c) _ hh1 y, ih]
  rw [pow_mul, show x = ((⟨x, hx⟩ : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) from rfl, key e2, hu, map_pow, hgr,
    liftNormalToClosure_apply]

end

end LFunctionModPrime
end G
end PadicSections
