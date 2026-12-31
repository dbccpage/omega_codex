import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.PlaceCorrespondence.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.ComparisonOfDefinitions

noncomputable section

namespace PadicSections
namespace G

open HE

section Br
variable {K : Type} [Field K] (F : IntermediateField K (Cl K))

def restrictScalarsGaloisHom : (Cl K ≃ₐ[F] Cl K) →* GK K where
  toFun g := g.restrictScalars K
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

theorem restrictScalarsGaloisHom_apply (g : Cl K ≃ₐ[F] Cl K) (a : Cl K) : restrictScalarsGaloisHom F g a = g a := rfl

theorem restrictScalarsGaloisHom_mem (g : Cl K ≃ₐ[F] Cl K) : restrictScalarsGaloisHom F g ∈ F.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact g.commutes ⟨x, hx⟩

def liftFixingSubgroupElement (y : GK K) (hy : y ∈ F.fixingSubgroup) : Cl K ≃ₐ[F] Cl K :=
  { y.toRingEquiv with
    commutes' := fun c => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hy c c.2 }

theorem restrictScalarsGaloisHom_lift (y : GK K) (hy : y ∈ F.fixingSubgroup) :
    restrictScalarsGaloisHom F (liftFixingSubgroupElement F y hy) = y := by ext; rfl

theorem isInertiaElement_iff_inertAt_restrictScalars (g : Cl K ≃ₐ[F] Cl K) (W : ValuationSubring (Cl K)) :
    IsInertiaElement g W ↔ InertAt (restrictScalarsGaloisHom F g) W := by
  unfold IsInertiaElement InertAt
  rw [fixesValuationSubring_iff]
  rfl

theorem isProPrimeElement_restrictScalars_iff (r : ℕ) (g : Cl K ≃ₐ[F] Cl K) :
    IsProPrimeElement r g ↔ IsProPrimeElement r (restrictScalarsGaloisHom F g : GaloisClosureAutGroup K (Cl K)) := by
  unfold IsProPrimeElement
  simp only [← map_pow, restrictScalarsGaloisHom_apply]

theorem isPadicPow_restrictScalars (r : ℕ) [Fact r.Prime] (ta x : Cl K ≃ₐ[F] Cl K) (b : ℤ_[r])
    (hx : IsPadicPow F (Cl K) r ta x b) :
    IsPadicPow K (Cl K) r (restrictScalarsGaloisHom F ta) (restrictScalarsGaloisHom F x) b := by
  intro N a h
  rw [← map_pow, restrictScalarsGaloisHom_apply] at h
  rw [← map_pow, restrictScalarsGaloisHom_apply, restrictScalarsGaloisHom_apply]
  exact hx N a h

end Br

section Cl
variable {K : Type} [Field K]

private theorem zpow_apply_eq_self_of_apply_eq (h : GK K) (a : Cl K) (ha : h a = a) :
    ∀ m : ℤ, (h ^ m) a = a := by
  intro m
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, AlgEquiv.mul_apply, ha, ih]
  | pred i ih =>
      rw [zpow_sub_one, AlgEquiv.mul_apply]
      have : h⁻¹ a = a := by
        conv_lhs => rw [← ha]
        exact h.symm_apply_apply a
      rw [this, ih]

private theorem mem_fixingSubgroup_adjoin_of_fixes (h : GK K) (t : Set (Cl K)) (ht : ∀ a ∈ t, h a = a) :
    h ∈ (IntermediateField.adjoin K t).fixingSubgroup := by
  have hz : Subgroup.zpowers h ≤ (IntermediateField.adjoin K t).fixingSubgroup := by
    rw [← IntermediateField.le_iff_le, IntermediateField.adjoin_le_iff]
    intro a ha
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
    exact zpow_apply_eq_self_of_apply_eq h a (ht a ha) m
  exact hz (Subgroup.mem_zpowers h)

theorem mem_closure_zpowers_of_isPadicPow (r : ℕ) [Fact r.Prime] (ta x : GK K) (hta : IsProPrimeElement r (ta : GaloisClosureAutGroup K (Cl K)))
    (b : ℤ_[r]) (hx : IsPadicPow K (Cl K) r ta x b) :
    x ∈ closure (Subgroup.zpowers ta : Set (GK K)) := by
  rw [mem_closure_iff_nhds]
  intro U hU
  have hc : Continuous fun y : GK K => x * y := continuous_const.mul continuous_id
  have hV : (fun y : GK K => x * y) ⁻¹' U ∈ nhds (1 : GK K) := by
    apply hc.continuousAt.preimage_mem_nhds
    simpa using hU
  obtain ⟨L, hL, hsub⟩ := (krullTopology_mem_nhds_one_iff K (Cl K) _).mp hV
  obtain ⟨t, ht⟩ := L.fg_of_fg_toSubalgebra
    (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.mp hL))
  choose k hk using fun a : Cl K => hta a
  set n := t.sup k
  have hfix : x⁻¹ * ta ^ (PadicInt.appr b n) ∈ L.fixingSubgroup := by
    rw [← ht]
    apply mem_fixingSubgroup_adjoin_of_fixes
    intro a ha
    have h1 : (ta ^ (r ^ n)) a = a := isProPrimeElement_up (hk a) _ (Finset.le_sup ha)
    have h2 := hx n a h1
    rw [AlgEquiv.mul_apply, ← h2]
    exact x.symm_apply_apply a
  refine ⟨ta ^ (PadicInt.appr b n), ?_, ?_⟩
  · have := hsub hfix
    simpa using this
  · exact ⟨(PadicInt.appr b n : ℤ), by simp⟩

end Cl

theorem inertiaSylowGeneratorTransfer_holds : InertiaSylowGeneratorTransfer := by
  intro p l ka K _ _ _ _ _ hK hp hl hpl D hR hN4 m s hs
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨-, ⟨-, -, -, -, -, -, -, hfd, -⟩, -⟩ := hR
  have : FiniteDimensional K (D.Km m) := (hfd m).1
  obtain ⟨τ, -, hτi, hτr, hconj, -⟩ := hN4 (D.Km m) inferInstance l (Ne.symm hpl) s hs
  refine ⟨restrictScalarsGaloisHom (D.Km m) τ, restrictScalarsGaloisHom_mem _ τ, (isInertiaElement_iff_inertAt_restrictScalars _ τ s).mp hτi,
    (proL_iff_isProPrimeElement l _).mpr ((isProPrimeElement_restrictScalars_iff _ l τ).mp hτr), ?_⟩
  intro y hy hyi hyl
  obtain ⟨w, hwi, -, b, hb⟩ := hconj (liftFixingSubgroupElement _ y hy)
    ((isInertiaElement_iff_inertAt_restrictScalars _ _ s).mpr (by rwa [restrictScalarsGaloisHom_lift]))
    ((isProPrimeElement_restrictScalars_iff _ l _).mpr (by rw [restrictScalarsGaloisHom_lift]; exact (proL_iff_isProPrimeElement l y).mp hyl))
  refine ⟨restrictScalarsGaloisHom _ w, restrictScalarsGaloisHom_mem _ w, (isInertiaElement_iff_inertAt_restrictScalars _ w s).mp hwi, ?_⟩
  have hm : restrictScalarsGaloisHom (D.Km m) w * y * (restrictScalarsGaloisHom (D.Km m) w)⁻¹ =
      restrictScalarsGaloisHom (D.Km m) (w * liftFixingSubgroupElement _ y hy * w⁻¹) := by
    rw [map_mul, map_mul, map_inv, restrictScalarsGaloisHom_lift]
  rw [hm]
  exact mem_closure_zpowers_of_isPadicPow l _ _ ((isProPrimeElement_restrictScalars_iff _ l τ).mp hτr) b (isPadicPow_restrictScalars _ l _ _ b hb)

end G
end PadicSections
