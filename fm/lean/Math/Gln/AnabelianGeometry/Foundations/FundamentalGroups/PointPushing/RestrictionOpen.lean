import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase

noncomputable section

namespace PadicSections
namespace G

section
variable {L A : Type} [Field L] [Field A] [Algebra L A]

theorem algEquiv_ext_of_eq_on_separableClosure [Algebra.IsAlgebraic L A] (σ σ' : A ≃ₐ[L] A)
    (h : ∀ y : separableClosure L A, σ (y : A) = σ' (y : A)) : σ = σ' := by
  ext x
  obtain ⟨q, hq⟩ := ExpChar.exists (separableClosure L A)
  have : ExpChar A q := expChar_of_injective_algebraMap (algebraMap (separableClosure L A) A).injective q
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure L A) q x
  apply (iterateFrobenius A q n).injective
  simp only [iterateFrobenius_def]
  rw [← map_pow, ← map_pow, ← hy]
  exact h y

variable [Normal L A]

def ExtendFromSeparableClosure : (separableClosure L A ≃ₐ[L] separableClosure L A) →* (A ≃ₐ[L] A) where
  toFun χ := χ.liftNormal A
  map_one' := algEquiv_ext_of_eq_on_separableClosure _ _ (fun y => by
    have := AlgEquiv.liftNormal_commutes (1 : separableClosure L A ≃ₐ[L] separableClosure L A) A y
    exact this)
  map_mul' χ χ' := algEquiv_ext_of_eq_on_separableClosure _ _ (fun y => by
    have h1 := AlgEquiv.liftNormal_commutes (χ * χ') A y
    have h2 := AlgEquiv.liftNormal_commutes χ' A y
    have h3 := AlgEquiv.liftNormal_commutes χ A (χ' y)
    change (χ * χ').liftNormal A (algebraMap _ A y) = χ.liftNormal A (χ'.liftNormal A (algebraMap _ A y))
    rw [h1, h2, h3]; rfl)

theorem extendFromSeparableClosure_apply (χ : separableClosure L A ≃ₐ[L] separableClosure L A)
    (y : separableClosure L A) : ExtendFromSeparableClosure χ (y : A) = ((χ y : separableClosure L A) : A) :=
  AlgEquiv.liftNormal_commutes χ A y

theorem extendFromSeparableClosure_surj : Function.Surjective (ExtendFromSeparableClosure (L := L) (A := A)) :=
  fun σ => ⟨σ.restrictNormal _, algEquiv_ext_of_eq_on_separableClosure _ _ (fun y => by
    rw [extendFromSeparableClosure_apply]
    exact AlgEquiv.restrictNormal_commutes σ _ y)⟩

end

section
variable {L A : Type} [Field L] [Field A] [Algebra L A] [Normal L A]

theorem extendFromSeparableClosure_cont : Continuous (ExtendFromSeparableClosure (L := L) (A := A)) := by
  apply continuous_of_continuousAt_one _
  intro s hs
  rw [map_one] at hs
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff L A s).1 hs
  have hfg : E.toSubalgebra.FG := (Subalgebra.fg_iff_finiteType _).2 inferInstance
  obtain ⟨t, ht, htE⟩ := IntermediateField.fg_def.1 (E.fg_of_fg_toSubalgebra hfg)
  obtain ⟨q, hq⟩ := ExpChar.exists (separableClosure L A)
  have : ExpChar A q :=
    expChar_of_injective_algebraMap (algebraMap (separableClosure L A) A).injective q
  have hpm : ∀ x : A, ∃ (n : ℕ) (y : separableClosure L A),
      algebraMap (separableClosure L A) A y = x ^ q ^ n :=
    fun x => IsPurelyInseparable.pow_mem (separableClosure L A) q x
  choose n y hy using hpm
  have hfin : Finite (y '' t) := (ht.image _).to_subtype
  have hint : ∀ z ∈ (y '' t), IsIntegral L z := fun z _ => Algebra.IsIntegral.isIntegral z
  have hE' := IntermediateField.finiteDimensional_adjoin hint
  refine (krullTopology_mem_nhds_one_iff L (separableClosure L A) _).2
    ⟨_, hE', fun χ hχ => hEs ?_⟩
  rw [← htE]
  have key : ∀ x ∈ t, ExtendFromSeparableClosure χ • x = x := by
    intro x hx
    have h1 : χ (y x) = y x :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hχ _
        (IntermediateField.subset_adjoin L _ ⟨x, hx, rfl⟩)
    show ExtendFromSeparableClosure χ x = x
    apply (iterateFrobenius A q (n x)).injective
    simp only [iterateFrobenius_def]
    rw [← map_pow, ← hy x]
    have h2 := extendFromSeparableClosure_apply χ (y x)
    rw [h1] at h2
    exact h2
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2
    ((IntermediateField.forall_mem_adjoin_smul_eq_self_iff (F := L) (E := A) (S := t)
      (m := ExtendFromSeparableClosure χ)).2 key)

theorem compactSpace_algEquiv_closure : CompactSpace (A ≃ₐ[L] A) :=
  ⟨by rw [← extendFromSeparableClosure_surj.range_eq]; exact isCompact_range extendFromSeparableClosure_cont⟩

end

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem restriction_isOpen_subgroup_holds : RestrictionOpenSubgroup := by
  intro k L A _ _ _ _ _ l S hA hAlg V hV
  have hcl : IsAlgClosure L A := ⟨hA, hAlg⟩
  have hN : Normal L A := IsAlgClosure.normal L A
  have hG : IsGalois L (twT k L A l S) := tower_isGalois k L A l S
  have hC := compactSpace_algEquiv_closure (L := L) (A := A)
  have hT2 : T2Space (twT k L A l S ≃ₐ[L] twT k L A l S) := krullTopology_t2
  let f : (A ≃ₐ[L] A) →* (twT k L A l S ≃ₐ[L] twT k L A l S) :=
    AlgEquiv.restrictNormalHom (twT k L A l S)
  have hfc : Continuous f := InfiniteGalois.restrictNormalHom_continuous (twT k L A l S)
  have hfs : Function.Surjective f := AlgEquiv.restrictNormalHom_surjective A
  have ho := MonoidHom.isOpenMap_of_sigmaCompact f hfs hfc
  refine ⟨f '' V, ho _ hV, ⟨1, V.one_mem, map_one f⟩, ?_⟩
  rintro _ ⟨si, hsi, rfl⟩
  refine ⟨si, hsi, fun y => ?_⟩
  exact (AlgEquiv.restrictNormal_commutes si (twT k L A l S) y).symm

end G
end PadicSections
