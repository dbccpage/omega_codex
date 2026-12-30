import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.CharacterCompatibility

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open HE KummerReductionSourceData

theorem pullbackCharacter_mem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] {c : F} {K' : Type} [Field K']
    {K'' : IntermediateField K' (Cl K')} {kk : Type} [Field kk] (om : TeichmullerMapData kk p) {Q l : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (epU : Cl K' → AlgebraicClosure kk)
    (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) (hcont : Continuous th)
    (j : Cl (RatFunc F) → Cl K') (hj : ConstIso p j)
    (hjth : ∀ g (x : MaximalSolvablePrimeToPExtension₂ p c), (x : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p → j (th g x) = g (j x))
    (yF : MaximalSolvablePrimeToPExtension₂ p c) (yU : Cl K') {N : ℕ} (hNp : ¬ p ∣ N) (hyF0 : (yF : Cl (RatFunc F)) ≠ 0)
    {b : RatFunc F} (hyFN : (yF : Cl (RatFunc F)) ^ N = algebraMap (RatFunc F) (Cl (RatFunc F)) b)
    (hyU0 : yU ≠ 0)
    (hrel : ∀ g ∈ K''.fixingSubgroup, j ((th g yF : Cl (RatFunc F)) / yF) = g yU / yU)
    (S : Set (ValuationSubring K''))
    (hkin : ∀ w : ValuationSubring (Cl K'), w ≠ ⊤ → w.comap K''.val.toRingHom ∉ S →
      ∀ g ∈ K''.fixingSubgroup, InertAt g w → th g = 1)
    (f : GK (RatFunc F) → ZMod l)
    (hf1 : ∀ g, ¬ FixesGeneratorAndConstants p (yF : Cl (RatFunc F)) g → f g = 0)
    (hf2 : ∀ g h, FixesGeneratorAndConstants p (yF : Cl (RatFunc F)) g → FixesGeneratorAndConstants p (yF : Cl (RatFunc F)) h →
      f (g * h) = f g + f h)
    (hf3 : ∀ g1 g2 : GK (RatFunc F), (∀ x ∈ MaximalSolvablePrimeToPExtension₂ p c, g1 x = g2 x) → f g1 = f g2)
    (hf5 : ∀ g h : GK (RatFunc F), (∀ x ∈ kO (Cl (RatFunc F)) p, g x = x) →
      FixesGeneratorAndConstants p (yF : Cl (RatFunc F)) h →
      f (g * h * g⁻¹) * chi om io (fun x => epU (j x)) (yF : Cl (RatFunc F)) g = f h)
    (hfT : ∃ T : Finset (Cl (RatFunc F)), (∀ x ∈ T, x ∈ MaximalSolvablePrimeToPExtension₂ p c) ∧
      ∀ g, (∀ x ∈ T, g x = x) → f g = 0) :
    (fun g : Cl K' ≃ₐ[K''] Cl K' => f (LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' g)))) ∈
      ContinuousModLCharacterSet om io epU yU S := by
  have hH := fun g => pullback_fixes_generator_and_constants th j hj hjth yF yU hNp hyF0 hyFN hyU0 hrel (K'' := K'') g
  have hf0 : f 1 = 0 := by
    have := hf2 1 1 (fixesGeneratorAndConstants_one _) (fixesGeneratorAndConstants_one _)
    rw [one_mul] at this
    exact left_eq_add.1 this
  refine ⟨fun g hg => hf1 _ fun h => hg ((hH g).2 h), fun g1 g2 h1 h2 => ?_, ?_,
    fun w hw hS g hI => ?_, fun g h hg hh => ?_⟩
  · show f (LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' (g1 * g2)))) = _
    rw [map_mul, map_mul]
    rw [hf3 _ (LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' g1)) * LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' g2)))
      (fun x hx => liftNormalToClosure_mul _ _ ⟨x, hx⟩)]
    exact hf2 _ _ ((hH g1).1 h1) ((hH g2).1 h2)
  · obtain ⟨T, hTM, hT⟩ := hfT
    let T' : Set (MaximalSolvablePrimeToPExtension₂ p c) := {x | (x : Cl (RatFunc F)) ∈ T}
    have hT'fin : T'.Finite := T.finite_toSet.preimage Subtype.val_injective.injOn
    haveI : Finite T' := hT'fin.to_subtype
    let E0 : IntermediateField (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) := IntermediateField.adjoin (RatFunc F) T'
    haveI : FiniteDimensional (RatFunc F) E0 := IntermediateField.finiteDimensional_adjoin
      (fun x _ => IntermediateField.isIntegral_iff.2 (Algebra.IsIntegral.isIntegral (x : Cl (RatFunc F))))
    have hWo : IsOpen (E0.fixingSubgroup : Set (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) :=
      E0.fixingSubgroup_isOpen
    have hpre : th ⁻¹' (E0.fixingSubgroup : Set (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) ∈ nhds (1 : GK K') :=
      hcont.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hWo.mem_nhds E0.fixingSubgroup.one_mem)
    obtain ⟨E1, hE1f, hE1⟩ := (krullTopology_mem_nhds_one_iff K' (Cl K') _).1 hpre
    haveI := hE1f
    let bs := Module.finBasis K' E1
    let E' : IntermediateField K'' (Cl K') :=
      IntermediateField.adjoin K'' (Set.range fun i => (bs i : Cl K'))
    haveI : FiniteDimensional K'' E' :=
      IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
    refine ⟨E', inferInstance, fun g hgE => ?_⟩
    have hgb : ∀ i, g (bs i : Cl K') = bs i :=
      fun i => hgE _ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    have hfix1 : RestrictScalarsGaloisHom₂ K'' g ∈ E1.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hrepr := bs.sum_repr ⟨x, hx⟩
      have hx' : x = ∑ i, (bs.repr ⟨x, hx⟩ i) • (bs i : Cl K') := by
        have := congrArg E1.val hrepr
        rw [map_sum] at this
        simp only [map_smul] at this
        exact this.symm
      rw [hx', map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, restrictScalarsGaloisHom₂_apply, hgb i]
    have hth := hE1 hfix1
    apply hT
    intro x hxT
    have hxM := hTM x hxT
    have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hth ⟨x, hxM⟩
      (IntermediateField.subset_adjoin _ _ (show ((⟨x, hxM⟩ : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) ∈ T from hxT))
    rw [show x = ((⟨x, hxM⟩ : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) from rfl, liftNormalToClosure_apply, this]
  · have h1 : th (RestrictScalarsGaloisHom₂ K'' g) = 1 :=
      hkin w hw hS (RestrictScalarsGaloisHom₂ K'' g) (restrictScalarsGaloisHom₂_mem K'' g) ⟨hI.1, hI.2⟩
    show f (LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' g))) = 0
    rw [h1, hf3 (LiftNormalToClosure 1) 1 (fun x hx => (liftNormalToClosure_apply 1 ⟨x, hx⟩).trans rfl)]
    exact hf0
  · show f (LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' (g * h * g⁻¹)))) * chi om io epU yU g =
      f (LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' h)))
    rw [← chi_liftNormalToClosure_eq th j om io epU yF yU hrel g]
    have e : f (LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' (g * h * g⁻¹)))) =
        f (LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' g)) * LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' h)) *
          (LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' g)))⁻¹) := by
      apply hf3
      intro x hx
      simp only [map_mul, map_inv, AlgEquiv.mul_apply]
      set sg := th (RestrictScalarsGaloisHom₂ K'' g)
      set sh := th (RestrictScalarsGaloisHom₂ K'' h)
      have a1 : (LiftNormalToClosure sg)⁻¹ x = ((sg⁻¹ ⟨x, hx⟩ : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) :=
        liftNormalToClosure_inv sg ⟨x, hx⟩
      have a2 := liftNormalToClosure_apply sh (sg⁻¹ ⟨x, hx⟩)
      have a3 := liftNormalToClosure_apply sg (sh (sg⁻¹ ⟨x, hx⟩))
      have a4 : LiftNormalToClosure (sg * sh * sg⁻¹) x = (((sg * sh * sg⁻¹) ⟨x, hx⟩ : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) :=
        liftNormalToClosure_apply _ ⟨x, hx⟩
      rw [a4, a1, a2, a3]
      rfl
    rw [e]
    exact hf5 _ _ ((pullbackConstIso_const th j hj hjth g).1 hg) ((hH h).1 hh)

end LFunctionModPrime
end G
end PadicSections
