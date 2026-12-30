import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.SeparatingElement
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedSeparatingElement.TranscendentalNotPower
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedSeparatingElement.NonseparatingIsPower

noncomputable section
namespace PadicSections
namespace G
namespace FiniteOrbitFixedElement

open Polynomial IntermediateField

variable {K : Type} [Field K] {L : Type} [Field L] [Algebra (HE.Cl K) L]

def stab (mA : HE.GK K → L ≃+* L) (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) (x : L) :
    Subgroup (HE.GK K) where
  carrier := {g | mA g x = x}
  one_mem' := by
    show mA 1 x = x
    exact CurveWithGaloisAction.action_one_apply_of_mul₃ hm x
  mul_mem' := fun {a b} ha hb => by
    show mA (a * b) x = x
    rw [hm, show mA b x = x from hb, show mA a x = x from ha]
  inv_mem' := fun {a} ha => by
    show mA a⁻¹ x = x
    apply (mA a).injective
    rw [← hm, mul_inv_cancel, CurveWithGaloisAction.action_one_apply_of_mul₃ hm, show mA a x = x from ha]

omit [Algebra (HE.Cl K) L] in
theorem orbit_finite [CompactSpace (HE.GK K)] (mA : HE.GK K → L ≃+* L)
    (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) (ho : ∀ x : L, IsOpen {g₁ : HE.GK K | mA g₁ x = x})
    (x : L) : (Set.range fun g => mA g x).Finite := by
  have : Finite (HE.GK K ⧸ stab mA hm x) := Subgroup.quotient_finite_of_isOpen _ (ho x)
  refine (Set.finite_range (fun q : HE.GK K ⧸ stab mA hm x => mA (Quotient.out q) x)).subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨h, he⟩ := QuotientGroup.mk_out_eq_mul (stab mA hm x) g
  refine ⟨(g : HE.GK K ⧸ stab mA hm x), ?_⟩
  show mA (Quotient.out (QuotientGroup.mk g : HE.GK K ⧸ stab mA hm x)) x = mA g x
  rw [he, hm, show mA (h : HE.GK K) x = x from h.2]

theorem exists_fixed [CompactSpace (HE.GK K)] (mA : HE.GK K → L ≃+* L)
    (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) (ho : ∀ x : L, IsOpen {g₁ : HE.GK K | mA g₁ x = x})
    (hcl : ∀ a : L, IsAlgebraic (HE.Cl K) a → a ∈ Set.range (algebraMap (HE.Cl K) L))
    (x : L) (hx : Transcendental (HE.Cl K) x) :
    ∃ c : L, Transcendental (HE.Cl K) c ∧ ∀ g, mA g c = c := by
  classical
  set O := (orbit_finite mA hm ho x).toFinset with hO
  set P : L[X] := ∏ y ∈ O, (X - C y) with hP
  have hxO : x ∈ O := by
    rw [hO, Set.Finite.mem_toFinset]; exact ⟨1, CurveWithGaloisAction.action_one_apply_of_mul₃ hm x⟩
  have himg : ∀ g, O.image (mA g) = O := by
    intro g
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      rw [hO, Set.Finite.mem_toFinset] at hy ⊢
      obtain ⟨h, rfl⟩ := hy
      exact ⟨g * h, hm g h x⟩
    · rw [Finset.card_image_of_injective _ (mA g).injective]
  have hfix : ∀ g i, mA g (P.coeff i) = P.coeff i := by
    intro g i
    have hmap : P.map (mA g : L →+* L) = P := by
      rw [hP, Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C]
      conv_rhs => rw [← himg g]
      rw [Finset.prod_image (fun a _ b _ h => (mA g).injective h)]
      rfl
    have := congrArg (fun f : L[X] => f.coeff i) hmap
    simpa [coeff_map] using this
  by_contra hne
  push Not at hne
  have hall : ∀ i, P.coeff i ∈ Set.range (algebraMap (HE.Cl K) L) := by
    intro i
    by_contra hi
    obtain ⟨g, hg⟩ := hne (P.coeff i) (fun h => hi (hcl _ h)) 
    exact hg (hfix g i)
  obtain ⟨Q, hQ0⟩ := (Polynomial.lifts_iff_coeff_lifts P).2 hall
  have hQ : Q.map (algebraMap (HE.Cl K) L) = P := hQ0
  apply hx
  refine ⟨Q, ?_, ?_⟩
  · rintro rfl
    have hmon : P.Monic := monic_prod_of_monic _ _ (fun y _ => monic_X_sub_C y)
    rw [Polynomial.map_zero] at hQ
    exact hmon.ne_zero hQ.symm
  · rw [aeval_def, eval₂_eq_eval_map, hQ, hP, eval_prod]
    exact Finset.prod_eq_zero hxO (by simp)

end FiniteOrbitFixedElement
end G
end PadicSections
