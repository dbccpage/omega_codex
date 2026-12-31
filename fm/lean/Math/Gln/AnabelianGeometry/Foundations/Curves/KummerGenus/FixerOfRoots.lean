import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.RootStatements
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.CharactersSeparate
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.LayerDivisors
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.UnramifiedKummer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceBelow

noncomputable section

namespace PadicSections
namespace G

open B

theorem fixingRootsMemUnramifiedKernel_holds : FixingRootsMemUnramifiedKernel := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hs S hC hGrp O hO hIn N hN m f hd hspan y hy σ hσ hfix
  obtain ⟨hLf, -, -, -, hAc, hLA⟩ := hC
  have hlk : (l : k₁) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff k₁ p l).1 h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 this)
  have hb : twBase k₁ L A l := ⟨inferInstance, hLf, hAc, hLA, hl, hlk⟩
  haveI : IsGalois L (twT k₁ L A l (Set.range S)) := twT_isGalois k₁ L A l (Set.range S)
  obtain ⟨z, hz⟩ := exists_compatible_primitive_roots (k := k₁) hl hlk
  have e : IntermediateField.fixedField (grdOneH N) = N := InfiniteGalois.fixedField_fixingSubgroup N
  have hHo : IsOpen (grdOneH N : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) :=
    IntermediateField.fixingSubgroup_isOpen N
  have hGa := hGrp.1
  change σ ∈ powerCommutatorClosureWith l (grdOneH N)
    {x | x ∈ grdOneH N ∧ ∃ W : towerPlace k₁ L A l (Set.range S), x ∈ twStab W}
  generalize grdOneH N = H at e hσ hHo ⊢
  subst e
  have hc0 := hGa H hHo
  haveI hf0 : Finite {χ : H →* Multiplicative (ZMod l) | IsOpen (χ.ker : Set H)} :=
    Nat.finite_of_card_ne_zero (by rw [hc0]; exact pow_ne_zero _ hl.ne_zero)
  have hfin : Finite {χ : H →* Multiplicative (ZMod l) // IsOpen (χ.ker : Set H) ∧ ∀ x : H,
      (x : towerGaloisGroup₂ k₁ L A l (Set.range S)) ∈
        {x | x ∈ H ∧ ∃ W : towerPlace k₁ L A l (Set.range S), x ∈ twStab W} → χ x = 1} := by
    refine Finite.of_injective (β := {χ : H →* Multiplicative (ZMod l) |
      IsOpen (χ.ker : Set H)}) (fun χ => ⟨χ.1, χ.2.1⟩) ?_
    intro a b hab
    simp only [Subtype.mk.injEq] at hab
    exact Subtype.ext hab
  refine GrdOne2A0Sep_mem l hl H hHo _ (fun x hx => hx.1) hfin σ hσ ?_
  intro χ hχo hχX
  let eqv : Multiplicative (ZMod l) ≃* Multiplicative (ZMod (l ^ 1)) :=
    (ZMod.ringEquivCongr (pow_one l).symm).toAddEquiv.toMultiplicative
  let χ1 : H →* Multiplicative (ZMod (l ^ 1)) := eqv.toMonoidHom.comp χ
  have hχ1 : ∀ x, χ1 x = 1 ↔ χ x = 1 := fun x => by
    change eqv (χ x) = 1 ↔ χ x = 1
    exact (MulEquiv.map_eq_one_iff eqv)
  have hker : χ1.ker = χ.ker := by
    ext x; rw [MonoidHom.mem_ker, MonoidHom.mem_ker]; exact hχ1 x
  have hχ1o : IsOpen (χ1.ker : Set H) := by rw [hker]; exact hχo
  have hK := towerKummerTheory_holds k₁ L A l (Set.range S) hb z hz H hHo 1
  letI := layerConstantAlgebra H
  obtain ⟨F, hFmem, hFrel⟩ := hK.2.1 χ1 hχ1o
  obtain ⟨y0, hy0⟩ := hK.1 F hFmem
  have hF0 : ((F : towerLayerField H) : IntermediateField.fixedField H) ≠ 0 := F.ne_zero
  have hmem' : Units.mk0 ((F : towerLayerField H) : IntermediateField.fixedField H) hF0 ∈
      twUSet k₁ (towerLayerField H) (layerPlaces₂ H) (l ^ 1) := by
    rw [Units.mk0_val]; exact hFmem
  have hunr := (UnramifiedKummerCharacter.unramified_kummer_character l (Set.range S) inferInstance hLf hAc hLA hl hlk z hz H hHo
    _ hF0 hmem' χ1 hFrel).1 (fun W x hx => (hχ1 x).2 (hχX x ⟨x.2, W, hx⟩))
  obtain ⟨D, hD, -⟩ := hFmem
  have hDl : ∀ V, (l : ℤ) ∣ D V := layerConstantsChange_div _ _ l D hD hunr
  obtain ⟨c, hc⟩ := hspan F ⟨D, hD, hDl⟩
  obtain ⟨h, hh⟩ := hc
  have hy0' : y0 ^ l = (((F : towerLayerField H) : IntermediateField.fixedField H) :
      twT k₁ L A l (Set.range S)) := by rw [← hy0, pow_one]
  have hyi0 : ∀ i, y i ≠ 0 := by
    intro i h0
    have h1 := hy i
    rw [h0, zero_pow hl.ne_zero] at h1
    apply (f i).ne_zero
    exact_mod_cast h1.symm
  have hy00 : y0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow hl.ne_zero] at hy0'
    apply hF0
    exact_mod_cast hy0'.symm
  have hP0 : (∏ i, y i ^ c i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (hyi0 i))
  have hh1 : ((h : IntermediateField.fixedField H)) ^ l =
      ((F : towerLayerField H) : IntermediateField.fixedField H) *
        ∏ i, ((f i : IntermediateField.fixedField H)) ^ c i := by
    have := congrArg Units.val hh
    simpa [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.coe_prod] using this
  have hhT : (((h : IntermediateField.fixedField H) : twT k₁ L A l (Set.range S))) ^ l =
      (((F : towerLayerField H) : IntermediateField.fixedField H) : twT k₁ L A l (Set.range S)) *
        ∏ i, (((f i : IntermediateField.fixedField H) : twT k₁ L A l (Set.range S))) ^ c i := by
    have := congrArg (fun x : IntermediateField.fixedField H => (x : twT k₁ L A l (Set.range S))) hh1
    simpa using this
  have key : (y0 * ∏ i, y i ^ c i) ^ l =
      (((h : IntermediateField.fixedField H) : twT k₁ L A l (Set.range S))) ^ l := by
    rw [hhT, mul_pow, hy0', ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← pow_mul, mul_comm, pow_mul, hy i]
  have hh0 : (((h : IntermediateField.fixedField H) : twT k₁ L A l (Set.range S))) ≠ 0 := by
    intro h0
    apply h.ne_zero
    exact_mod_cast h0
  have hζ : IsPrimitiveRoot (algebraMap L (twT k₁ L A l (Set.range S)) (algebraMap k₁ L (z 1))) l := by
    have h1 := (hz 1).1
    rw [pow_one] at h1
    exact h1.map_of_injective
      ((algebraMap L (twT k₁ L A l (Set.range S))).comp (algebraMap k₁ L)).injective
  have hw : (y0 * (∏ i, y i ^ c i) *
      (((h : IntermediateField.fixedField H) : twT k₁ L A l (Set.range S)))⁻¹) ^ l = 1 := by
    rw [mul_pow, key, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hh0)]
  haveI : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hw
  have hσζ : σ ((algebraMap L (twT k₁ L A l (Set.range S)) (algebraMap k₁ L (z 1))) ^ j) =
      (algebraMap L (twT k₁ L A l (Set.range S)) (algebraMap k₁ L (z 1))) ^ j := by
    rw [map_pow, AlgEquiv.commutes]
  have hσh : σ (((h : IntermediateField.fixedField H) : twT k₁ L A l (Set.range S))) =
      (((h : IntermediateField.fixedField H) : twT k₁ L A l (Set.range S))) :=
    ((IntermediateField.mem_fixedField_iff _ _).1 (h : IntermediateField.fixedField H).2) σ hσ
  have hσP : σ (∏ i, y i ^ c i) = ∏ i, y i ^ c i := by
    rw [map_prod]
    exact Finset.prod_congr rfl (fun i _ => by rw [map_pow, hfix i])
  have hyP : y0 * ∏ i, y i ^ c i =
      (algebraMap L (twT k₁ L A l (Set.range S)) (algebraMap k₁ L (z 1))) ^ j *
        (((h : IntermediateField.fixedField H) : twT k₁ L A l (Set.range S))) := by
    rw [hj, inv_mul_cancel_right₀ hh0]
  have hσy0 : σ y0 = y0 := by
    have h1 : σ (y0 * ∏ i, y i ^ c i) = y0 * ∏ i, y i ^ c i := by
      rw [hyP, map_mul, hσζ, hσh]
    rw [map_mul, hσP] at h1
    exact mul_right_cancel₀ hP0 h1
  exact (hχ1 _).1 ((KummerCharacterVanishing.fix hl hz hFrel hy0 hy00 ⟨σ, hσ⟩).2 hσy0)

end G
end PadicSections
