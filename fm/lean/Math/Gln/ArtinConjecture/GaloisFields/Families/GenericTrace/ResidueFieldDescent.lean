import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.ReadingsDefs
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.EquationalCriterion
set_option autoImplicit false
set_option maxHeartbeats 800000
open TensorProduct

namespace ArtinGaloisProofs.GenericTraceDescent

theorem main (R : Type) [CommRing R] [IsDomain R] (A' : Type) [CommRing A'] [Algebra R A']
    [Algebra.Etale R A'] (P : Ideal R) [P.IsPrime] (ρ : A' →+* P.ResidueField)
    (hρ : ρ.comp (algebraMap R A') = algebraMap R P.ResidueField)
    (g z : A') (ζ : (⊥ : Ideal R).ResidueField) (hg : ρ g ≠ 0)
    (H : ∀ (L : Type) [Field L] (Y : A' →+* L) (ι : (⊥ : Ideal R).ResidueField →+* L),
      ι.comp (algebraMap R _) = Y.comp (algebraMap R A') → Y g ≠ 0 → Y z = ι ζ) :
    (∃ (L : Type) (_ : Field L) (Y : A' →+* L) (ι : (⊥ : Ideal R).ResidueField →+* L),
      ι.comp (algebraMap R _) = Y.comp (algebraMap R A') ∧ Y g ≠ 0) ∧
    ∃ s t : R, s ∉ P ∧ algebraMap R (⊥ : Ideal R).ResidueField t = ζ * algebraMap R _ s ∧
      ρ z * algebraMap R P.ResidueField s = algebraMap R P.ResidueField t := by
  classical
  let K := (⊥ : Ideal R).ResidueField
  let T := K ⊗[R] A'
  have hred : IsReduced T := Algebra.FormallyUnramified.isReduced_of_field K T
  let j : A' →+* T := (Algebra.TensorProduct.includeRight (R := R) (A := K) (B := A')).toRingHom
  let jl : K →+* T := (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := K) (B := A')).toRingHom
  have hcomp : jl.comp (algebraMap R K) = j.comp (algebraMap R A') := by
    ext r
    simp only [RingHom.coe_comp, Function.comp_apply, jl, j, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, AlgHom.commutes]
  have hj : Function.Injective j := by
    have h1 : ⇑j = (LinearMap.rTensor A' (Algebra.ofId R K).toLinearMap).comp
        (TensorProduct.lid R A').symm.toLinearMap := by
      funext x; simp [j]
    rw [h1]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _ (IsFractionRing.injective R K)).comp
      (TensorProduct.lid R A').symm.injective
  have hρr : ∀ r : R, ρ (algebraMap R A' r) = algebraMap R P.ResidueField r := fun r =>
    RingHom.congr_fun hρ r
  have hpt : ∀ (q : Ideal T) [q.IsPrime],
      ((algebraMap T q.ResidueField).comp j) g ≠ 0 →
      ((algebraMap T q.ResidueField).comp j) z = ((algebraMap T q.ResidueField).comp jl) ζ := by
    intro q _ hgq
    refine H q.ResidueField _ _ ?_ hgq
    rw [RingHom.comp_assoc, hcomp, ← RingHom.comp_assoc]
  have hgz : g ≠ 0 := by rintro rfl; exact hg (map_zero ρ)
  refine ⟨?_, ?_⟩
  · have hng : ¬ IsNilpotent (j g) := by
      intro hn
      exact hgz (hj (by rw [map_zero]; exact hn.eq_zero))
    rw [nilpotent_iff_mem_prime] at hng
    push_neg at hng
    obtain ⟨q, hq, hgq⟩ := hng
    refine ⟨q.ResidueField, inferInstance, (algebraMap T q.ResidueField).comp j,
      (algebraMap T q.ResidueField).comp jl, ?_, ?_⟩
    · rw [RingHom.comp_assoc, hcomp, ← RingHom.comp_assoc]
    · simpa [Ideal.algebraMap_residueField_eq_zero] using hgq
  · obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) ζ
    simp only at hab
    have hb0 : (b : R) ≠ 0 := nonZeroDivisors.coe_ne_zero b
    have hbK : algebraMap R K (b : R) ≠ 0 := by
      rw [Ne, ← map_zero (algebraMap R K)]
      exact fun h => hb0 (IsFractionRing.injective R K h)
    have hx0 : g * (algebraMap R A' b * z - algebraMap R A' a) = 0 := by
      apply hj
      rw [map_zero]
      apply IsReduced.eq_zero
      rw [nilpotent_iff_mem_prime]
      intro q hq
      by_cases hgq : j g ∈ q
      · rw [map_mul]; exact q.mul_mem_right _ hgq
      · have hgq' : ((algebraMap T q.ResidueField).comp j) g ≠ 0 := by
          simpa [Ideal.algebraMap_residueField_eq_zero] using hgq
        have hz := hpt q hgq'
        have hc : ∀ r : R, ((algebraMap T q.ResidueField).comp j) (algebraMap R A' r) =
            ((algebraMap T q.ResidueField).comp jl) (algebraMap R K r) := by
          intro r
          have := RingHom.congr_fun hcomp r
          simp only [RingHom.coe_comp, Function.comp_apply] at this ⊢
          rw [this]
        rw [← Ideal.algebraMap_residueField_eq_zero]
        have : ((algebraMap T q.ResidueField).comp j)
            (g * (algebraMap R A' b * z - algebraMap R A' a)) = 0 := by
          rw [map_mul, map_sub, map_mul, hc, hc, hz, ← map_mul, ← map_sub, mul_comm (algebraMap R K _),
            hab, sub_self, map_zero, mul_zero]
        simpa using this
    have hrel : ∑ i : Fin 2, (![(b : R), -a] i) • (![g * z, g] i) = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def]
      rw [← hx0]; simp only [map_neg]; ring
    obtain ⟨k, c, y, hxy, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := A')
      (f := ![(b : R), -a]) (x := ![g * z, g]) hrel
    have hex : ∃ i, c 1 i ∉ P := by
      by_contra hcon
      push_neg at hcon
      apply hg
      have h1 : g = ∑ j, c 1 j • y j := hxy 1
      rw [h1, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Algebra.smul_def, map_mul, hρr, Ideal.algebraMap_residueField_eq_zero.mpr (hcon i),
        zero_mul]
    obtain ⟨i, hi⟩ := hex
    have hbt : (b : R) * c 0 i = a * c 1 i := by
      have := hc i
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linear_combination this
    refine ⟨c 1 i, c 0 i, hi, ?_, ?_⟩
    · apply mul_left_cancel₀ hbK
      rw [← map_mul, hbt, map_mul, ← hab]; ring
    · have hgt : g * (z * algebraMap R A' (c 1 i) - algebraMap R A' (c 0 i)) = 0 := by
        apply (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A') b.2)
        simp only [Algebra.smul_def]
        have : algebraMap R A' (b : R) * (g * (z * algebraMap R A' (c 1 i) - algebraMap R A' (c 0 i)))
            = algebraMap R A' (c 1 i) * (g * (algebraMap R A' b * z - algebraMap R A' a)) +
              g * (algebraMap R A' (a * c 1 i) - algebraMap R A' (b * c 0 i)) := by
          simp only [map_mul]; ring
        rw [this, hx0, hbt, sub_self]; ring
      have := congrArg ρ hgt
      rw [map_mul, map_zero, map_sub, map_mul, hρr, hρr] at this
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hg)

end ArtinGaloisProofs.GenericTraceDescent
