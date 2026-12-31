import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Flatness.LocalFibrewiseCriterion
import Gln.Reciprocity.RegularWeight.Families.Patching.PowerSeriesFlatness

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinGaloisProofs.PowerSeriesExtensionFlat
open IsLocalRing

theorem ps_mem_map_C {A : Type} [CommRing A] (I : Ideal A) (hI : I.FG) (f : PowerSeries A)
    (hf : ∀ n, PowerSeries.coeff n f ∈ I) : f ∈ I.map (PowerSeries.C (R := A)) := by
  obtain ⟨s, rfl⟩ := hI
  have key : ∀ n, ∃ g : A → A, (∑ a ∈ s, g a * a) = PowerSeries.coeff n f := by
    intro n
    obtain ⟨g, -, hg⟩ := Submodule.mem_span_finset.1 (hf n)
    exact ⟨g, by simpa [smul_eq_mul] using hg⟩
  choose g hg using key
  have hfeq : f = ∑ a ∈ s, PowerSeries.C a * PowerSeries.mk (fun n => g n a) := by
    ext n
    simp only [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ← hg n]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [hfeq]
  exact Ideal.sum_mem _ fun a ha => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ha))

theorem ps_map_surj {A k : Type} [CommRing A] [CommRing k] (ψ : A →+* k) (h : Function.Surjective ψ) :
    Function.Surjective (PowerSeries.map ψ) := by
  intro g
  refine ⟨PowerSeries.mk fun n => Function.surjInv h (PowerSeries.coeff n g), ?_⟩
  ext n
  simp [Function.surjInv_eq h]

theorem maxIdeal_ps {A : Type} [CommRing A] [IsLocalRing A] (f : PowerSeries A) :
    f ∈ maximalIdeal (PowerSeries A) ↔ PowerSeries.constantCoeff f ∈ maximalIdeal A := by
  simp only [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]

theorem ps_constantCoeff_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (f : PowerSeries A) :
    PowerSeries.constantCoeff (PowerSeries.map φ f) = φ (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem ps_local {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) [IsLocalHom φ] : IsLocalHom (PowerSeries.map φ) := by
  refine ⟨fun f hf => ?_⟩
  rw [PowerSeries.isUnit_iff_constantCoeff] at hf ⊢
  rw [ps_constantCoeff_map] at hf
  exact IsLocalHom.map_nonunit _ hf

theorem map_maximalIdeal_powerSeries {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (φ : A →+* B) [IsLocalHom φ] (h : (maximalIdeal A).map φ = maximalIdeal B) :
    (maximalIdeal (PowerSeries A)).map (PowerSeries.map φ) = maximalIdeal (PowerSeries B) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, maxIdeal_ps, ps_constantCoeff_map, ← h]
    exact Ideal.mem_map_of_mem _ ((maxIdeal_ps f).1 hf)
  · intro g hg
    rw [maxIdeal_ps, ← h] at hg
    rw [PowerSeries.eq_X_mul_shift_add_const g]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ ?_) ?_
    · have hX : (PowerSeries.X : PowerSeries B) = PowerSeries.map φ PowerSeries.X := by simp
      rw [hX]
      exact Ideal.mem_map_of_mem _ ((maxIdeal_ps _).2 (by simp))
    · have hmm : ((maximalIdeal A).map φ).map (PowerSeries.C (R := B)) =
          ((maximalIdeal A).map (PowerSeries.C (R := A))).map (PowerSeries.map φ) := by
        rw [Ideal.map_map, Ideal.map_map]
        congr 1
        ext a : 1
        simp
      have h1 := Ideal.mem_map_of_mem (PowerSeries.C (R := B)) hg
      rw [hmm] at h1
      refine Ideal.map_mono ?_ h1
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, maxIdeal_ps]
      simpa using ha

theorem ps_quot {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] (J : Ideal (PowerSeries B))
    (hJ : J = (maximalIdeal B).map (PowerSeries.C (R := B))) :
    ∃ e : PowerSeries B ⧸ J →+* PowerSeries (ResidueField B), Function.Bijective e ∧
      ∀ f, e (Ideal.Quotient.mk J f) = PowerSeries.map (residue B) f := by
  have hle : J ≤ RingHom.ker (PowerSeries.map (residue B)) := by
    rw [hJ, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    simp [(residue_eq_zero_iff a).2 ha]
  refine ⟨Ideal.Quotient.lift J (PowerSeries.map (residue B)) hle, ⟨?_, ?_⟩, fun f => rfl⟩
  · apply RingHom.lift_injective_of_ker_le_ideal
    intro f hf
    rw [hJ]
    apply ps_mem_map_C _ (IsNoetherian.noetherian _)
    intro n
    rw [RingHom.mem_ker] at hf
    have := congrArg (PowerSeries.coeff n) hf
    simp only [PowerSeries.coeff_map, map_zero] at this
    exact (residue_eq_zero_iff _).1 this
  · exact Ideal.Quotient.lift_surjective_of_surjective _ _ (ps_map_surj _ residue_surjective)

theorem ps_field_flat {k k' : Type} [Field k] [Field k'] (ψ : k →+* k') : (PowerSeries.map ψ).Flat := by
  letI := (PowerSeries.map ψ).toAlgebra
  have hinj : Function.Injective (PowerSeries.map ψ) := PowerSeries.map_injective ψ ψ.injective
  haveI : Module.IsTorsionFree (PowerSeries k) (PowerSeries k') := by
    refine ⟨fun r hr m m' hmm => ?_⟩
    have hr0 : PowerSeries.map ψ r ≠ 0 := fun h0 => hr.ne_zero (hinj (by rw [h0, map_zero]))
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] at hmm
    exact mul_left_cancel₀ hr0 hmm
  show Module.Flat (PowerSeries k) (PowerSeries k')
  infer_instance

end ArtinGaloisProofs.PowerSeriesExtensionFlat
