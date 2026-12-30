import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.IntegralOverGauss
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.IntegralityStatements
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.ValueFiniteness

noncomputable section

namespace PadicSections
namespace G

open Polynomial IntermediateField IntermediateField.algebraAdjoinAdjoin

theorem aeval_mem_valuationRingAdjoinSubring {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] (O : ValuationSubring k₁)
    (z : L) (Q : k₁[X]) (hQ : ∀ i, Q.coeff i ∈ O) : aeval z Q ∈ valuationRingAdjoinSubring O z := by
  rw [aeval_eq_sum_range]
  refine sum_mem (fun i _ => ?_)
  rw [Algebra.smul_def]
  have h1 : algebraMap k₁ L (Q.coeff i) ∈ valuationRingAdjoinSubring O z :=
    Subring.subset_closure (Set.mem_union_left _ ⟨⟨_, hQ i⟩, rfl⟩)
  have h2 : z ∈ valuationRingAdjoinSubring O z := Subring.subset_closure (Set.mem_union_right _ rfl)
  exact Subring.mul_mem _ h1 (Subring.pow_mem _ h2 _)

theorem GrdNineBIntC_content {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (z : L) (W : ValuationSubring L) (hW : GrdGauss O z W) (Q : k₁[X])
    (hQW : aeval z Q ∈ W) : ∀ i, Q.coeff i ∈ O := by
  by_cases hQ0 : Q = 0
  · intro i; rw [hQ0, coeff_zero]; exact O.zero_mem
  obtain ⟨c, hc, hc1, hc2⟩ := exists_content_normalize_coeff_valuation_one O Q hQ0
  have hu := hW.2 _ hc1 hc2
  have e : aeval z Q = algebraMap k₁ L c * aeval z (C c⁻¹ * Q) := by
    rw [map_mul, aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  have hcO : c ∈ O := by
    have h1 := (W.valuation_le_one_iff _).2 hQW
    rw [e, map_mul, hu, mul_one, W.valuation_le_one_iff] at h1
    have h2 : c ∈ W.comap (algebraMap k₁ L) := h1
    rwa [hW.1] at h2
  intro i
  have h3 : Q.coeff i = c * (C c⁻¹ * Q).coeff i := by
    rw [coeff_C_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [h3]; exact O.mul_mem _ _ hcO (hc1 i)

theorem GrdNineBIntC_main {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] (O : ValuationSubring k₁)
    (z : L) (hT : Transcendental k₁ z) (W : ValuationSubring L) (hW : GrdGauss O z W) (b : L)
    (hbA : b ∈ adjoinIntegralClosure (k₁ := k₁) z) (hb : b ∈ gaussIntegralFunctions O z) :
    ∃ (m : ℕ) (s : Fin m → L), (∀ j, s j ∈ valuationRingAdjoinSubring O z) ∧ b ^ m + ∑ j, s j * b ^ (j : ℕ) = 0 := by
  classical
  let A := Algebra.adjoin k₁ ({z} : Set L)
  let e : k₁[X] ≃+* A := (Polynomial.algEquivOfTranscendental k₁ z hT).toRingEquiv
  let i1 : Algebra k₁[X] k₁⟮z⟯ := ((algebraMap A k₁⟮z⟯).comp e.symm.symm.toRingHom).toAlgebra
  have : IsFractionRing k₁[X] k₁⟮z⟯ :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S := k₁⟮z⟯) (h := e.symm)).1 inferInstance
  let i2 : Algebra k₁[X] L := ((algebraMap A L).comp e.toRingHom).toAlgebra
  have : IsScalarTower k₁[X] k₁⟮z⟯ L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have he : ∀ p : k₁[X], algebraMap k₁[X] L p = aeval z p := fun p =>
    (Polynomial.aeval_algHom_apply A.val _ p).symm
  have hbX : IsIntegral k₁[X] b :=
    GrdNineBIntB_lift e.toRingHom e.surjective (RingHom.ext fun _ => rfl) hbA
  have hM1 := minpoly.isIntegrallyClosed_eq_field_fractions' k₁⟮z⟯ hbX
  let Oz : ValuationSubring k₁⟮z⟯ := W.comap (algebraMap k₁⟮z⟯ L)
  let i3 : Algebra Oz L := ((algebraMap k₁⟮z⟯ L).comp (algebraMap Oz k₁⟮z⟯)).toAlgebra
  have : IsScalarTower Oz k₁⟮z⟯ L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hbR := GrdNineBIntB_int O z W hW b hb
  let φ : Oz →+* (W.toSubring ⊓ (IntermediateField.adjoin k₁ {z}).toSubalgebra.toSubring : Subring L) :=
    RingHom.codRestrict ((algebraMap k₁⟮z⟯ L).comp (algebraMap Oz k₁⟮z⟯)) _
      (fun x => Subring.mem_inf.2 ⟨x.2, ((x : k₁⟮z⟯)).2⟩)
  have hφ : Function.Surjective φ := by
    rintro ⟨r, hr⟩
    obtain ⟨hrW, hrK⟩ := Subring.mem_inf.1 hr
    exact ⟨⟨⟨r, hrK⟩, hrW⟩, rfl⟩
  have hbOz : IsIntegral Oz b := GrdNineBIntB_lift φ hφ (RingHom.ext fun _ => rfl) hbR
  have hM2 := minpoly.isIntegrallyClosed_eq_field_fractions' k₁⟮z⟯ hbOz
  set M := minpoly k₁⟮z⟯ b with hMdef
  have hMm : M.Monic := minpoly.monic hbX.tower_top
  have hMb : aeval b M = 0 := minpoly.aeval _ _
  have hcoef : ∀ n, ((M.coeff n : k₁⟮z⟯) : L) ∈ valuationRingAdjoinSubring O z := by
    intro n
    have h1 : M.coeff n = algebraMap k₁[X] k₁⟮z⟯ ((minpoly k₁[X] b).coeff n) := by
      rw [hM1, coeff_map]
    have h2 : M.coeff n = algebraMap Oz k₁⟮z⟯ ((minpoly Oz b).coeff n) := by rw [hM2, coeff_map]
    have hL1 : ((M.coeff n : k₁⟮z⟯) : L) = aeval z ((minpoly k₁[X] b).coeff n) := by
      rw [h1, ← IntermediateField.algebraMap_apply, ← IsScalarTower.algebraMap_apply, he]
    have hW1 : ((M.coeff n : k₁⟮z⟯) : L) ∈ W := by rw [h2]; exact ((minpoly Oz b).coeff n).2
    rw [hL1] at hW1 ⊢
    exact aeval_mem_valuationRingAdjoinSubring O z _ (GrdNineBIntC_content O z W hW _ hW1)
  refine ⟨M.natDegree, fun j => ((M.coeff j : k₁⟮z⟯) : L), fun j => hcoef j, ?_⟩
  have h := hMb
  rw [hMm.as_sum, map_add, map_sum] at h
  simp only [map_pow, aeval_X, map_mul, aeval_C, IntermediateField.algebraMap_apply] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => ((M.coeff j : k₁⟮z⟯) : L) * b ^ j)]
  exact h
