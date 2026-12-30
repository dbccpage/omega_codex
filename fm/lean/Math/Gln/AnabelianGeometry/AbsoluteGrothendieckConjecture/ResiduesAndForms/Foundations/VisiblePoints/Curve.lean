import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Main
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.PID

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem curve_withBot_eq_one (x : WithBot ℕ∞) (h0 : 0 ≤ x) (h1 : x ≤ 1) (hne : x ≠ 0) :
    x = 1 := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact absurd h1 (by decide)
    | coe n =>
      have h1' : n ≤ 1 := by exact_mod_cast h1
      have hne' : n ≠ 0 := by intro h; exact hne (by simp [h])
      have : n = 1 := by omega
      simp [this]

theorem curve_dim_one_of_integral {B A : Type*} [CommRing B] [IsDomain B] [Ring.KrullDimLE 1 B]
    (hB : ¬ IsField B) [CommRing A] [IsDomain A] (φ : B →+* A) (hinj : Function.Injective φ)
    (hint : φ.IsIntegral) : ringKrullDim A = 1 := by
  letI := φ.toAlgebra
  haveI : Algebra.IsIntegral B A := ⟨hint⟩
  have hA : Ring.KrullDimLE 1 A := Ring.KrullDimLE.mk₁' fun I hI hP => by
    have := hP
    have h1 : I.comap (algebraMap B A) ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot B hI
    haveI : (I.comap (algebraMap B A)).IsPrime := Ideal.comap_isPrime _ _
    exact Ideal.IsIntegral.isMaximal_of_isMaximal_comap I
      (Ideal.IsPrime.isMaximal_of_ne_bot inferInstance h1)
  have hle : ringKrullDim A ≤ 1 := by
    have := Ring.krullDimLE_iff.mp hA
    exact_mod_cast this
  have hne : ringKrullDim A ≠ 0 := by
    intro h
    haveI : Ring.KrullDimLE 0 A := ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr h
    exact hB (isField_of_isIntegral_of_isField hinj Ring.KrullDimLE.isField_of_isDomain)
  exact curve_withBot_eq_one _ ringKrullDim_nonneg_of_nontrivial hle hne

theorem ringKrullDim_mvPolynomial_fin_one (K : Type) [Field K] :
    ringKrullDim (MvPolynomial (Fin 1) K) = 1 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

theorem curve_card_le_trdeg {K HH A : Type} [Field K] [Field HH] [Algebra K HH] [CommRing A]
    [Algebra K A] (F : IntermediateField K HH) (ι : A →ₐ[K] HH) (hι : Function.Injective ι)
    (hmemF : ∀ a, ι a ∈ F) {s : ℕ} (g : MvPolynomial (Fin s) K →ₐ[K] A)
    (hg : Function.Injective g) : (s : Cardinal) ≤ Algebra.trdeg K F := by
  let t : Fin s → F := fun i => ⟨ι (g (X i)), hmemF _⟩
  have hcomp : (ι.comp g) = aeval (fun i => ι (g (X i))) := by
    apply MvPolynomial.algHom_ext; intro i; simp
  have hindH : AlgebraicIndependent K (fun i => ι (g (X i))) := by
    rw [algebraicIndependent_iff_injective_aeval, ← hcomp]
    exact hι.comp hg
  have hind : AlgebraicIndependent K t :=
    AlgebraicIndependent.of_comp (F.val) (by exact hindH)
  have := hind.cardinalMk_le_trdeg
  rwa [Cardinal.mk_fin] at this

theorem curve_trdeg_zero {K HH A : Type} [Field K] [Field HH] [Algebra K HH] [CommRing A]
    [Algebra K A] [Algebra.IsIntegral K A] {n : ℕ} (v : Fin n → HH) (ι : A →ₐ[K] HH)
    (hv : ∀ j, ∃ a, ι a = v j) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range v)) = 0 := by
  have hvint : ∀ x ∈ Set.range v, IsIntegral K x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨a, ha⟩ := hv j
    rw [← ha]
    exact (Algebra.IsIntegral.isIntegral a).map ι
  haveI := IntermediateField.isAlgebraic_adjoin hvint
  exact trdeg_eq_zero

theorem curve_integral_of_fin0 {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (g : MvPolynomial (Fin 0) K →ₐ[K] A) (hgi : g.toRingHom.IsIntegral) :
    Algebra.IsIntegral K A := by
  let _ := g.toRingHom.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin 0) K) A :=
    IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  haveI : Algebra.IsIntegral (MvPolynomial (Fin 0) K) A := ⟨hgi⟩
  haveI : Algebra.IsIntegral K (MvPolynomial (Fin 0) K) := ⟨fun P => by
    rw [MvPolynomial.eq_C_of_isEmpty P]; exact isIntegral_algebraMap⟩
  exact Algebra.IsIntegral.trans (MvPolynomial (Fin 0) K)

theorem curve_dim_eq_one {K HH : Type} [Field K] [Field HH] [Algebra K HH] {n : ℕ}
    (v : Fin n → HH) (htr : Algebra.trdeg K (IntermediateField.adjoin K (Set.range v)) = 1) :
    ringKrullDim (MvPolynomial (Fin n) K ⧸ RingHom.ker (aeval v : MvPolynomial (Fin n) K →ₐ[K] HH))
      = 1 := by
  haveI : (RingHom.ker (aeval v : MvPolynomial (Fin n) K →ₐ[K] HH)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨s, -, g, hg, hgi⟩ := exists_integral_inj_algHom_of_quotient
    (RingHom.ker (aeval v : MvPolynomial (Fin n) K →ₐ[K] HH)) (RingHom.ker_ne_top _)
  have hι := Ideal.kerLiftAlg_injective (aeval v : MvPolynomial (Fin n) K →ₐ[K] HH)
  have hmemF : ∀ a, Ideal.kerLiftAlg (aeval v : MvPolynomial (Fin n) K →ₐ[K] HH) a ∈
      IntermediateField.adjoin K (Set.range v) := by
    intro a
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.kerLiftAlg_mk]
    apply IntermediateField.algebra_adjoin_le_adjoin K (Set.range v)
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  have hs : s ≤ 1 := by
    have := curve_card_le_trdeg _ _ hι hmemF g hg
    rw [htr] at this
    exact_mod_cast this
  have hs0 : s ≠ 0 := by
    rintro rfl
    haveI := curve_integral_of_fin0 g hgi
    have h0 := curve_trdeg_zero v (Ideal.kerLiftAlg (aeval v : MvPolynomial (Fin n) K →ₐ[K] HH))
      (fun j => ⟨Ideal.Quotient.mk _ (X j), by rw [Ideal.kerLiftAlg_mk]; simp⟩)
    rw [htr] at h0
    exact one_ne_zero h0
  obtain rfl : s = 1 := by omega
  haveI : Ring.KrullDimLE 1 (MvPolynomial (Fin 1) K) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_mvPolynomial_fin_one]; rfl
  have hnf : ¬ IsField (MvPolynomial (Fin 1) K) := by
    intro hF
    have := ringKrullDim_eq_zero_of_isField hF
    rw [ringKrullDim_mvPolynomial_fin_one] at this
    exact one_ne_zero this
  exact curve_dim_one_of_integral hnf g.toRingHom hg hgi

theorem visiblePointClosureIsCurve_thm (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH]
    [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
    (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x) (y : Y) :
    ringKrullDim (MvPolynomial (Fin (d + 1)) K ⧸
      RingHom.ker (eval₂Hom (extensionConstHom K d HH) (u y))) = 1 := by
  letI : Algebra K HH := (extensionConstHom K d HH).toAlgebra
  have htr := pointFieldTranscendenceDegreeOne_holds K hK d HH D' Y u M Γ x h (fun _ => rfl) y
  exact curve_dim_eq_one (u y) htr

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
