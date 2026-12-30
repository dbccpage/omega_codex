import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.AffineBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupExistence
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupUnique
import Gln.AlgebraicGeometry.Resolution.Blowup.ReesGrading

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

universe u v

def coordIdeal (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) : Ideal (MvPolynomial σ R) :=
  Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ))

theorem coordIdeal_eq_span (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) :
    coordIdeal R S = Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ)) := rfl

theorem X_mem_coordIdeal (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) {i : σ}
    (hi : i ∈ S) : (MvPolynomial.X i : MvPolynomial σ R) ∈ coordIdeal R S :=
  Ideal.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩

def coordGen (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) (i : σ) (hi : i ∈ S) :
    ↥(coordIdeal R S) :=
  ⟨MvPolynomial.X i, X_mem_coordIdeal R S hi⟩

@[simp] theorem coordGen_coe (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) (i : σ)
    (hi : i ∈ S) :
    ((coordGen R S i hi : ↥(coordIdeal R S)) : MvPolynomial σ R) = MvPolynomial.X i := rfl

private theorem reesGen_mem_of_span {A : Type u} [CommRing A] (s : Set A)
    (P : Ideal ↥(reesAlgebra (Ideal.span s)))
    (hP : ∀ y ∈ s, ∀ hy : y ∈ Ideal.span s, reesGen (Ideal.span s) ⟨y, hy⟩ ∈ P)
    (a : ↥(Ideal.span s)) : reesGen (Ideal.span s) a ∈ P := by
  obtain ⟨r, hr⟩ := a
  induction hr using Submodule.span_induction with
  | mem x hx => exact hP x hx _
  | zero =>
      have e : reesGen (Ideal.span s) (0 : ↥(Ideal.span s)) = 0 := by
        apply Subtype.ext
        simp [reesGen_coe]
      show reesGen (Ideal.span s) (0 : ↥(Ideal.span s)) ∈ P
      rw [e]
      exact P.zero_mem
  | add x y hx hy ihx ihy =>
      have e : reesGen (Ideal.span s) ((⟨x, hx⟩ : ↥(Ideal.span s)) + ⟨y, hy⟩)
          = reesGen (Ideal.span s) ⟨x, hx⟩ + reesGen (Ideal.span s) ⟨y, hy⟩ := by
        apply Subtype.ext
        simp [reesGen_coe]
      show reesGen (Ideal.span s) ((⟨x, hx⟩ : ↥(Ideal.span s)) + ⟨y, hy⟩) ∈ P
      rw [e]
      exact P.add_mem ihx ihy
  | smul c x hx ih =>
      have e : reesGen (Ideal.span s) (c • (⟨x, hx⟩ : ↥(Ideal.span s)))
          = c • reesGen (Ideal.span s) ⟨x, hx⟩ := by
        apply Subtype.ext
        simp [reesGen_coe, Polynomial.smul_monomial, smul_eq_mul]
      show reesGen (Ideal.span s) (c • (⟨x, hx⟩ : ↥(Ideal.span s))) ∈ P
      rw [e, Algebra.smul_def]
      exact Ideal.mul_mem_left P _ ih

private theorem reesGen_mem_homogeneousIdeal_of_span {A : Type u} [CommRing A] (s : Set A)
    (P : HomogeneousIdeal (reesGrading (Ideal.span s)))
    (hP : ∀ y ∈ s, ∀ hy : y ∈ Ideal.span s, reesGen (Ideal.span s) ⟨y, hy⟩ ∈ P)
    (a : ↥(Ideal.span s)) : reesGen (Ideal.span s) a ∈ P :=
  reesGen_mem_of_span s P.toIdeal (fun y hy hy2 => hP y hy hy2) a

theorem iSup_opensRange_affineBlowupChart_coordGen (R : Type u) [CommRing R] {σ : Type v}
    (S : Finset σ) :
    (⨆ i : ↥S, Scheme.Hom.opensRange
        (affineBlowupChart (coordIdeal R S) (coordGen R S i.1 i.2)))
      = (⊤ : (affineBlowup (coordIdeal R S)).Opens) := by
  refine le_antisymm le_top ?_
  rw [SetLike.le_def]
  intro x _
  have hxtop : x ∈ (⨆ a : ↥(coordIdeal R S),
      Proj.basicOpen (reesGrading (coordIdeal R S)) (reesGen (coordIdeal R S) a)) := by
    rw [iSup_proj_basicOpen_reesGen_eq_top]
    trivial
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hxtop
  by_contra hxn
  refine (Proj.mem_basicOpen ..).mp ha ?_
  refine reesGen_mem_homogeneousIdeal_of_span
    ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ)) _ ?_ a
  intro y hy hy2
  obtain ⟨i, hiS, rfl⟩ := hy
  by_contra hcon
  refine hxn (TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, Finset.mem_coe.mp hiS⟩, ?_⟩)
  rw [opensRange_affineBlowupChart]
  exact (Proj.mem_basicOpen ..).mpr hcon

theorem mvPolynomial_X_mem_nonZeroDivisors (R : Type u) [CommRing R] {σ : Type v} (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R) ∈ nonZeroDivisors (MvPolynomial σ R) := by
  have key : ∀ x : MvPolynomial σ R, x * MvPolynomial.X i = 0 → x = 0 := by
    intro x hx
    ext m
    have h := MvPolynomial.coeff_mul_X m i x
    rw [hx, MvPolynomial.coeff_zero] at h
    simp [← h]
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩

def chartSubst (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ) (s : σ) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval fun i =>
    if i ∈ S ∧ i ≠ s then (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s
    else MvPolynomial.X i

theorem chartSubst_X (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ)
    (s : σ) (i : σ) :
    chartSubst R S s (MvPolynomial.X i) =
      if i ∈ S ∧ i ≠ s then (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s
      else MvPolynomial.X i :=
  MvPolynomial.aeval_X _ i

@[simp] theorem chartSubst_X_of_mem (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) {i : σ} (hi : i ∈ S) (hne : i ≠ s) :
    chartSubst R S s (MvPolynomial.X i) =
      (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s := by
  rw [chartSubst_X, if_pos ⟨hi, hne⟩]

@[simp] theorem chartSubst_X_self (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) :
    chartSubst R S s (MvPolynomial.X s) = (MvPolynomial.X s : MvPolynomial σ R) := by
  rw [chartSubst_X, if_neg]
  rintro ⟨-, h⟩
  exact h rfl

@[simp] theorem chartSubst_X_of_not (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) {i : σ} (h : ¬ (i ∈ S ∧ i ≠ s)) :
    chartSubst R S s (MvPolynomial.X i) = (MvPolynomial.X i : MvPolynomial σ R) := by
  rw [chartSubst_X, if_neg h]

theorem chartSubst_C (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (r : R) :
    chartSubst R S s (MvPolynomial.C r) = (MvPolynomial.C r : MvPolynomial σ R) := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (chartSubst R S s).commutes r

theorem map_coordIdeal_chartSubst (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    Ideal.map (chartSubst R S s).toRingHom (coordIdeal R S)
      = Ideal.span {(MvPolynomial.X s : MvPolynomial σ R)} := by
  apply le_antisymm
  · rw [coordIdeal_eq_span, Ideal.map_span, Ideal.span_le]
    rintro y ⟨x, ⟨i, hi, rfl⟩, rfl⟩
    show (chartSubst R S s).toRingHom (MvPolynomial.X i) ∈
      Ideal.span {(MvPolynomial.X s : MvPolynomial σ R)}
    by_cases h : i ∈ S ∧ i ≠ s
    · rw [show (chartSubst R S s).toRingHom (MvPolynomial.X i)
          = (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s from
        chartSubst_X_of_mem R S s h.1 h.2]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · have hieq : i = s := by
        by_contra hne
        exact h ⟨Finset.mem_coe.mp hi, hne⟩
      rw [show (chartSubst R S s).toRingHom (MvPolynomial.X i)
          = (MvPolynomial.X i : MvPolynomial σ R) from chartSubst_X_of_not R S s h, hieq]
      exact Ideal.mem_span_singleton_self _
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have h1 : (MvPolynomial.X s : MvPolynomial σ R) ∈ coordIdeal R S := X_mem_coordIdeal R S hs
    have h2 := Ideal.mem_map_of_mem ((chartSubst R S s).toRingHom) h1
    rw [show (chartSubst R S s).toRingHom (MvPolynomial.X s)
        = (MvPolynomial.X s : MvPolynomial σ R) from chartSubst_X_self R S s] at h2
    exact h2

private theorem reesDegZeroEquiv_coe_algebraMap {A : Type u} [CommRing A] (I : Ideal A) (r : A) :
    ((reesDegZeroEquiv I r : ↥(reesGrading I 0)) : ↥(reesAlgebra I))
      = algebraMap A ↥(reesAlgebra I) r := by
  apply Subtype.ext
  rw [reesDegZeroEquiv_coe_coe]
  simp [Polynomial.C_eq_algebraMap]

private def coordReesLift (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ↥(reesAlgebra (coordIdeal R S)) →+* MvPolynomial σ R :=
  reesLift (coordIdeal R S) (chartSubst R S s).toRingHom (MvPolynomial.X s)
    (map_coordIdeal_chartSubst R S s hs) (mvPolynomial_X_mem_nonZeroDivisors R s)

private theorem coordReesLift_algebraMap (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : MvPolynomial σ R) :
    coordReesLift R S s hs (algebraMap (MvPolynomial σ R) ↥(reesAlgebra (coordIdeal R S)) r)
      = chartSubst R S s r :=
  reesLift_algebraMap (coordIdeal R S) (chartSubst R S s).toRingHom (MvPolynomial.X s)
    (map_coordIdeal_chartSubst R S s hs) (mvPolynomial_X_mem_nonZeroDivisors R s) r

private theorem coordReesLift_reesGen (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    coordReesLift R S s hs (reesGen (coordIdeal R S) (coordGen R S s hs)) = 1 :=
  reesLift_reesGen (coordIdeal R S) (chartSubst R S s).toRingHom (MvPolynomial.X s)
    (map_coordIdeal_chartSubst R S s hs) (mvPolynomial_X_mem_nonZeroDivisors R s)
    (coordGen R S s hs) (by rw [coordGen_coe]; exact chartSubst_X_self R S s)

private theorem coordReesLift_isUnit (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ∀ y : ↥(Submonoid.powers (reesGen (coordIdeal R S) (coordGen R S s hs))),
      IsUnit (coordReesLift R S s hs (y : ↥(reesAlgebra (coordIdeal R S)))) := by
  rintro ⟨y, n, rfl⟩
  show IsUnit (coordReesLift R S s hs
    ((reesGen (coordIdeal R S) (coordGen R S s hs)) ^ n))
  rw [map_pow, coordReesLift_reesGen, one_pow]
  exact isUnit_one

private def reesValHom {A : Type u} [CommRing A] (I : Ideal A) (a : ↥I) :
    HomogeneousLocalization.Away (reesGrading I) (reesGen I a) →+*
      Localization (Submonoid.powers (reesGen I a)) :=
  algebraMap (HomogeneousLocalization.Away (reesGrading I) (reesGen I a))
    (Localization (Submonoid.powers (reesGen I a)))

private theorem reesValHom_apply {A : Type u} [CommRing A] (I : Ideal A) (a : ↥I)
    (z : HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) :
    reesValHom I a z = HomogeneousLocalization.val z :=
  HomogeneousLocalization.algebraMap_apply ..

private def chartLift (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    HomogeneousLocalization.Away (reesGrading (coordIdeal R S))
        (reesGen (coordIdeal R S) (coordGen R S s hs)) →+* MvPolynomial σ R :=
  (IsLocalization.lift (coordReesLift_isUnit R S s hs)).comp
    (reesValHom (coordIdeal R S) (coordGen R S s hs))

private theorem chartLift_apply (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S)
    (z : HomogeneousLocalization.Away (reesGrading (coordIdeal R S))
      (reesGen (coordIdeal R S) (coordGen R S s hs))) :
    chartLift R S s hs z =
      IsLocalization.lift (coordReesLift_isUnit R S s hs) (HomogeneousLocalization.val z) := by
  show IsLocalization.lift (coordReesLift_isUnit R S s hs)
      (reesValHom (coordIdeal R S) (coordGen R S s hs) z) = _
  rw [reesValHom_apply]

private theorem chartLift_chartRingHom (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : MvPolynomial σ R) :
    chartLift R S s hs (chartRingHom (coordIdeal R S) (coordGen R S s hs) r)
      = chartSubst R S s r := by
  have hval : HomogeneousLocalization.val (chartRingHom (coordIdeal R S) (coordGen R S s hs) r)
      = Localization.mk
          ((reesDegZeroEquiv (coordIdeal R S) r : ↥(reesAlgebra (coordIdeal R S)))) 1 := rfl
  rw [chartLift_apply, hval, Localization.mk_eq_mk', IsLocalization.mk'_one,
    IsLocalization.lift_eq, reesDegZeroEquiv_coe_algebraMap, coordReesLift_algebraMap]

private def chartFwd (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    MvPolynomial σ R →+* HomogeneousLocalization.Away (reesGrading (coordIdeal R S))
      (reesGen (coordIdeal R S) (coordGen R S s hs)) :=
  MvPolynomial.eval₂Hom
    ((chartRingHom (coordIdeal R S) (coordGen R S s hs)).comp
      (MvPolynomial.C : R →+* MvPolynomial σ R))
    (fun i => if h : i ∈ S ∧ i ≠ s then
        chartFrac (coordIdeal R S) (coordGen R S s hs) (coordGen R S i h.1)
      else chartRingHom (coordIdeal R S) (coordGen R S s hs) (MvPolynomial.X i))

private theorem chartFwd_C (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : R) :
    chartFwd R S s hs (MvPolynomial.C r)
      = chartRingHom (coordIdeal R S) (coordGen R S s hs) (MvPolynomial.C r) :=
  MvPolynomial.eval₂Hom_C _ _ r

private theorem chartFwd_X (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (i : σ) :
    chartFwd R S s hs (MvPolynomial.X i)
      = if h : i ∈ S ∧ i ≠ s then
          chartFrac (coordIdeal R S) (coordGen R S s hs) (coordGen R S i h.1)
        else chartRingHom (coordIdeal R S) (coordGen R S s hs) (MvPolynomial.X i) :=
  MvPolynomial.eval₂Hom_X' _ _ i

private theorem chartFwd_X_self (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    chartFwd R S s hs (MvPolynomial.X s)
      = chartRingHom (coordIdeal R S) (coordGen R S s hs) (MvPolynomial.X s) := by
  rw [chartFwd_X, dif_neg]
  rintro ⟨-, h⟩
  exact h rfl

private theorem chartFwd_chartSubst (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    chartFwd R S s hs (chartSubst R S s f)
      = chartRingHom (coordIdeal R S) (coordGen R S s hs) f := by
  have key : (chartFwd R S s hs).comp ((chartSubst R S s).toRingHom)
      = chartRingHom (coordIdeal R S) (coordGen R S s hs) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      show chartFwd R S s hs (chartSubst R S s (MvPolynomial.C r)) = _
      rw [chartSubst_C, chartFwd_C]
    · intro i
      show chartFwd R S s hs (chartSubst R S s (MvPolynomial.X i)) = _
      by_cases h : i ∈ S ∧ i ≠ s
      · rw [chartSubst_X_of_mem R S s h.1 h.2, map_mul, chartFwd_X, dif_pos h, chartFwd_X_self]
        have hb := chartRingHom_coe_eq_chartFrac_mul (coordIdeal R S) (coordGen R S s hs)
          (coordGen R S i h.1)
        rw [coordGen_coe, coordGen_coe] at hb
        exact hb.symm
      · rw [chartSubst_X_of_not R S s h, chartFwd_X, dif_neg h]
  exact DFunLike.congr_fun key f

private theorem chartLift_chartFwd (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    chartLift R S s hs (chartFwd R S s hs f) = f := by
  have key : (chartLift R S s hs).comp (chartFwd R S s hs) = RingHom.id (MvPolynomial σ R) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      show chartLift R S s hs (chartFwd R S s hs (MvPolynomial.C r)) = MvPolynomial.C r
      rw [chartFwd_C, chartLift_chartRingHom, chartSubst_C]
    · intro i
      show chartLift R S s hs (chartFwd R S s hs (MvPolynomial.X i)) = MvPolynomial.X i
      by_cases h : i ∈ S ∧ i ≠ s
      · rw [chartFwd_X, dif_pos h]
        have hb := chartRingHom_coe_eq_chartFrac_mul (coordIdeal R S) (coordGen R S s hs)
          (coordGen R S i h.1)
        rw [coordGen_coe, coordGen_coe] at hb
        have h2 := congrArg (chartLift R S s hs) hb
        rw [chartLift_chartRingHom, map_mul, chartLift_chartRingHom,
          chartSubst_X_of_mem R S s h.1 h.2, chartSubst_X_self] at h2
        have hnzd := mvPolynomial_X_mem_nonZeroDivisors R s
        exact (mul_cancel_right_mem_nonZeroDivisors hnzd).mp h2.symm
      · rw [chartFwd_X, dif_neg h, chartLift_chartRingHom, chartSubst_X_of_not R S s h]
  exact DFunLike.congr_fun key f

private theorem chartFwd_surjective (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) : Function.Surjective (chartFwd R S s hs) := by
  intro z
  obtain ⟨n, r, hr⟩ := exists_mul_pow_eq_chartRingHom (coordIdeal R S) (coordGen R S s hs) z
  have hLc : chartLift R S s hs
      (chartRingHom (coordIdeal R S) (coordGen R S s hs)
        ((coordGen R S s hs : ↥(coordIdeal R S)) : MvPolynomial σ R))
      = (MvPolynomial.X s : MvPolynomial σ R) := by
    rw [chartLift_chartRingHom, coordGen_coe, chartSubst_X_self]
  have hpL : chartLift R S s hs
      (chartRingHom (coordIdeal R S) (coordGen R S s hs)
        ((coordGen R S s hs : ↥(coordIdeal R S)) : MvPolynomial σ R) ^ n)
      = chartLift R S s hs
        (chartRingHom (coordIdeal R S) (coordGen R S s hs)
          ((coordGen R S s hs : ↥(coordIdeal R S)) : MvPolynomial σ R)) ^ n :=
    map_pow (chartLift R S s hs)
      (chartRingHom (coordIdeal R S) (coordGen R S s hs)
        ((coordGen R S s hs : ↥(coordIdeal R S)) : MvPolynomial σ R)) n
  have h2 : chartLift R S s hs z * (MvPolynomial.X s : MvPolynomial σ R) ^ n
      = chartSubst R S s r := by
    have hcg := congrArg (chartLift R S s hs) hr
    rw [map_mul, hpL, hLc, chartLift_chartRingHom] at hcg
    exact hcg
  have hpF : chartFwd R S s hs ((MvPolynomial.X s : MvPolynomial σ R) ^ n)
      = chartFwd R S s hs (MvPolynomial.X s) ^ n :=
    map_pow (chartFwd R S s hs) (MvPolynomial.X s) n
  have h3 : chartFwd R S s hs (chartLift R S s hs z) *
      chartRingHom (coordIdeal R S) (coordGen R S s hs) (MvPolynomial.X s) ^ n
      = chartRingHom (coordIdeal R S) (coordGen R S s hs) r := by
    have hcg := congrArg (chartFwd R S s hs) h2
    rw [map_mul, hpF, chartFwd_X_self, chartFwd_chartSubst] at hcg
    exact hcg
  have hnzd0 : chartRingHom (coordIdeal R S) (coordGen R S s hs) (MvPolynomial.X s) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (reesGrading (coordIdeal R S))
        (reesGen (coordIdeal R S) (coordGen R S s hs))) :=
    chartRingHom_mem_nonZeroDivisors (coordIdeal R S) (coordGen R S s hs)
  have hnzd : chartRingHom (coordIdeal R S) (coordGen R S s hs) (MvPolynomial.X s) ^ n ∈
      nonZeroDivisors (HomogeneousLocalization.Away (reesGrading (coordIdeal R S))
        (reesGen (coordIdeal R S) (coordGen R S s hs))) :=
    pow_mem hnzd0 n
  refine ⟨chartLift R S s hs z, ?_⟩
  have h : chartFwd R S s hs (chartLift R S s hs z) *
      chartRingHom (coordIdeal R S) (coordGen R S s hs) (MvPolynomial.X s) ^ n
      = z * chartRingHom (coordIdeal R S) (coordGen R S s hs) (MvPolynomial.X s) ^ n := by
    rw [h3]
    exact hr.symm
  exact (mul_cancel_right_mem_nonZeroDivisors hnzd).mp h

private theorem exists_chartEquiv (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ∃ e : HomogeneousLocalization.Away (reesGrading (coordIdeal R S))
        (reesGen (coordIdeal R S) (coordGen R S s hs)) ≃+* MvPolynomial σ R,
      e.symm.toRingHom.comp (chartSubst R S s).toRingHom
        = chartRingHom (coordIdeal R S) (coordGen R S s hs) := by
  have hL : Function.LeftInverse (chartLift R S s hs) (chartFwd R S s hs) :=
    fun f => chartLift_chartFwd R S s hs f
  refine ⟨(RingEquiv.ofBijective (chartFwd R S s hs)
      ⟨hL.injective, chartFwd_surjective R S s hs⟩).symm, ?_⟩
  rw [RingEquiv.symm_symm]
  refine RingHom.ext fun f => ?_
  exact chartFwd_chartSubst R S s hs f

def chartEquiv (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ) (s : σ)
    (hs : s ∈ S) :
    HomogeneousLocalization.Away (reesGrading (coordIdeal R S))
        (reesGen (coordIdeal R S) (coordGen R S s hs)) ≃+* MvPolynomial σ R :=
  (exists_chartEquiv R S s hs).choose

theorem chartEquiv_symm_comp_chartSubst (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    (chartEquiv R S s hs).symm.toRingHom.comp (chartSubst R S s).toRingHom
      = chartRingHom (coordIdeal R S) (coordGen R S s hs) :=
  (exists_chartEquiv R S s hs).choose_spec

theorem chartEquiv_chartRingHom (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    chartEquiv R S s hs (chartRingHom (coordIdeal R S) (coordGen R S s hs) f)
      = chartSubst R S s f := by
  have h := congrArg (fun g : MvPolynomial σ R →+*
      HomogeneousLocalization.Away (reesGrading (coordIdeal R S))
        (reesGen (coordIdeal R S) (coordGen R S s hs)) => g f)
    (chartEquiv_symm_comp_chartSubst R S s hs)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.toRingHom_eq_coe] at h
  rw [← h]
  exact (chartEquiv R S s hs).apply_symm_apply _

end Hironaka
