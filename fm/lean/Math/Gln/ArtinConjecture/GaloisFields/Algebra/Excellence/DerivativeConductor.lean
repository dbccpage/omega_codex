import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.ConductorAdjoin
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.ConductorAdjoinRoot
open Polynomial

theorem lift_monic {R K : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K]
    [IsFractionRing R K] {p : R[X]} (hp : p.Monic) {g : K[X]} (hg : g.Monic) (hd : g ∣ p.map (algebraMap R K)) :
    ∃ q : R[X], q.Monic ∧ q.map (algebraMap R K) = g := by
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hp hd
  rw [hg.leadingCoeff, map_one, mul_one] at hq
  refine ⟨q, ?_, hq⟩
  have := (hq ▸ hg : (q.map (algebraMap R K)).Monic)
  rw [Polynomial.Monic, Polynomial.leadingCoeff_map_of_injective (IsFractionRing.injective R K)] at this
  exact IsFractionRing.injective R K (this.trans (map_one _).symm)

theorem squarefree_minpoly {K B : Type} [Field K] [CommRing B] [IsReduced B] [Algebra K B] (t : B)
    (ht : IsIntegral K t) : Squarefree (minpoly K t) := by
  intro x hx
  obtain ⟨y, hy⟩ := hx
  have hz : aeval t (x * y) = 0 := by
    have : (aeval t (x * y)) ^ 2 = 0 := by
      rw [← map_pow, sq, show x * y * (x * y) = x * x * y * y by ring, ← hy, map_mul, minpoly.aeval, zero_mul]
    exact IsReduced.eq_zero _ ⟨2, this⟩
  have hd := minpoly.dvd K t hz
  have hm0 := minpoly.ne_zero ht
  rw [hy] at hd hm0
  have hxy0 : x * y ≠ 0 := by
    intro h; apply hm0; rw [mul_assoc, h, mul_zero]
  have h1 : x * (x * y) ∣ 1 * (x * y) := by rw [one_mul, ← mul_assoc]; exact hd
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_right hxy0).1 h1)

theorem cond_main {R A : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CharZero R] [CommRing A]
    [IsReduced A] [Algebra R A] [Algebra.IsIntegral R A]
    (htf : ∀ r : R, r ≠ 0 → ∀ a : A, algebraMap R A r * a = 0 → a = 0)
    (t : A) (hgen : ∀ a : A, ∃ r : R, r ≠ 0 ∧ ∃ h : R[X], algebraMap R A r * a = aeval t h)
    (f : R[X]) (hf : aeval t f = 0) (x : FractionRing A) (hx : IsIntegral A x) :
    algebraMap A (FractionRing A) (aeval t (derivative f)) * x ∈ (algebraMap A (FractionRing A)).range := by
  classical
  have hnz : nonZeroDivisors R ≤ (nonZeroDivisors A).comap (algebraMap R A) := fun r hr => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff]
    exact ⟨fun a ha => htf r (nonZeroDivisors.ne_zero hr) a ha,
      fun a ha => htf r (nonZeroDivisors.ne_zero hr) a (by rw [mul_comm]; exact ha)⟩
  letI : Algebra (FractionRing R) (FractionRing A) :=
    (IsLocalization.map (FractionRing A) (algebraMap R A) hnz : FractionRing R →+* FractionRing A).toAlgebra
  haveI : IsScalarTower R (FractionRing R) (FractionRing A) := IsScalarTower.of_algebraMap_eq fun r => by
    show _ = IsLocalization.map (FractionRing A) (algebraMap R A) hnz (algebraMap R (FractionRing R) r)
    rw [IsLocalization.map_eq]
    exact IsScalarTower.algebraMap_apply R A (FractionRing A) r
  have htR : IsIntegral R (algebraMap A (FractionRing A) t) :=
    (Algebra.IsIntegral.isIntegral t).map (IsScalarTower.toAlgHom R A (FractionRing A))
  have htK : IsIntegral (FractionRing R) (algebraMap A (FractionRing A) t) := htR.tower_top
  obtain ⟨p, hpm, hpt⟩ := htR
  obtain ⟨Q, hQm, hQ⟩ := lift_monic hpm (minpoly.monic htK)
    (minpoly.dvd _ _ (by rw [aeval_map_algebraMap]; exact hpt))
  have hQt : aeval (algebraMap A (FractionRing A) t) Q = 0 := by
    rw [← aeval_map_algebraMap (FractionRing R), hQ, minpoly.aeval]
  have hmin : ∀ g, aeval (algebraMap A (FractionRing A) t) g = 0 → Q.map (algebraMap R (FractionRing R)) ∣ g :=
    fun g hg => hQ ▸ minpoly.dvd _ _ hg
  have hsq : Squarefree (Q.map (algebraMap R (FractionRing R))) := hQ ▸ squarefree_minpoly _ htK
  have hA : ∀ a : A, algebraMap A (FractionRing A) a ∈
      Algebra.adjoin (FractionRing R) {algebraMap A (FractionRing A) t} := by
    intro a
    obtain ⟨r, hr, h, hh⟩ := hgen a
    have hrK : algebraMap R (FractionRing R) r ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr)
    have e : algebraMap A (FractionRing A) a = algebraMap (FractionRing R) (FractionRing A)
        (algebraMap R (FractionRing R) r)⁻¹ * aeval (algebraMap A (FractionRing A) t) h := by
      rw [Polynomial.aeval_algebraMap_apply, ← hh, map_mul, ← IsScalarTower.algebraMap_apply R A (FractionRing A),
        IsScalarTower.algebraMap_apply R (FractionRing R) (FractionRing A), ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ hrK, map_one, one_mul]
    rw [e]
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
    rw [← aeval_map_algebraMap (FractionRing R)]
    exact aeval_mem_adjoin_singleton _ _
  have hadj : ∀ z : FractionRing A, ∃ g : (FractionRing R)[X], aeval (algebraMap A (FractionRing A) t) g = z := by
    suffices hz : ∀ z, z ∈ Algebra.adjoin (FractionRing R) {algebraMap A (FractionRing A) t} by
      intro z
      have := hz z
      rw [Algebra.adjoin_singleton_eq_range_aeval] at this
      obtain ⟨g, hg⟩ := this
      exact ⟨g, hg⟩
    intro z
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) z
    show IsLocalization.mk' (FractionRing A) a b ∈ _
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    refine Subalgebra.mul_mem _ (hA a) ?_
    haveI : Module.Finite (FractionRing R) (Algebra.adjoin (FractionRing R) {algebraMap A (FractionRing A) t}) :=
      Algebra.finite_adjoin_simple_of_isIntegral htK
    let β : Algebra.adjoin (FractionRing R) {algebraMap A (FractionRing A) t} := ⟨algebraMap A _ b, hA b⟩
    let μ := LinearMap.mulLeft (FractionRing R) β
    have hμ : Function.Injective μ := by
      intro u w huw
      have hb : IsUnit (algebraMap A (FractionRing A) b) := IsLocalization.map_units _ b
      apply Subtype.ext
      exact hb.mul_left_cancel (congrArg Subtype.val huw)
    obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.1 hμ) 1
    have hc' : (c : FractionRing A) = IsLocalization.mk' (FractionRing A) (1 : A) b := by
      rw [IsLocalization.eq_mk'_iff_mul_eq, map_one, mul_comm]
      exact congrArg Subtype.val hc
    rw [← hc']
    exact c.2
  have hxR : IsIntegral R x := isIntegral_trans x hx
  obtain ⟨v, hv⟩ := adj_cond (algebraMap A (FractionRing A) t) Q hQm hQt hmin hsq hadj x hxR
  have hdvd : Q ∣ f := by
    have h1 : Q.map (algebraMap R (FractionRing R)) ∣ f.map (algebraMap R (FractionRing R)) :=
      hmin _ (by rw [aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply, hf, map_zero])
    have h2 : (f %ₘ Q).map (algebraMap R (FractionRing R)) = 0 := by
      rw [map_modByMonic _ hQm]
      exact (modByMonic_eq_zero_iff_dvd (hQm.map _)).2 h1
    have h3 : f %ₘ Q = 0 :=
      Polynomial.map_injective _ (IsFractionRing.injective R (FractionRing R)) (by rw [h2, Polynomial.map_zero])
    exact (modByMonic_eq_zero_iff_dvd hQm).1 h3
  obtain ⟨q, rfl⟩ := hdvd
  refine ⟨aeval t (q * v), ?_⟩
  rw [← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_algebraMap_apply, derivative_mul]
  simp only [map_add, map_mul, hQt, zero_mul, add_zero]
  rw [mul_comm (aeval _ (derivative Q)) (aeval _ q), mul_assoc, hv]
end ArtinGaloisProofs.ConductorAdjoinRoot
