import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Defs
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
noncomputable section
namespace EtaleCohomologyTheory

theorem cyclotomic_dvd_prod_one_sub_X_pow_sub_C (m : ℕ) : cyclotomic (m + 1) ℤ ∣ (∏ i ∈ Finset.range m, (1 - X ^ (i + 1))) - C ((m + 1 : ℕ) : ℤ) := by
  have hμ := Complex.isPrimitiveRoot_exp (m + 1) (Nat.succ_ne_zero m)
  rw [cyclotomic_eq_minpoly hμ (Nat.succ_pos m)]
  refine minpoly.isIntegrallyClosed_dvd (hμ.isIntegral (Nat.succ_pos m)) ?_
  have := hμ.prod_one_sub_pow_eq_order
  push_cast at this
  simp [map_prod]
  rw [this, sub_self]

theorem prim_of_root {B : Type} [CommRing B] {n : ℕ} (hn : 0 < n) (hu : IsUnit (n : B)) {z : B}
    (hz : aeval z (cyclotomic n ℤ) = 0) : Prim n z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨?_, fun i hi hi' => ?_⟩
  · obtain ⟨q, hq⟩ := cyclotomic.dvd_X_pow_sub_one (m + 1) ℤ
    have := congrArg (aeval z) hq
    simp only [map_sub, map_pow, aeval_X, map_one, map_mul, hz, zero_mul] at this
    exact sub_eq_zero.1 this
  · obtain ⟨q, hq⟩ := cyclotomic_dvd_prod_one_sub_X_pow_sub_C m
    have h1 := congrArg (aeval z) hq
    simp only [map_sub, map_mul, hz, zero_mul, aeval_C, map_prod, map_pow, aeval_X, map_one] at h1
    have h2 : ∏ j ∈ Finset.range m, (1 - z ^ (j + 1)) = ((m + 1 : ℕ) : B) := by
      rw [sub_eq_zero] at h1
      rw [h1]; simp
    have h3 : (1 - z ^ i) ∣ ((m + 1 : ℕ) : B) := by
      rw [← h2]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact Finset.dvd_prod_of_mem (fun j => 1 - z ^ (j + 1)) (Finset.mem_range.2 (by omega))
    have h4 := isUnit_of_dvd_unit h3 hu
    rw [← neg_sub]
    exact h4.neg

theorem exists_derivative_cyclotomic_mul_add_eq_one {R : Type} [CommRing R] {n : ℕ} (hn : 0 < n) (hu : IsUnit (n : R)) :
    ∃ p₁ p₂ : R[X], derivative (cyclotomic n R) * p₁ + cyclotomic n R * p₂ = 1 := by
  obtain ⟨G, hG⟩ := cyclotomic.dvd_X_pow_sub_one n R
  obtain ⟨u, hu'⟩ := hu.exists_right_inv
  refine ⟨G * C u * X, derivative G * C u * X - G, ?_⟩
  have h1 := congrArg derivative hG
  simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul] at h1
  have h2 : (C (n : R) * X ^ (n - 1)) * (C u * X) = X ^ n := by
    have : (C (n : R) * C u : R[X]) = 1 := by rw [← C_mul, hu', C_1]
    calc _ = (C (n : R) * C u) * (X ^ (n - 1) * X) := by ring
      _ = _ := by rw [this, one_mul, ← pow_succ, Nat.sub_add_cancel hn]
  have h3 : X ^ n = 1 + cyclotomic n R * G := by rw [← hG]; ring
  have h4 : (C (n : R) * X ^ (n - 1)) = derivative (cyclotomic n R) * G + cyclotomic n R * derivative G := by
    simpa [C_eq_natCast] using h1
  calc _ = (derivative (cyclotomic n R) * G + cyclotomic n R * derivative G) * (C u * X) - cyclotomic n R * G := by ring
    _ = 1 := by rw [← h4, h2, h3]; ring

theorem etale_adjoinRoot_cyclotomic {R : Type} [CommRing R] {n : ℕ} (hn : 0 < n) (hu : IsUnit (n : R)) :
    Algebra.Etale R (AdjoinRoot (cyclotomic n R)) := by
  obtain ⟨p₁, p₂, e⟩ := exists_derivative_cyclotomic_mul_add_eq_one hn hu
  let P : StandardEtalePair R := ⟨cyclotomic n R, cyclotomic.monic n R, 1, p₁, p₂, 0, by simpa using e⟩
  have hr : aeval (AdjoinRoot.root (cyclotomic n R)) P.f = 0 := AdjoinRoot.aeval_eq .. |>.trans (by simp [P])
  let a : P.Ring →ₐ[R] AdjoinRoot (cyclotomic n R) := P.lift (AdjoinRoot.root _) ⟨hr, by simp [P]⟩
  have hX : aeval P.X (cyclotomic n R) = 0 := StandardEtalePair.hasMap_X.1
  let b : AdjoinRoot (cyclotomic n R) →ₐ[R] P.Ring :=
    AdjoinRoot.liftAlgHom (cyclotomic n R) (Algebra.ofId R P.Ring) P.X hX
  have hb : b (AdjoinRoot.root _) = P.X := AdjoinRoot.liftAlgHom_root ..
  have ha : a P.X = AdjoinRoot.root _ := P.lift_X _ _
  refine Algebra.Etale.of_equiv (AlgEquiv.ofAlgHom b a ?_ ?_).symm
  · apply StandardEtalePair.hom_ext
    show b (a P.X) = P.X
    rw [ha, hb]
  · apply AdjoinRoot.algHom_ext
    show a (b (AdjoinRoot.root _)) = AdjoinRoot.root _
    rw [hb, ha]

theorem root_prim {R : Type} [CommRing R] {n : ℕ} (hn : 0 < n) (hu : IsUnit (n : R)) :
    Prim n (AdjoinRoot.root (cyclotomic n R)) := by
  refine prim_of_root hn (by simpa using hu.map (AdjoinRoot.of (cyclotomic n R))) ?_
  have h0 : aeval (AdjoinRoot.root (cyclotomic n R)) (cyclotomic n R) = 0 := by simp [AdjoinRoot.aeval_eq]
  have e : (cyclotomic n ℤ).map (algebraMap ℤ R) = cyclotomic n R := map_cyclotomic n _
  rw [← aeval_map_algebraMap R, e]
  exact h0

theorem surjective_spm_adjoinRoot_cyclotomic {R : Type} [CommRing R] {n : ℕ} (hn : 0 < n) :
    Surjective (specMapOfRingHom₂ (algebraMap R (AdjoinRoot (cyclotomic n R)))) := by
  refine ⟨fun p => ?_⟩
  have : Nontrivial R := PrimeSpectrum.nontrivial (show PrimeSpectrum R from p)
  have hm := cyclotomic.monic n R
  have : Module.Free R (AdjoinRoot (cyclotomic n R)) := hm.free_adjoinRoot
  have : Nontrivial (AdjoinRoot (cyclotomic n R)) := by
    refine Ideal.Quotient.nontrivial_iff.2 fun h => ?_
    have h1 : IsUnit (cyclotomic n R) := Ideal.span_singleton_eq_top.1 h
    have h2 := (hm.isUnit_iff).1 h1
    have h3 := natDegree_cyclotomic n R
    rw [h2, natDegree_one] at h3
    exact (Nat.totient_pos.2 hn).ne h3
  exact PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := AdjoinRoot (cyclotomic n R)) p

theorem prim_cover' {S : SmallScheme₂} {n : ℕ} (hn : 0 < n) (hl : Inv n S) :
    ∃ (S' : SmallScheme₂) (π : S' ⟶ S) (ζ : Γ(S', ⊤)), IsFinite π ∧ Etale π ∧ Surjective π ∧ Prim n ζ := by
  let R : Type := Γ(S, ⊤)
  have hu : IsUnit (n : R) := hl
  let A := AdjoinRoot (cyclotomic n R)
  let h : Sp A ⟶ Sp R := specMapOfRingHom₂ (algebraMap R A)
  have := etale_adjoinRoot_cyclotomic hn hu
  have := (cyclotomic.monic n R).finite_adjoinRoot
  have h1 : Etale h := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.2 (etale_adjoinRoot_cyclotomic hn hu)
  have h2 : IsFinite h := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.2 this
  have h3 : Surjective h := surjective_spm_adjoinRoot_cyclotomic hn
  let e : S ⟶ Sp R := S.toSpecΓ
  have h4 : Surjective (pullback.fst e h) := ⟨fun x => by
    obtain ⟨y, hy⟩ := h3.surj (e x)
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback e h) x y hy.symm
    exact ⟨z, hz⟩⟩
  refine ⟨pullback e h, pullback.fst e h, fn (pullback.snd e h) ((Scheme.ΓSpecIso (.of A)).inv (AdjoinRoot.root _)),
    inferInstance, inferInstance, h4, ?_⟩
  exact ((root_prim hn hu).map (Scheme.ΓSpecIso (.of A)).inv.hom).fn _

end EtaleCohomologyTheory
