import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.CompactGroups.SpectralProjections

open Matrix Polynomial
open scoped Classical ComplexOrder

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
namespace CountablyManyIrreducibleParameters
variable {n d : ℕ}

lemma aeval_map {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (N : Mx d S) (Q : S[X]) :
    aeval (N.map φ) (Q.map φ) = (aeval N Q).map φ := by
  refine (map_aeval_eq_aeval_map (φ := φ) (ψ := φ.mapMatrix) ?_ Q N).symm
  ext r i j
  simp [algebraMap_matrix_apply, apply_ite φ]

lemma lift {N : Mx d (Rg n)} (h : ∀ r, minor n r N = 0) :
    ∃ Q : (Rg n)[X], Q.Monic ∧ Q.natDegree ≤ n ∧ Q ∣ N.charpoly ∧ aeval N Q = 0 := by
  let K := FractionRing (Rg n)
  let φ := algebraMap (Rg n) K
  have hφ : Function.Injective φ := IsFractionRing.injective (Rg n) K
  obtain ⟨f, h0, hn, hf⟩ := poly_of_minor (n := n) (M := N.map φ) fun r => by rw [minor_map, h, map_zero]
  have hm : (minpoly K (N.map φ)).Monic := minpoly.monic (Matrix.isIntegral _)
  have hd : minpoly K (N.map φ) ∣ N.charpoly.map φ := by
    rw [← charpoly_map]
    exact minpoly_dvd_charpoly _
  obtain ⟨Q, hQ⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K N.charpoly_monic hd
  rw [hm.leadingCoeff, C_1, mul_one] at hQ
  have hQ' : Q.map φ = minpoly K (N.map φ) := hQ
  have hm' : Q.Monic := monic_of_injective hφ (by rw [hQ']; exact hm)
  refine ⟨Q, hm', ?_, N.charpoly_monic.dvd_of_fraction_map_dvd_fraction_map (K := K) hm' (by rw [hQ]; exact hd), ?_⟩
  · rw [← natDegree_map_eq_of_injective hφ, hQ']
    exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K _ h0 hf)).trans hn
  · apply Matrix.map_injective hφ
    show (aeval N Q).map φ = (0 : Mx d (Rg n)).map φ
    rw [← aeval_map, hQ', minpoly.aeval, Matrix.map_zero _ (map_zero φ)]

lemma X_dvd {e : Fin n → Mx d ℂ} (he : Proj e) (M : Mx d ℂ) {Q : (Rg n)[X]} (hQ : aeval (gen fun i => M * e i) Q = 0) (i : Fin n) :
    MvPolynomial.X i ∣ Q.coeff 0 := by
  let ι : Mx d ℂ →+* Mx d (Rg n) := (MvPolynomial.C : ℂ →+* Rg n).mapMatrix
  have h1 : (gen fun i => M * e i) = ∑ j, (MvPolynomial.X j : Rg n) • ι (M * e j) := gen_map (RingHom.id _) _
  have h2 : (gen fun i => M * e i) * ι (e i) = (MvPolynomial.X i : Rg n) • ι (M * e i) := by
    rw [h1, Finset.sum_mul, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, ← map_mul, mul_assoc, he.idem]
    · intro j _ hj
      rw [smul_mul_assoc, ← map_mul, mul_assoc, he.orth j i hj, mul_zero, map_zero, smul_zero]
    · simp
  rw [← divX_mul_X_add Q, map_add, map_mul, aeval_X, aeval_C] at hQ
  have h3 := congrArg (· * ι (e i)) hQ
  simp only [add_mul, zero_mul] at h3
  rw [mul_assoc, h2, mul_smul_comm, ← Algebra.smul_def] at h3
  obtain ⟨x, y, hxy⟩ : ∃ x y, e i x y ≠ 0 := by
    by_contra h
    push Not at h
    exact he.ne i (Matrix.ext h)
  have h4 := congrFun (congrFun h3 x) y
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.zero_apply] at h4
  have h5 : IsUnit (ι (e i) x y) := hxy.isUnit.map (MvPolynomial.C : ℂ →+* Rg n)
  rw [← h5.dvd_mul_right, eq_neg_of_add_eq_zero_right h4]
  exact (dvd_mul_right _ _).neg_right

lemma scale {S : Type} [CommRing S] (M E : Mx d S) (hE : E * E = E) (s Z : S) :
    (scalar (Fin d) (s * Z) - M * (E + s • (1 - E))) * (s • E + (1 - E)) = s • (Z • (s • E + (1 - E)) - M) := by
  have h1 : (E + s • (1 - E)) * (s • E + (1 - E)) = s • 1 := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, hE, one_mul, mul_one, sub_self, smul_zero,
      sub_zero, smul_sub]
    abel
  rw [sub_mul, mul_assoc, h1, scalar_apply, ← smul_eq_diagonal_mul, mul_smul_comm, mul_one, smul_sub, smul_smul]

def sp (M e : Mx d ℂ) : Mx d ℂ[X] := M.map C * (e.map C + (X : ℂ[X]) • (1 - e.map C))

lemma map_cornerPencil {S : Type} [CommRing S] (φ : ℂ[X] →+* S) (M e : Mx d ℂ) :
    (sp M e).map φ = M.map (φ.comp C) * (e.map (φ.comp C) + φ X • (1 - e.map (φ.comp C))) := by
  rw [sp, Matrix.map_mul]
  congr 1
  ext x y
  simp [Matrix.one_apply, apply_ite φ]

lemma newton {M e : Mx d ℂ} (he : e * e = e) (hM : M.det ≠ 0) {Q : ℂ[X][X]} (hd : Q ∣ (sp M e).charpoly) {m : ℕ}
    (h0 : X ^ m ∣ Q.coeff 0) : X ^ m ∣ Q.map (evalRingHom 0) := by
  let ι : ℂ →+* ℂ[X][X] := (C : ℂ[X] →+* ℂ[X][X]).comp C
  have h1 := congrArg det (scale (M.map ι) (e.map ι) (by rw [← Matrix.map_mul, he]) (C X) X)
  rw [← map_cornerPencil, det_mul, ← eval_charpoly, charpoly_map, ← eval₂_eq_eval_map, ← Polynomial.comp, det_smul] at h1
  obtain ⟨Q', hQ'⟩ := hd
  rw [hQ', mul_comp, mul_assoc, mul_comm (_ ^ _)] at h1
  obtain ⟨i, j, b, c, -, hbc, hb, -⟩ := mul_eq_mul_prime_pow (prime_C_iff.2 prime_X) h1
  have h2 : IsUnit (b.eval 0) := by
    have h3 := congrArg (evalRingHom (0 : ℂ[X])) hbc
    rw [RingHom.map_det, map_mul] at h3
    have h4 : (evalRingHom (0 : ℂ[X])).mapMatrix ((X : ℂ[X][X]) • ((C X : ℂ[X][X]) • e.map ι + (1 - e.map ι)) - M.map ι)
        = (C : ℂ →+* ℂ[X]).mapMatrix (-M) := by
      refine Matrix.ext fun x y => ?_
      simp [ι]
    rw [h4, ← RingHom.map_det] at h3
    have h5 : IsUnit (-M).det := by
      rw [det_neg]
      exact (isUnit_one.neg.pow _).mul hM.isUnit
    exact isUnit_of_mul_isUnit_left (h3 ▸ h5.map (C : ℂ →+* ℂ[X]))
  have h3 : (X : ℂ[X]) ^ m ∣ X ^ i := by
    have h4 := congrArg (coeff · 0) hb
    simp only [comp_C_mul_X_coeff, pow_zero, mul_one, ← C_pow, coeff_mul_C] at h4
    rw [h4, coeff_zero_eq_eval_zero, h2.dvd_mul_left] at h0
    exact h0
  rw [X_pow_dvd_iff]
  intro k hk
  have h4 := congrArg (coeff · k) hb
  simp only [comp_C_mul_X_coeff, ← C_pow, coeff_mul_C] at h4
  have h5 : (X : ℂ[X]) ^ (k + 1) ∣ Q.coeff k * X ^ k := by
    rw [h4]
    exact ((pow_dvd_pow _ hk).trans h3).mul_left _
  rw [pow_succ', mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero), X_dvd_iff, coeff_zero_eq_eval_zero] at h5
  rw [coeff_map]
  exact h5

lemma two_roots {e : Fin n → Mx d ℂ} (he : Proj e) {M : Mx d ℂ} (hM : M.det ≠ 0) (h : ∀ r, minor n r (gen fun i => M * e i) = 0)
    (i : Fin n) : ∃ c : ℂ, (M * e i) ^ (n - 1) * (M * e i - c • 1) = 0 := by
  obtain ⟨Q, hm, hn, hd, hQ⟩ := lift h
  let φ : Rg n →+* ℂ[X] := MvPolynomial.eval₂Hom C fun j => if j = i then 1 else X
  have hφ : ∀ j, φ (MvPolynomial.X j) = if j = i then 1 else X := fun j => MvPolynomial.eval₂Hom_X' _ _ _
  have hC : φ.comp MvPolynomial.C = C := RingHom.ext fun c => MvPolynomial.eval₂Hom_C _ _ _
  have h1 : (gen fun i => M * e i).map φ = sp M (e i) := by
    let ι : Mx d ℂ →+* Mx d ℂ[X] := (C : ℂ →+* ℂ[X]).mapMatrix
    rw [gen_map, hC]
    show ∑ j, φ (MvPolynomial.X j) • ι (M * e j) = ι M * (ι (e i) + (X : ℂ[X]) • (1 - ι (e i)))
    have h2 : 1 - ι (e i) = ∑ j ∈ Finset.univ.erase i, ι (e j) := by
      rw [← map_one ι, ← he.sum, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h2, mul_add, mul_smul_comm, Finset.mul_sum, Finset.smul_sum, hφ, if_pos rfl,
      one_smul, map_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hφ, if_neg (Finset.ne_of_mem_erase hj), map_mul]
  have h2 : ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X j : Rg n) ∣ Q.coeff 0 :=
    Finset.prod_dvd_of_isRelPrime (fun j _ l _ hjl => MvPolynomial.X_prime.irreducible.isRelPrime_iff_not_dvd.2
      fun h => hjl (MvPolynomial.X_dvd_X.1 h)) fun j _ => X_dvd he M hQ j
  have h3 : X ^ (n - 1) ∣ (Q.map φ).coeff 0 := by
    have := map_dvd φ h2
    rw [map_prod, Finset.prod_congr rfl fun j hj => (hφ j).trans (if_neg (Finset.ne_of_mem_erase hj)), Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at this
    rwa [coeff_map]
  have h4 : Q.map φ ∣ (sp M (e i)).charpoly := by
    rw [← h1, charpoly_map]
    exact Polynomial.map_dvd φ hd
  obtain ⟨q, hq⟩ := newton (he.idem i) hM h4 h3
  have h5 : aeval (M * e i) (X ^ (n - 1) * q) = 0 := by
    have h6 : (sp M (e i)).map (evalRingHom 0) = M * e i := by
      have h7 : (evalRingHom (0 : ℂ)).comp C = RingHom.id ℂ := RingHom.ext fun c => eval_C
      rw [map_cornerPencil, h7]
      simp
    rw [← hq, ← h6, aeval_map, ← h1, aeval_map, hQ]
    simp
  have hm' : (X ^ (n - 1) * q).Monic := hq ▸ (hm.map _).map _
  have hq1 : q.Monic := (monic_X_pow _).of_mul_monic_left hm'
  have hq2 : (X ^ (n - 1) * q).natDegree ≤ n := hq ▸ natDegree_map_le.trans (natDegree_map_le.trans hn)
  rw [(monic_X_pow _).natDegree_mul hq1, natDegree_X_pow] at hq2
  rw [map_mul, map_pow, aeval_X] at h5
  by_cases h6 : q.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hq1 h6, map_one, mul_one] at h5
    exact ⟨0, by rw [h5, zero_mul]⟩
  · rw [hq1.eq_X_add_C (by omega), map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at h5
    exact ⟨-q.coeff 0, by rw [neg_smul, sub_neg_eq_add, h5]⟩

lemma corner {e : Fin n → Mx d ℂ} (he : Proj e) {M : Mx d ℂ} (hM : M.det ≠ 0) (h : ∀ r, minor n r (gen fun i => M * e i) = 0)
    (i : Fin n) (hu : IsUnit (e i * M * e i + (1 - e i))) : ∃ c : ℂ, e i * M * e i = c • e i := by
  obtain ⟨c, hc⟩ := two_roots he hM h i
  have h1 : (e i * M * e i + (1 - e i)) * e i = e i * (M * e i) := by
    rw [add_mul, sub_mul, one_mul, mul_assoc, he.idem, sub_self, add_zero, mul_assoc]
  have h2 : ∀ k : ℕ, (e i * M * e i + (1 - e i)) ^ k * e i = e i * (M * e i) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, h1, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  have h3 : (e i * M * e i + (1 - e i)) ^ (n - 1) * (e i * (M * e i - c • 1)) = 0 := by
    rw [← mul_assoc, h2, mul_assoc, hc, mul_zero]
  rw [(hu.pow _).mul_right_eq_zero, mul_sub, mul_smul_comm, mul_one, sub_eq_zero, ← mul_assoc] at h3
  exact ⟨c, h3⟩

end CountablyManyIrreducibleParameters
end UnramifiedPlaces.PotentialAutomorphy
