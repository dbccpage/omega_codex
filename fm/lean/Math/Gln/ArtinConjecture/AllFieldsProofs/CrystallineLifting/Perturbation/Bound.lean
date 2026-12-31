import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
set_option autoImplicit false
open scoped Matrix Polynomial
open Polynomial
noncomputable section
namespace ArtinAllFieldsProofs.PerturbationEstimate

section alg
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

theorem cm_unit (a : Fin (n + 1) → R) (h : IsUnit (a (Fin.last n))) :
    IsUnit (Matrix.of fun i j : Fin (n + 1) => if i.val = 0 then a j else if i.val = j.val + 1 then 1 else 0) := by
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  intro y
  obtain ⟨u, hu⟩ := h
  refine ⟨Fin.snoc (fun i : Fin n => y i.succ) (↑u⁻¹ * (y 0 - ∑ i : Fin n, a i.castSucc * y i.succ)), ?_⟩
  funext i
  induction i using Fin.cases with
  | zero =>
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.val_zero, if_true, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last]
    rw [← hu, Units.mul_inv_cancel_left]
    ring
  | succ i =>
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single i.castSucc]
    · simp [Fin.snoc_castSucc]
    · intro b _ hb
      have hne : ¬ i.val = b.val := by
        intro e
        exact hb (Fin.ext (by simpa using e.symm))
      simp [hne]
    · simp

theorem lat_inv {e e' : R} (he : e * e = e) (hs : e + e' = 1) (y : R) (Cc : Matrix (Fin n) (Fin n) R)
    (hC : IsUnit Cc) (l₀ l₁ : Fin n → ℕ) (M : ℕ) (h₀ : ∀ i, l₀ i ≤ M) (h₁ : ∀ i, l₁ i ≤ M) :
    ∃ Q, ((e • Cc + e' • (1 : Matrix (Fin n) (Fin n) R)) *
      (e • Matrix.diagonal (fun i => y ^ l₀ i) + e' • Matrix.diagonal (fun i => y ^ l₁ i))) * Q =
        y ^ M • (1 : Matrix (Fin n) (Fin n) R) := by
  have he' : e' * e' = e' := by linear_combination (e' - e) * hs + he
  have hee : e * e' = 0 := by linear_combination e * hs - he
  have key : ∀ A B A' B' : Matrix (Fin n) (Fin n) R,
      (e • A + e' • B) * (e • A' + e' • B') = e • (A * A') + e' • (B * B') := by
    intro A B A' B'
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, he, he', hee, mul_comm e' e,
      zero_smul, add_zero, zero_add]
  obtain ⟨u, hu⟩ := hC
  refine ⟨(e • Matrix.diagonal (fun i => y ^ (M - l₀ i)) + e' • Matrix.diagonal (fun i => y ^ (M - l₁ i))) *
    (e • u⁻¹.val + e' • (1 : Matrix (Fin n) (Fin n) R)), ?_⟩
  have hd : ∀ l : Fin n → ℕ, (∀ i, l i ≤ M) →
      Matrix.diagonal (fun i => y ^ l i) * Matrix.diagonal (fun i => y ^ (M - l i)) =
        y ^ M • (1 : Matrix (Fin n) (Fin n) R) := by
    intro l hl
    rw [Matrix.diagonal_mul_diagonal, Matrix.smul_one_eq_diagonal]
    congr 1
    funext i
    rw [← pow_add, Nat.add_sub_of_le (hl i)]
  rw [← mul_assoc, mul_assoc (e • Cc + _) _ (e • Matrix.diagonal _ + _), key, hd _ h₀, hd _ h₁, ← add_smul, hs, one_smul,
    Matrix.mul_smul, mul_one, Matrix.smul_mul, key, ← hu, Units.mul_inv, mul_one, ← add_smul, hs, one_smul]

theorem prod_inv (c : R) : ∀ L : List (Matrix (Fin n) (Fin n) R),
    (∀ A ∈ L, ∃ Q, A * Q = c • (1 : Matrix (Fin n) (Fin n) R)) →
      ∃ Q, L.prod * Q = c ^ L.length • (1 : Matrix (Fin n) (Fin n) R)
  | [], _ => ⟨1, by simp⟩
  | A :: L, h => by
    obtain ⟨Q, hQ⟩ := h A (by simp)
    obtain ⟨Q', hQ'⟩ := prod_inv c L (fun B hB => h B (by simp [hB]))
    refine ⟨Q' * Q, ?_⟩
    rw [List.prod_cons, List.length_cons, mul_assoc, ← mul_assoc L.prod, hQ', Matrix.smul_mul, one_mul,
      Matrix.mul_smul, hQ, smul_smul, ← pow_succ]

theorem inv_bound (f : R →+* S) (c : R) (hc : IsUnit (f c)) (M Q : Matrix (Fin n) (Fin n) R)
    (h : M * Q = c • (1 : Matrix (Fin n) (Fin n) R)) : f c • (M.map f)⁻¹ = Q.map f := by
  obtain ⟨u, hu⟩ := hc
  have h' : M.map f * Q.map f = f c • (1 : Matrix (Fin n) (Fin n) S) := by
    rw [← Matrix.map_mul, h]; ext i j; by_cases hij : i = j <;> simp [hij]
  have h2 : M.map f * ((↑u⁻¹ : S) • Q.map f) = 1 := by
    rw [Matrix.mul_smul, h', smul_smul, ← hu, Units.inv_mul, one_smul]
  rw [Matrix.inv_eq_right_inv h2, smul_smul, ← hu, Units.mul_inv, one_smul]

theorem map_form (f : R →+* S) (x₀ x₁ y : R) (a : Fin n → R) (l₀ l₁ : Fin n → ℕ) :
    ((x₀ • Matrix.of (fun i j : Fin n => if i.val = 0 then a j else if i.val = j.val + 1 then 1 else 0) +
        x₁ • (1 : Matrix (Fin n) (Fin n) R)) *
      (x₀ • Matrix.diagonal (fun i => y ^ l₀ i) + x₁ • Matrix.diagonal (fun i => y ^ l₁ i))).map f =
    (f x₀ • Matrix.of (fun i j : Fin n => if i.val = 0 then f (a j) else if i.val = j.val + 1 then 1 else 0) +
        f x₁ • (1 : Matrix (Fin n) (Fin n) S)) *
      (f x₀ • Matrix.diagonal (fun i => f y ^ l₀ i) + f x₁ • Matrix.diagonal (fun i => f y ^ l₁ i)) := by
  rw [Matrix.map_mul]
  congr 1
  · ext i j; by_cases hij : i = j <;> simp [hij, apply_ite f]
  · ext i j; by_cases hij : i = j <;> simp [hij]
end alg

section per
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem isUnit_prime_bmax : IsUnit (p : PadicHodge.BmaxPlusWithCoefficients p A) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := PadicHodge.BmaxPlusWithCoefficients p A) (p : PadicHodge.AmaxWithCoefficients p A)
  rwa [map_natCast] at h

theorem isUnit_prime_deRham : IsUnit (p : PadicHodge.BdRPlusWithCoefficients p A) := by
  have h := (IsLocalization.Away.algebraMap_isUnit (S := PadicHodge.RP p A) (p : PadicHodge.AinfWithCoefficients p A)).map
    (algebraMap (PadicHodge.RP p A) (PadicHodge.BdRPlusWithCoefficients p A))
  rwa [map_natCast, map_natCast] at h

theorem small_deRham_mono {κ m m' : ℕ} {y : PadicHodge.BdRPlusWithCoefficients p A} (h : PadicHodge.IsSmallInDeRham p A κ m' y) (hm : m ≤ m') : PadicHodge.IsSmallInDeRham p A κ m y := by
  obtain ⟨r, d, rfl⟩ := h
  refine ⟨(p : PadicHodge.AinfWithCoefficients p A) ^ (m' - m) * r, d, ?_⟩
  rw [map_mul, map_pow, map_natCast, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hm]

theorem small_deRham_mul {κ a b : ℕ} {x y : PadicHodge.BdRPlusWithCoefficients p A} (hx : PadicHodge.IsSmallInDeRham p A κ a x) (hy : PadicHodge.IsSmallInDeRham p A κ b y) :
    PadicHodge.IsSmallInDeRham p A κ (a + b) (x * y) := by
  obtain ⟨r, d, rfl⟩ := hx
  obtain ⟨r', d', rfl⟩ := hy
  exact ⟨r * r', (p : PadicHodge.BdRPlusWithCoefficients p A) ^ a * PadicHodge.coeffAinfToBdRPlus p A r * d' + d * ((p : PadicHodge.BdRPlusWithCoefficients p A) ^ b * PadicHodge.coeffAinfToBdRPlus p A r') +
    d * (PadicHodge.xiD p A ^ κ * d'), by rw [map_mul, pow_add]; ring⟩

theorem small_deRham_add {κ m : ℕ} {x y : PadicHodge.BdRPlusWithCoefficients p A} (hx : PadicHodge.IsSmallInDeRham p A κ m x) (hy : PadicHodge.IsSmallInDeRham p A κ m y) :
    PadicHodge.IsSmallInDeRham p A κ m (x + y) := by
  obtain ⟨r, d, rfl⟩ := hx
  obtain ⟨r', d', rfl⟩ := hy
  exact ⟨r + r', d + d', by rw [map_add]; ring⟩

theorem smD_sub₂ {κ m : ℕ} {x y : PadicHodge.BdRPlusWithCoefficients p A} (hx : PadicHodge.IsSmallInDeRham p A κ m x) (hy : PadicHodge.IsSmallInDeRham p A κ m y) :
    PadicHodge.IsSmallInDeRham p A κ m (x - y) := by
  obtain ⟨r, d, rfl⟩ := hx
  obtain ⟨r', d', rfl⟩ := hy
  exact ⟨r - r', d - d', by rw [map_sub]; ring⟩

theorem smD_finset_sum {κ m : ℕ} {α : Type} (s : Finset α) (f : α → PadicHodge.BdRPlusWithCoefficients p A) (h : ∀ i ∈ s, PadicHodge.IsSmallInDeRham p A κ m (f i)) :
    PadicHodge.IsSmallInDeRham p A κ m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact small_deRham_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem smD_zero_rD {κ : ℕ} (r : PadicHodge.AinfWithCoefficients p A) : PadicHodge.IsSmallInDeRham p A κ 0 (PadicHodge.coeffAinfToBdRPlus p A r) := ⟨r, 0, by simp⟩

theorem smD_prime_pow {κ : ℕ} (m : ℕ) : PadicHodge.IsSmallInDeRham p A κ m ((p : PadicHodge.BdRPlusWithCoefficients p A) ^ m) := ⟨1, 0, by simp⟩

theorem smD_of_prime_pow_mul {κ a m : ℕ} {y : PadicHodge.BdRPlusWithCoefficients p A} (h : PadicHodge.IsSmallInDeRham p A κ (a + m) ((p : PadicHodge.BdRPlusWithCoefficients p A) ^ a * y)) :
    PadicHodge.IsSmallInDeRham p A κ m y := by
  obtain ⟨r, d, e⟩ := h
  obtain ⟨u, hu⟩ := (isUnit_prime_deRham (p := p) (A := A)).pow a
  refine ⟨r, ↑u⁻¹ * d, ?_⟩
  rw [pow_add, ← hu] at e
  calc y = ↑u⁻¹ * ((u : PadicHodge.BdRPlusWithCoefficients p A) * y) := (Units.inv_mul_cancel_left u y).symm
    _ = ↑u⁻¹ * ((u : PadicHodge.BdRPlusWithCoefficients p A) * ((p : PadicHodge.BdRPlusWithCoefficients p A) ^ m * PadicHodge.coeffAinfToBdRPlus p A r) + PadicHodge.xiD p A ^ κ * d) := by
      rw [e, mul_assoc]
    _ = (p : PadicHodge.BdRPlusWithCoefficients p A) ^ m * PadicHodge.coeffAinfToBdRPlus p A r + PadicHodge.xiD p A ^ κ * (↑u⁻¹ * d) := by
      rw [mul_add, Units.inv_mul_cancel_left]; ring

theorem poly_diff {κ m : ℕ} (q : (PadicHodge.AinfWithCoefficients p A)[X]) (r0 : PadicHodge.AinfWithCoefficients p A) {v : PadicHodge.BdRPlusWithCoefficients p A}
    (hv : PadicHodge.IsSmallInDeRham p A κ m (PadicHodge.coeffAinfToBdRPlus p A r0 - v)) :
    PadicHodge.IsSmallInDeRham p A κ m (q.eval₂ (PadicHodge.coeffAinfToBdRPlus p A) v - q.eval₂ (PadicHodge.coeffAinfToBdRPlus p A) (PadicHodge.coeffAinfToBdRPlus p A r0)) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [eval₂_add, eval₂_add, add_sub_add_comm]
    exact small_deRham_add ha hb
  | monomial i a =>
    rw [eval₂_monomial, eval₂_monomial, ← mul_sub]
    have hv0 : PadicHodge.IsSmallInDeRham p A κ 0 v := by
      have h := smD_sub₂ (smD_zero_rD r0) (small_deRham_mono hv (Nat.zero_le m))
      rwa [sub_sub_cancel] at h
    have hi : PadicHodge.IsSmallInDeRham p A κ m (v ^ i - PadicHodge.coeffAinfToBdRPlus p A r0 ^ i) := by
      induction i with
      | zero => exact ⟨0, 0, by simp⟩
      | succ j ih =>
        have e : v ^ (j + 1) - PadicHodge.coeffAinfToBdRPlus p A r0 ^ (j + 1) =
            (v ^ j - PadicHodge.coeffAinfToBdRPlus p A r0 ^ j) * v - PadicHodge.coeffAinfToBdRPlus p A (r0 ^ j) * (PadicHodge.coeffAinfToBdRPlus p A r0 - v) := by
          rw [map_pow]; ring
        rw [e]
        exact smD_sub₂ (small_deRham_mono (small_deRham_mul ih hv0) (by omega)) (small_deRham_mono (small_deRham_mul (smD_zero_rD _) hv) (by omega))
    exact small_deRham_mono (small_deRham_mul (smD_zero_rD a) hi) (by omega)

theorem perturb {N : ℕ} {κ C B b₀ ck m₀ : ℕ} (ι : PadicHodge.BmaxPlusWithCoefficients p A →+* PadicHodge.BdRPlusWithCoefficients p A) (hι : PadicHodge.IsIota p A ι)
    (Xi Xm : Matrix (Fin N) (Fin N) (PadicHodge.BmaxPlusWithCoefficients p A)) (hX : Xi * Xm = 1)
    (T : Matrix (Fin N) (Fin N) (PadicHodge.BmaxPlusWithCoefficients p A)[X]) (Q : Matrix (Fin N) (Fin N) (PadicHodge.AinfWithCoefficients p A)[X])
    (hQ : ∀ i j, Polynomial.C ((p : PadicHodge.BmaxPlusWithCoefficients p A) ^ B) * T i j = (Q i j).map (PadicHodge.rB p A))
    (r0 : PadicHodge.AinfWithCoefficients p A) (v : PadicHodge.BdRPlusWithCoefficients p A) (hv : PadicHodge.IsSmallInDeRham p A κ m₀ (PadicHodge.coeffAinfToBdRPlus p A r0 - v))
    (h1 : ∀ i j, PadicHodge.IsPowMultipleOfAmax p A ck ((p : PadicHodge.BmaxPlusWithCoefficients p A) ^ b₀ * (Xm - T.map (Polynomial.eval (PadicHodge.rB p A r0))) i j))
    (h2 : ∀ i j, PadicHodge.IsPowMultipleOfAmax p A 0 ((p : PadicHodge.BmaxPlusWithCoefficients p A) ^ b₀ * Xi i j))
    (hck : κ + C + (b₀ + b₀) ≤ ck) (hm : b₀ + κ + B + C ≤ m₀) :
    ∀ i j, PadicHodge.IsSmallInDeRham p A κ C ((Xi.map ι * T.map (Polynomial.eval₂ ι v) - 1) i j) := by
  intro i j
  have h1' : Xi.map ι * Xm.map ι = 1 := by
    rw [← Matrix.map_mul, hX, Matrix.map_one ι (map_zero _) (map_one _)]
  rw [← h1', ← Matrix.mul_sub, Matrix.mul_apply]
  refine smD_finset_sum _ _ fun l _ => ?_
  have e : (T.map (Polynomial.eval₂ ι v) - Xm.map ι) l j =
      ((T l j).eval₂ ι v - (T l j).eval₂ ι (ι (PadicHodge.rB p A r0))) -
        ι ((Xm - T.map (Polynomial.eval (PadicHodge.rB p A r0))) l j) := by
    simp only [Matrix.sub_apply, Matrix.map_apply, map_sub, ← Polynomial.eval₂_hom]
    ring
  rw [Matrix.map_apply, e, mul_sub]
  refine smD_sub₂ ?_ ?_
  · apply smD_of_prime_pow_mul (a := b₀ + κ + B)
    have ha : PadicHodge.IsSmallInDeRham p A κ 0 (ι ((p : PadicHodge.BmaxPlusWithCoefficients p A) ^ (b₀ + κ) * Xi i l)) := by
      apply hι.2
      obtain ⟨z, hz⟩ := h2 i l
      refine ⟨z, ?_⟩
      rw [add_comm b₀, pow_add, mul_assoc, hz, pow_zero, one_mul]
    have hev : ∀ x, (p : PadicHodge.BdRPlusWithCoefficients p A) ^ B * (T l j).eval₂ ι x = (Q l j).eval₂ (PadicHodge.coeffAinfToBdRPlus p A) x := by
      intro x
      have hc := congrArg (Polynomial.eval₂ ι x) (hQ l j)
      rw [eval₂_mul, eval₂_C, map_pow, map_natCast, eval₂_map] at hc
      rw [hc, show ι.comp (PadicHodge.rB p A) = PadicHodge.coeffAinfToBdRPlus p A from RingHom.ext hι.1]
    have hb := poly_diff (Q l j) r0 hv
    have := small_deRham_mono (small_deRham_mul ha hb) (show b₀ + κ + B + C ≤ 0 + m₀ by omega)
    convert this using 1
    rw [← hev, ← hev, hι.1, map_mul, map_pow, map_natCast, pow_add]
    ring
  · rw [← map_mul]
    apply smD_of_prime_pow_mul (a := b₀ + b₀)
    obtain ⟨z, hz⟩ := h2 i l
    obtain ⟨w, hw⟩ := h1 l j
    have key : (p : PadicHodge.BdRPlusWithCoefficients p A) ^ (b₀ + b₀) * ι (Xi i l * (Xm - T.map (Polynomial.eval (PadicHodge.rB p A r0))) l j) =
        (p : PadicHodge.BdRPlusWithCoefficients p A) ^ (ck - κ) * ι ((p : PadicHodge.BmaxPlusWithCoefficients p A) ^ κ * algebraMap _ _ (z * w)) := by
      rw [← map_natCast ι, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
      congr 1
      rw [pow_add, mul_mul_mul_comm, hz, pow_zero, one_mul, hw, ← mul_assoc ((p : PadicHodge.BmaxPlusWithCoefficients p A) ^ (ck - κ)), ← pow_add,
        Nat.sub_add_cancel (by omega), map_mul]
      ring
    rw [key]
    exact small_deRham_mono (small_deRham_mul (smD_prime_pow _) (hι.2 κ _ ⟨z * w, rfl⟩)) (by omega)

end per
end ArtinAllFieldsProofs.PerturbationEstimate
