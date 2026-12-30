import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
namespace ArtinAllFields.OperatorCalculus.Mod
open Polynomial Finset IsLocalRing

variable {R E : Type} [CommRing R] [Ring E] [Algebra R E]

structure Solv (w : ℕ → E) : Prop where
  ex : ∀ c : ℕ → E, ∃ x : ℕ → E, ∀ n, x n = c n + w n * x (n + 1)
  un : ∀ x : ℕ → E, (∀ n, x n = w n * x (n + 1)) → ∀ n, x n = 0

theorem Solv.commute {w c x : ℕ → E} (h : Solv w) (hx : ∀ n, x n = c n + w n * x (n + 1)) {y : E} (hw : ∀ n, w n * y = y * w n)
    (hc : ∀ n, c n * y = y * c n) (n : ℕ) : y * x n = x n * y :=
  sub_eq_zero.1 (h.un (fun n => y * x n - x n * y) (fun n => by
    rw [hx n, mul_add, add_mul, hc, ← mul_assoc, ← hw]; noncomm_ring) n)

def Drazin (V u : R[X]) : Prop := V ∣ u * u * X - u ∧ ∀ y, IsCoprime V (1 - y * (X * (1 - u * X)))

theorem Drazin.unique {V u v : R[X]} (h : Drazin V u) (k : Drazin V v) : V ∣ u - v := by
  have key {u v : R[X]} (h : Drazin V u) (k : Drazin V v) : V ∣ u * (1 - v * X) := by
    obtain ⟨a, ha⟩ := h.1
    obtain ⟨b, hb⟩ := k.1
    exact (k.2 u).dvd_of_dvd_mul_right ⟨-u * X * b - a * (1 - v * X) ^ 2, by linear_combination -u * X * hb - (1 - v * X) ^ 2 * ha⟩
  exact ((key h k).sub (key k h)).trans (dvd_of_eq (by ring))

theorem exists_limit {z : E} {W u : ℕ → R[X]} (reg : ∀ n, W n ∈ nonZeroDivisors _) (s : Solv fun n => aeval z (W n))
    (h : ∀ n, Drazin (∏ i ∈ range n, W i) (u n)) : ∃ (B : Type) (_ : CommRing B) (φ : R[X] →+* B) (j : B →+* E) (v : B),
      (∀ P, j (φ P) = aeval z P) ∧ v * v * φ X = v ∧ ∀ n, φ (W n) ∣ v - φ (u (n + 1)) := by
  obtain ⟨B, _, φ, j, hj, s⟩ : ∃ (B : Type) (_ : CommRing B) (φ : R[X] →+* B) (j : B →+* E),
      (∀ P, j (φ P) = aeval z P) ∧ Solv fun n => φ (W n) := by
    let C := Subring.centralizer (Set.range (aeval (R := R) z))
    have co (P Q : R[X]) := ((Commute.all P Q).map (aeval z)).eq
    refine ⟨Subring.center C, inferInstance, ((aeval z).toRingHom.codRestrict C fun P => Set.forall_mem_range.2 fun Q => co Q P).codRestrict _
      fun P => Subring.mem_center_iff.2 fun y => Subtype.ext (y.2 _ ⟨P, rfl⟩).symm, C.subtype.comp (Subring.subtype _), fun _ => rfl, fun c => ?_,
      fun x e n => Subtype.ext (Subtype.ext (s.un (fun n => (x n).1.1) (fun n => congr($(e n).1.1)) n))⟩
    obtain ⟨x, e⟩ := s.ex fun n => (c n).1.1
    exact ⟨fun n => ⟨⟨x n, Set.forall_mem_range.2 fun P => s.commute e (fun _ => co _ P) (fun n => ((c n).1.2 _ ⟨P, rfl⟩).symm) n⟩,
      Subring.mem_center_iff.2 fun y => Subtype.ext (s.commute e (fun _ => y.2 _ ⟨_, rfl⟩)
        (fun n => congr($(Subring.mem_center_iff.1 (c n).2 y).1).symm) n)⟩, fun n => Subtype.ext (Subtype.ext (e n))⟩
  have dv (n) : ∏ i ∈ range n, W i ∣ ∏ i ∈ range (n + 1), W i := ⟨_, prod_range_succ _ _⟩
  choose c hc using fun n => Drazin.unique ⟨(dv n).trans (h (n + 1)).1, fun y => ((h (n + 1)).2 y).of_isCoprime_of_dvd_left (dv n)⟩ (h n)
  choose t ht using fun n => (h n).1
  simp only [sub_eq_iff_eq_add] at hc
  have step (n) : t n + (2 * X * u n - 1) * c n + X * (∏ i ∈ range n, W i) * c n ^ 2 = W n * t (n + 1) := by
    refine (mul_cancel_left_mem_nonZeroDivisors (prod_mem (t := range n) fun i _ => reg i)).1 ?_
    have := ht (n + 1)
    rw [hc, prod_range_succ] at this
    linear_combination this - ht n
  obtain ⟨x, hx⟩ := s.ex fun n => φ (c n)
  have y := s.un (fun n => φ (t n) + (2 * φ X * φ (u n) - 1) * x n + φ X * φ (∏ i ∈ range n, W i) * x n ^ 2) (fun n => by
    have := congrArg φ (step n)
    rw [hx n, hc, prod_range_succ]
    simp only [map_add, map_mul, map_sub, map_pow, map_one, map_ofNat] at this ⊢
    linear_combination this) 0
  have e (n) : φ (u 0) + x 0 - φ (u n) = φ (∏ i ∈ range n, W i) * x n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hc, prod_range_succ, map_add, map_mul, map_mul]
      linear_combination ih + φ (∏ i ∈ range n, W i) * hx n
  refine ⟨B, _, φ, j, φ (u 0) + x 0, hj, ?_, fun n => ?_⟩
  · have := congrArg φ (ht 0)
    simp only [prod_range_zero, map_mul, map_sub, map_one] at this y
    linear_combination this + y
  · rw [e]
    exact (_root_.map_dvd φ (dvd_prod_of_mem W (self_mem_range_succ n))).mul_right _

variable (R) in
def lowestCoeffOnePolynomials : Submonoid R[X] where
  carrier := {V | ∃ (a : ℕ) (r : R[X]), V = X ^ a * (1 - X * r)}
  one_mem' := ⟨0, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, r, rfl⟩ ⟨b, s, rfl⟩
    exact ⟨a + b, r + s - X * r * s, by ring⟩

theorem exists_proj {z : E} {W : ℕ → R[X]} (h : ∀ n, W n ∈ lowestCoeffOnePolynomials R) (s : Solv fun n => aeval z (W n)) :
    ∃ e v : E, e * e = e ∧ v * z = e ∧ z * v = e ∧ (∀ k : ℕ, z ^ k ∣ e) ∧ ∀ n, ∃ k : ℕ, aeval z (W n) ∣ (z - e * z) ^ k := by
  have ex (V) (h : V ∈ lowestCoeffOnePolynomials R) : ∃ (u : R[X]) (k : ℕ), Drazin V u ∧ V ∣ (X * (1 - u * X)) ^ k := by
    obtain ⟨a, r, rfl⟩ := h
    have d : 1 - X * r ∣ 1 - X ^ a * r ^ (a + 1) * X := (one_sub_dvd_one_sub_pow _ (a + 1)).trans (dvd_of_eq (by ring))
    have n := mul_dvd_mul (pow_dvd_pow X (a.le_add_right 1)) (dvd_pow d a.add_one_ne_zero)
    rw [← mul_pow] at n
    refine ⟨_, _, ⟨(mul_dvd_mul_left _ d).trans ⟨-r ^ (a + 1), by ring⟩, fun y => ?_⟩, n⟩
    exact .of_isCoprime_of_dvd_left (.of_isCoprime_of_dvd_right ⟨y ^ (a + 1), 1, by rw [mul_pow y]; ring⟩ (one_sub_dvd_one_sub_pow _ (a + 1))) n
  choose u k hu hk using fun n => ex _ (prod_mem (t := range n) fun i _ => h i)
  obtain ⟨B, _, φ, j, v, hj, hv, d⟩ := exists_limit (fun n => by
    obtain ⟨a, r, e⟩ := h n
    exact mem_nonzeroDivisors_of_coeff_mem (0 + a) (by rw [e, coeff_X_pow_mul]; simp)) s hu
  have hz : j (φ X) = z := by rw [hj, aeval_X]
  have i : IsIdempotentElem (v * φ X) := by rw [IsIdempotentElem]; linear_combination φ X * hv
  refine ⟨j (v * φ X), j v, i.map j, by simp [hz], by simp [hz, mul_comm v], fun k => ?_, fun n => ⟨k (n + 1), ?_⟩⟩
  · rw [← hz, ← map_pow, ← i.pow_succ_eq k]
    exact _root_.map_dvd j ⟨v ^ (k + 1) * φ X, by ring⟩
  · have a := _root_.map_dvd φ ((dvd_prod_of_mem W (self_mem_range_succ n)).trans (hk (n + 1)))
    rw [map_pow] at a
    have b := (dvd_sub_left a).1 (((d n).trans ⟨-φ X ^ 2, by simp; ring⟩).trans (sub_dvd_pow_sub_pow (φ X - v * φ X * φ X) _ _))
    simpa [hj] using _root_.map_dvd j b

theorem exists_drazin {S : Type} [CommRing S] (I : Ideal S) [HenselianRing S I] [IsArtinianRing (S ⧸ I)] (x : S) :
    ∃ u, u * u * x = u ∧ ∀ y, IsUnit (1 - y * (x * (1 - u * x))) := by
  have := isLocalHom_of_le_jacobson_bot I HenselianRing.jac
  obtain ⟨n, y, h⟩ := IsArtinian.exists_pow_succ_smul_dvd (Ideal.Quotient.mk I x) (1 : S ⧸ I)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [smul_eq_mul, Nat.succ_eq_add_one] at h
  have hI (s) : s ∈ I ↔ Ideal.Quotient.mk I s = 0 := Ideal.Quotient.eq_zero_iff_mem.symm
  have H := HenselianRing.is_henselian (I := I) (X ^ 2 - X) (by nontriviality S; monicity!) ((x * y) ^ (n + 1))
  set q := Ideal.Quotient.mk I
  have pw (k) : q x ^ n * (q x * q y) ^ k = q x ^ n := by
    induction k using Nat.rec with
    | zero => simp
    | succ k ih => rw [Nat.succ_eq_add_one]; linear_combination q x * q y * ih + h
  have i : ((q x * q y) ^ (n + 1)) ^ 2 = (q x * q y) ^ (n + 1) := by linear_combination q x * q y ^ (n + 1) * pw (n + 1)
  obtain ⟨e, r, m⟩ := H (by simp [hI, i]) (.of_mul_eq_one (2 * (q x * q y) ^ (n + 1) - 1) (by simp [map_ofNat]; linear_combination 4 * i))
  replace r : e ^ 2 - e = 0 := by simpa using r
  replace m : q e = (q x * q y) ^ (n + 1) := by simpa [hI, sub_eq_zero] using m
  obtain ⟨w, hw⟩ := (IsUnit.of_map q ((x * y) ^ (n + 1) + 1 - e) (by simp [m])).exists_right_inv
  have ux : e * w * y * (x * y) ^ n * x = e := by linear_combination e * hw + w * r
  refine ⟨e * w * y * (x * y) ^ n, by rw [mul_assoc, ux]; linear_combination w * y * (x * y) ^ n * r, fun t => .of_map q _ ?_⟩
  rw [ux, map_sub, map_one]
  refine IsNilpotent.isUnit_one_sub ⟨n + 1, ?_⟩
  have : q x ^ n * q (1 - e) = 0 := by simp [m, mul_sub, pw]
  rw [map_mul, map_mul]
  linear_combination q t ^ (n + 1) * q x * q (1 - e) ^ n * this

variable [IsNoetherianRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]

theorem drazin_of_monic {V : R[X]} (h : V.Monic) : ∃ u, Drazin V u := by
  have := h.finite_adjoinRoot
  have := (IsAdicComplete.map_algebraMap_iff (S := AdjoinRoot V) _ _).2 (ArtinSoluble.CA.isAdicComplete_of_finite (M := AdjoinRoot V) (maximalIdeal R))
  have : IsArtinianRing (R ⧸ maximalIdeal R) := inferInstanceAs (IsArtinianRing (ResidueField R))
  have := Module.Finite.of_restrictScalars_finite R (R ⧸ maximalIdeal R) (AdjoinRoot V ⧸ (maximalIdeal R).map (algebraMap R (AdjoinRoot V)))
  have := IsArtinianRing.of_finite (R ⧸ maximalIdeal R) (AdjoinRoot V ⧸ (maximalIdeal R).map (algebraMap R (AdjoinRoot V)))
  obtain ⟨u, a, b⟩ := exists_drazin ((maximalIdeal R).map (algebraMap R (AdjoinRoot V))) (AdjoinRoot.root V)
  obtain ⟨u, rfl⟩ := AdjoinRoot.mk_surjective u
  refine ⟨u, AdjoinRoot.mk_eq_mk.1 a, fun y => ?_⟩
  obtain ⟨w, e⟩ := (b (AdjoinRoot.mk V y)).exists_left_inv
  obtain ⟨w, rfl⟩ := AdjoinRoot.mk_surjective w
  obtain ⟨t, ht⟩ : V ∣ w * (1 - y * (X * (1 - u * X))) - 1 := AdjoinRoot.mk_eq_mk.1 (by simpa using e)
  exact ⟨-t, w, by linear_combination ht⟩

theorem exists_clean {z : E} {W : ℕ → R[X]} (h : ∀ n, (W n).Monic) (s : Solv fun n => aeval z (W n)) :
    ∃ e : E, e * e = e ∧ z ∣ e ∧ Commute e z ∧ ∀ n, ∃ y, Commute y (1 - z + z * e) ∧ aeval z (W n) ∣ 1 - y * (1 - z + z * e) := by
  choose u hu using fun n => drazin_of_monic (monic_prod_of_monic (range n) W fun i _ => h i)
  obtain ⟨B, _, φ, j, v, hj, hv, d⟩ := exists_limit (fun n => (h n).mem_nonZeroDivisors) s hu
  have i : IsIdempotentElem (φ X * v) := by rw [IsIdempotentElem]; linear_combination φ X * hv
  refine ⟨j (φ X * v), i.map j, by simp [hj], by simpa [hj] using (Commute.all (φ X * v) (φ X)).map j, fun n => ?_⟩
  obtain ⟨a, y, e⟩ := (((hu (n + 1)).2 1).of_isCoprime_of_dvd_left (dvd_prod_of_mem W (self_mem_range_succ n))).map φ
  obtain ⟨t, ht⟩ := d n
  simp only [map_sub, map_mul, map_one] at e
  have : φ (W n) ∣ 1 - y * (1 - φ X + φ X * (φ X * v)) := ⟨a - y * φ X ^ 2 * t, by linear_combination -e - y * φ X ^ 2 * ht⟩
  exact ⟨j y, by simpa [hj] using (Commute.all y (1 - φ X + φ X * (φ X * v))).map j, by simpa [hj] using _root_.map_dvd j this⟩

end ArtinAllFields.OperatorCalculus.Mod
