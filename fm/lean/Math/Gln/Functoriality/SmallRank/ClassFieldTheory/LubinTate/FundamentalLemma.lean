import Mathlib
section
open PowerSeries
namespace ClassFieldsTheory.LT
variable {R : Type} [CommRing R]

lemma fix (Φ : R⟦X⟧ → R⟦X⟧) (hc : ∀ n G G', X ^ n ∣ G - G' → X ^ n ∣ Φ G - Φ G')
    (hs : ∀ n G, X ^ (n + 1) ∣ Φ G → ∃ r, X ^ (n + 2) ∣ Φ (G + C r * X ^ (n + 1))) (G0 : R⟦X⟧)
    (h0 : X ∣ Φ G0) : ∃ G, Φ G = 0 ∧ X ∣ G - G0 := by
  choose r hr using hs
  let s : (n : ℕ) → {G // X ^ (n + 1) ∣ Φ G} := fun n => Nat.rec ⟨G0, by simpa using h0⟩
    (fun n G => ⟨G.1 + C (r n G.1 G.2) * X ^ (n + 1), hr n G.1 G.2⟩) n
  have h1 : ∀ m n, m ≤ n → X ^ (m + 1) ∣ (s n).1 - (s m).1 := fun m n h => by
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      have : (s (n + 1)).1 - (s m).1 = (s n).1 - (s m).1 + C (r n (s n).1 (s n).2) * X ^ (n + 1) := by
        rw [show (s (n + 1)).1 = (s n).1 + C (r n (s n).1 (s n).2) * X ^ (n + 1) from rfl]; ring
      rw [this]
      exact ih.add ((pow_dvd_pow _ (by omega)).mul_left _)
  have h2 : ∀ n, X ^ (n + 1) ∣ (mk fun m => coeff m (s m).1) - (s n).1 := fun n => by
    refine X_pow_dvd_iff.2 fun m hm => ?_
    have := X_pow_dvd_iff.1 (h1 m n (by omega)) m (by omega)
    rw [map_sub] at this ⊢
    rw [coeff_mk]; linear_combination -this
  refine ⟨_, ?_, by simpa [s] using h2 0⟩
  ext n
  have := (hc _ _ _ (h2 n)).add (s n).2
  rw [sub_add_cancel] at this
  exact X_pow_dvd_iff.1 this n (by omega)

lemma binom {A : Type} [CommRing A] {p : A} {q : ℕ} (h2 : 2 ≤ q)
    (h : ∀ i, 0 < i → i < q → p ∣ (q.choose i : A)) : ∃ S : A → A → A,
    (∀ y z, (y + z) ^ q = y ^ q + z ^ q + p * y * z * S y z) ∧ ∀ y z z', z - z' ∣ S y z - S y z' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h2
  choose! c hc using h
  refine ⟨fun y z => ∑ i ∈ Finset.range (k + 1), c (i + 1) * y ^ i * z ^ (k - i), fun y z => ?_,
    fun y z z' => ?_⟩
  · rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ', Finset.mul_sum]
    have : ∀ i ∈ Finset.range (k + 1), y ^ (i + 1) * z ^ (k + 2 - (i + 1)) * ((k + 2).choose (i + 1) : A) =
        p * y * z * (c (i + 1) * y ^ i * z ^ (k - i)) := fun i hi => by
      have := Finset.mem_range.1 hi
      rw [hc _ (by omega) (by omega), show k + 2 - (i + 1) = k - i + 1 by omega]; ring
    rw [Finset.sum_congr rfl this]; simp; ring
  · rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [← mul_sub]; exact (sub_dvd_pow_sub_pow _ _ _).mul_left _

structure Fr (π : R) (q : ℕ) (σ : R →+* R) (φ : R⟦X⟧ →+* R⟦X⟧) : Prop where
  two : 2 ≤ q
  reg : ∀ r, π * r = 0 → r = 0
  bin : ∀ i, 0 < i → i < q → π ∣ (q.choose i : R)
  frob : ∀ r, π ∣ σ r - r ^ q
  c : ∀ r, φ (C r) = C (σ r)
  x : φ X = C π * X + X ^ q

lemma C_dvd {π : R} {G : R⟦X⟧} : C π ∣ G ↔ ∀ n, π ∣ coeff n G := by
  refine ⟨by rintro ⟨H, rfl⟩ n; simp, fun h => ?_⟩
  choose c hc using h
  exact ⟨mk c, by ext n; simp [hc]⟩
lemma split (G : R⟦X⟧) : ∃ H, G = C (constantCoeff G) + X * H :=
  ⟨_, by rw [add_comm]; exact eq_X_mul_shift_add_const G⟩

section
variable {π : R} {q : ℕ} {φ : R⟦X⟧ →+* R⟦X⟧} (h2 : 2 ≤ q) (hx : φ X = C π * X + X ^ q)
include h2 hx
lemma phi_pow (n : ℕ) : X ^ (n + 1) ∣ φ (X ^ n) - C (π ^ n) * X ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h2
  have := sub_dvd_pow_sub_pow (C π + X ^ (k + 1) : R⟦X⟧) (C π) n
  rw [add_sub_cancel_left] at this
  rw [map_pow, hx, map_pow, show C π * X + X ^ (k + 2) = (C π + X ^ (k + 1) : R⟦X⟧) * X by ring, mul_pow,
    ← sub_mul, pow_succ' X n]
  exact mul_dvd_mul_right ((dvd_pow_self _ (by omega)).trans this) _
lemma phi_dvd {n : ℕ} {G : R⟦X⟧} (h : X ^ n ∣ G) : X ^ n ∣ φ G := by
  obtain ⟨H, rfl⟩ := h
  rw [map_mul]
  refine Dvd.dvd.mul_right ?_ _
  simpa using ((pow_dvd_pow X n.le_succ).trans (phi_pow h2 hx n)).add (dvd_mul_left (X ^ n) (C (π ^ n)))
theorem uniq {σ : R →+* R} (hc : ∀ r, φ (C r) = C (σ r)) {ϖ : R}
    (hi : ∀ n r, ϖ * r = π ^ (n + 2) * σ r → r = 0) {y y' : R⟦X⟧} (h : φ y = C ϖ * y + y ^ q)
    (h' : φ y' = C ϖ * y' + y' ^ q) (d : X ∣ y) (d' : X ∣ y') (e : X ^ 2 ∣ y - y') : y = y' := by
  have : ∀ n, X ^ (n + 2) ∣ y - y' := fun n => by
    induction n with
    | zero => exact e
    | succ n ih =>
      obtain ⟨H, hH⟩ := ih
      obtain ⟨H', hH'⟩ := split H
      set r := constantCoeff H
      have e1 : X ^ (n + 3) ∣ y ^ q - y' ^ q := by
        rw [← Commute.mul_geom_sum₂ (Commute.all y y'), hH, pow_succ X (n + 2)]
        refine mul_dvd_mul (dvd_mul_right _ _) (Finset.dvd_sum fun i _ => ?_)
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact (d'.trans (dvd_pow_self _ (by omega))).mul_left _
        · exact (d.trans (dvd_pow_self _ (by omega))).mul_right _
      have e2 : φ (y - y') = C ϖ * (y - y') + (y ^ q - y' ^ q) := by rw [map_sub, h, h']; ring
      have e3 : y - y' = C r * X ^ (n + 2) + X ^ (n + 3) * H' := by rw [hH, hH']; ring
      have e4 := ((((phi_pow h2 hx (n + 2)).mul_left (C (σ r))).add
        (phi_dvd h2 hx (dvd_mul_right (X ^ (n + 3)) H'))).sub e1).sub
          ((dvd_mul_right (X ^ (n + 3)) H').mul_left (C ϖ))
      rw [e3, map_add, map_mul φ, hc] at e2
      have e5 : X ^ (n + 3) ∣ (C (ϖ * r - π ^ (n + 2) * σ r) * X ^ (n + 2) : R⟦X⟧) := by
        convert e4 using 1
        simp only [map_sub, map_mul C]
        linear_combination -e2
      have := X_pow_dvd_iff.1 e5 (n + 2) (by omega)
      rw [coeff_C_mul, coeff_X_pow_self, mul_one, sub_eq_zero] at this
      rw [e3, hi _ _ this]; simp
  rw [← sub_eq_zero]
  ext n
  exact X_pow_dvd_iff.1 (this n) n (by omega)
end

variable {π : R} {q : ℕ} {σ : R →+* R} {φ : R⟦X⟧ →+* R⟦X⟧}
lemma Fr.C_uniformizer_dvd_choose (F : Fr π q σ φ) (i) (a : 0 < i) (b : i < q) : (C π : R⟦X⟧) ∣ q.choose i := by
  simpa using map_dvd (C : R →+* R⟦X⟧) (F.bin i a b)
lemma Fr.delta (F : Fr π q σ φ) (G : R⟦X⟧) : C π ∣ φ G - G ^ q := by
  obtain ⟨S, hS, -⟩ := binom F.two F.C_uniformizer_dvd_choose
  have hp : ∀ p : Polynomial R, C π ∣ φ p - (p : R⟦X⟧) ^ q := fun p => by
    induction p using Polynomial.induction_on with
    | C a => simpa [F.c] using map_dvd (C : R →+* R⟦X⟧) (F.frob a)
    | add p p' h h' =>
      rw [Polynomial.coe_add, map_add, hS]
      convert (h.add h').sub (dvd_mul_right _ (p * p' * S p p')) using 1; ring
    | monomial n a h =>
      simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X] at h ⊢
      rw [pow_succ, ← mul_assoc, map_mul φ _ X, F.x, mul_pow _ X]
      convert (h.mul_right (X ^ q)).add (dvd_mul_right _ (φ (C a * X ^ n) * X)) using 1; ring
  refine C_dvd.2 fun n => ?_
  have d : X ^ (n + 1) ∣ G - ((trunc (n + 1) G : Polynomial R) : R⟦X⟧) := X_pow_dvd_iff.2 fun m hm => by
    simp [coeff_trunc, hm]
  have := X_pow_dvd_iff.1 ((phi_dvd F.two F.x d).sub (d.trans (sub_dvd_pow_sub_pow _ _ q))) n (by omega)
  have e := C_dvd.1 (hp (trunc (n + 1) G)) n
  simp only [map_sub] at this e ⊢
  convert e using 1; linear_combination this
lemma Fr.cancel (F : Fr π q σ φ) {n} {G : R⟦X⟧} (h : X ^ n ∣ C π * G) : X ^ n ∣ G :=
  X_pow_dvd_iff.2 fun m hm => F.reg _ (by simpa using X_pow_dvd_iff.1 h m hm)

theorem Fr.ex (F : Fr π q σ φ) {u : R} (hs : ∀ n s, ∃ r, u * r - π ^ (n + 1) * σ r = s) {y w : R⟦X⟧}
    (hy : φ y = C (u * π) * y + y ^ q) (hw : φ w = C π * w + w ^ q) (dy : X ∣ y) (dw : X ∣ w) {g : R}
    (hg : σ g = u * g) : ∃ G, constantCoeff G = g ∧
      φ (y + w * G) = C (u * π) * (y + w * G) + (y + w * G) ^ q := by
  obtain ⟨S, hS, hS'⟩ := binom F.two F.C_uniformizer_dvd_choose
  choose δ hδ using F.delta
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' F.two
  let N : R⟦X⟧ → R⟦X⟧ := fun G => w ^ (k + 1) * δ G - y * (G * S y (w * G))
  have dw' : X ∣ w ^ (k + 1) := dw.trans (dvd_pow_self _ (by omega))
  have hN : ∀ n G G', X ^ n ∣ G - G' → X ^ (n + 1) ∣ N G - N G' := fun n G G' h => by
    have a1 : X ^ n ∣ δ G - δ G' := F.cancel (by
      rw [mul_sub, ← hδ, ← hδ]
      convert (phi_dvd F.two F.x h).sub (h.trans (sub_dvd_pow_sub_pow _ _ q)) using 1
      rw [map_sub]; ring)
    have a2 : X ^ n ∣ S y (w * G) - S y (w * G') :=
      (h.mul_left w).trans (by rw [mul_sub]; exact hS' _ _ _)
    rw [pow_succ']
    convert (mul_dvd_mul dw' a1).sub (mul_dvd_mul dy ((a2.mul_left G).add (h.mul_right (S y (w * G'))))) using 1
    simp only [N]; ring
  obtain ⟨G, h1, h2⟩ := fix (fun G => φ G - C u * G + N G) (fun n G G' h => by
      convert ((phi_dvd F.two F.x h).sub (h.mul_left (C u))).add
        ((pow_dvd_pow X n.le_succ).trans (hN n G G' h)) using 1
      rw [map_sub]; ring)
    (fun n G h => by
      obtain ⟨H, hH⟩ := h
      obtain ⟨H', hH'⟩ := split H
      obtain ⟨r, hr⟩ := hs n (constantCoeff H)
      refine ⟨r, ?_⟩
      have a := hN (n + 1) (G + C r * X ^ (n + 1)) G (by simp)
      rw [← hr] at hH'
      convert (a.add ((phi_pow F.two F.x (n + 1)).mul_left (C (σ r)))).add
        (dvd_mul_right (X ^ (n + 2)) H') using 1
      rw [hH'] at hH
      simp only [map_sub, map_mul C] at hH
      rw [map_add, map_mul φ, F.c]
      linear_combination hH) (C g) (by
      simp only [F.c, hg, map_mul, sub_self, zero_add]
      exact (dw'.mul_right _).sub (dy.mul_right _))
  refine ⟨G, by simpa [sub_eq_zero] using X_dvd_iff.1 h2, ?_⟩
  rw [map_add, map_mul, hy, hw, hS, map_mul C]
  have := hδ G
  simp only [N] at h1
  rw [mul_pow, hk] at *
  linear_combination C π * w * h1 + w ^ (k + 2) * this
end ClassFieldsTheory.LT
end
section
open PowerSeries Filter Topology
noncomputable section
namespace ClassFieldsTheory.LT
variable {R : Type} [CommRing R] {F : Type} [NormedField F] [CompleteSpace F] [IsUltrametricDist F]
  {ι : R →+* F} (hι : ∀ r, ‖ι r‖ ≤ 1) {z : F} (hz : ‖z‖ < 1)
include hι hz
omit [CompleteSpace F] [IsUltrametricDist F] in
lemma summable_norm_coeff_mul_pow₄ (c : R⟦X⟧) : Summable fun n => ‖ι (coeff n c) * z ^ n‖ :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
    rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) (hι _))
    (summable_geometric_of_lt_one (norm_nonneg z) hz)
def E : R⟦X⟧ →+* F where
  toFun c := ∑' n, ι (coeff n c) * z ^ n
  map_zero' := by simp
  map_one' := by rw [tsum_eq_single 0 fun n hn => by simp [coeff_one, hn]]; simp
  map_add' c d := by
    simp only [map_add, add_mul]
    exact (summable_norm_coeff_mul_pow₄ hι hz c).of_norm.tsum_add (summable_norm_coeff_mul_pow₄ hι hz d).of_norm
  map_mul' c d := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_coeff_mul_pow₄ hι hz c) (summable_norm_coeff_mul_pow₄ hι hz d)]
    refine tsum_congr fun n => ?_
    rw [coeff_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, map_mul]; ring
lemma E_def (c : R⟦X⟧) : E hι hz c = ∑' n, ι (coeff n c) * z ^ n := rfl
lemma E_C (r : R) : E hι hz (C r) = ι r := by
  rw [E_def, tsum_eq_single 0 fun n hn => by simp [coeff_C, hn]]; simp
lemma E_X : E hι hz X = z := by
  rw [E_def, tsum_eq_single 1 fun n hn => by simp [coeff_X, hn]]; simp
lemma E_le (c : R⟦X⟧) : ‖E hι hz c‖ ≤ 1 :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun n => by
    rw [norm_mul, norm_pow]; exact mul_le_one₀ (hι _) (by positivity) (pow_le_one₀ (norm_nonneg _) hz.le)
lemma E_le' {c : R⟦X⟧} (h : X ∣ c) : ‖E hι hz c‖ ≤ ‖z‖ := by
  obtain ⟨d, rfl⟩ := h
  rw [map_mul, E_X, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (E_le hι hz d)
lemma E_lt {c : R⟦X⟧} (h : X ∣ c) : ‖E hι hz c‖ < 1 := (E_le' hι hz h).trans_lt hz
lemma E_unit {c : R⟦X⟧} (h : IsUnit (constantCoeff c)) : ‖E hι hz c‖ = 1 := by
  obtain ⟨d, hd⟩ := (isUnit_iff_constantCoeff.2 h).exists_right_inv
  have := congrArg (fun c => ‖E hι hz c‖) hd
  simp only [map_mul, norm_mul, map_one, norm_one] at this
  nlinarith [E_le hι hz c, E_le hι hz d, norm_nonneg (E hι hz c), norm_nonneg (E hι hz d)]
lemma E_coe (p : Polynomial R) : E hι hz p = p.eval₂ ι z := by
  induction p using Polynomial.induction_on' with
  | add p p' h h' => simp [h, h', Polynomial.eval₂_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [E_C, E_X]
lemma E_uniq (ε : R⟦X⟧ →+* F) (h1 : ∀ c, ‖ε c‖ ≤ 1) (h2 : ∀ r, ε (C r) = ι r) (h3 : ε X = z) (c : R⟦X⟧) :
    ε c = E hι hz c := by
  have hp : ∀ p : Polynomial R, ε p = E hι hz p := fun p => by
    induction p using Polynomial.induction_on' with
    | add p p' h h' => simp [h, h']
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [E_C, E_X, h2, h3]
  have : ∀ n, ‖ε c - E hι hz c‖ ≤ 2 * ‖z‖ ^ n := fun n => by
    obtain ⟨d, hd⟩ : X ^ n ∣ c - ((trunc n c : Polynomial R) : R⟦X⟧) := X_pow_dvd_iff.2 fun m hm => by
      simp [coeff_trunc, hm]
    rw [sub_eq_iff_eq_add.1 hd]
    simp only [map_add, map_mul, map_pow, hp, h3, E_X, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, norm_pow]
    rw [mul_comm]
    gcongr
    linarith [norm_sub_le (ε d) (E hι hz d), h1 d, E_le hι hz d]
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz).const_mul 2
  rw [mul_zero] at t
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' t this))
lemma E_subst (c : R⟦X⟧) {d : R⟦X⟧} (h : X ∣ d) :
    E hι hz (c.subst d) = E hι (E_lt hι hz h) c := by
  have hs : HasSubst d := .of_constantCoeff_zero' (X_dvd_iff.1 h)
  refine (E_uniq hι (E_lt hι hz h) ((E hι hz).comp (substAlgHom hs).toRingHom) (fun c => E_le hι hz _)
    (fun r => ?_) ?_ c).symm ▸ ?_
  · simp [coe_substAlgHom, subst_C]; exact E_C hι hz r
  · simp [substAlgHom_X]
  · simp [coe_substAlgHom]
lemma E_map (g : F →+* F) (hg : ∀ x, ‖g x‖ = ‖x‖) (h : ∀ r, g (ι r) = ι r) (c : R⟦X⟧) :
    g (E hι hz c) = E hι ((hg z).trans_lt hz) c :=
  E_uniq hι _ (g.comp (E hι hz)) (fun c => (hg _).trans_le (E_le hι hz c)) (fun r => by simp [E_C, h])
    (by simp [E_X]) c
omit hz in
lemma E_zero {c : R⟦X⟧} (h : X ∣ c) (hz) : E hι (z := 0) hz c = 0 := by simpa using E_le' hι hz h
end ClassFieldsTheory.LT
end
end
section
open PowerSeries
noncomputable section
namespace ClassFieldsTheory.LT
variable {R : Type} [CommRing R]
abbrev ff (π : R) (q : ℕ) : R⟦X⟧ := C π * X + X ^ q
def Br (π : R) (q : ℕ) (a : R) (c : R⟦X⟧) : Prop :=
  coeff 0 c = 0 ∧ coeff 1 c = a ∧ c.subst (ff π q) = C π * c + c ^ q
structure LR (π : R) (q : ℕ) : Prop where
  two : 2 ≤ q
  reg : ∀ r, π * r = 0 → r = 0
  bin : ∀ i, 0 < i → i < q → π ∣ (q.choose i : R)
  frob : ∀ r, π ∣ r - r ^ q
  loc : ∀ r, IsUnit r ∨ π ∣ r
  nu : ¬ IsUnit π
variable {π : R} {q : ℕ} {a b : R} {c d : R⟦X⟧}
lemma X_dvd_lubinTateSeries (π : R) (h : 2 ≤ q) : X ∣ ff π q := (dvd_mul_left _ _).add (dvd_pow_self _ (by omega))
lemma hs {d : R⟦X⟧} (h : X ∣ d) : HasSubst d := .of_constantCoeff_zero' (X_dvd_iff.1 h)
def sb {d : R⟦X⟧} (h : X ∣ d) : R⟦X⟧ →+* R⟦X⟧ := (substAlgHom (hs h)).toRingHom
lemma sb_eq_subst (h : X ∣ d) (c) : sb h c = c.subst d := by simp [sb, coe_substAlgHom]
lemma substHom_C₂ (h : X ∣ d) (r) : sb h (C r) = C r := by rw [sb_eq_subst, subst_C]; rfl
lemma substHom_X₂ (h : X ∣ d) : sb h X = d := by rw [sb_eq_subst, subst_X (hs h)]
lemma Br.dvd (h : Br π q a c) : X ∣ c := X_dvd_iff.2 (by simpa using h.1)
lemma Br.dvd2 (h : Br π q a c) : X ^ 2 ∣ c - C a * X := X_pow_dvd_iff.2 fun m hm => by
  interval_cases m
  · simpa using h.1
  · simp [h.2.1]
lemma Br.mk' (h2 : X ^ 2 ∣ c - C a * X) (h : c.subst (ff π q) = C π * c + c ^ q) : Br π q a c := by
  have := X_pow_dvd_iff.1 h2
  exact ⟨by simpa using this 0 (by omega), by simpa [sub_eq_zero] using this 1 (by omega), h⟩
lemma LR.unit (L : LR π q) (r : R) : IsUnit (1 - π * r) := (L.loc _).resolve_right fun h =>
  L.nu (isUnit_of_dvd_one (by simpa using h.add (dvd_mul_right π r)))
lemma LR.fr (L : LR π q) : Fr π q (RingHom.id R) (sb (X_dvd_lubinTateSeries π L.two)) :=
  ⟨L.two, L.reg, L.bin, L.frob, substHom_C₂ _, substHom_X₂ _⟩
lemma Br.uniq' (h2 : 2 ≤ q) (hi : ∀ n r, π * r = π ^ (n + 2) * r → r = 0) (h : Br π q a c) (h' : Br π q a d) :
    c = d :=
  LT.uniq h2 (substHom_X₂ (X_dvd_lubinTateSeries π h2)) (σ := RingHom.id R) (substHom_C₂ _) hi ((sb_eq_subst _ _).trans h.2.2)
    ((sb_eq_subst _ _).trans h'.2.2) h.dvd h'.dvd (by simpa using h.dvd2.sub h'.dvd2)
lemma Br.uniq (L : LR π q) (h : Br π q a c) (h' : Br π q a d) : c = d :=
  h.uniq' L.two (fun n r e => (L.unit (π ^ n)).mul_right_eq_zero.1 (L.reg _ (by linear_combination e))) h'
lemma isLubinTateEndomorphism_one_X (h : 2 ≤ q) : Br π q 1 X := .mk' (by simp) (subst_X (hs (X_dvd_lubinTateSeries π h)))
lemma isLubinTateEndomorphism_zero (h : 2 ≤ q) : Br π q 0 0 := .mk' (by simp) (by
  rw [← sb_eq_subst (X_dvd_lubinTateSeries π h), map_zero, zero_pow (by omega)]; simp)
lemma ff_subst_eq_C_mul_add_pow (h : X ∣ d) : (ff π q).subst d = C π * d + d ^ q := by
  rw [← sb_eq_subst h]; simp [substHom_C₂, substHom_X₂]
lemma isLubinTateEndomorphism_uniformizer (h : 2 ≤ q) : Br π q π (ff π q) := .mk' (by simpa using pow_dvd_pow X h) (ff_subst_eq_C_mul_add_pow (X_dvd_lubinTateSeries π h))
lemma Br.add (L : LR π q) (h : Br π q a c) (h' : Br π q b d) (g : R) :
    ∃ G, constantCoeff G = g ∧ Br π q (a + b * g) (c + d * G) := by
  obtain ⟨G, h1, h2⟩ := L.fr.ex (u := 1) (fun n s => by
      obtain ⟨v, hv⟩ := (L.unit (π ^ n)).exists_right_inv
      exact ⟨v * s, by simp only [RingHom.id_apply]; linear_combination s * hv⟩)
    (y := c) (w := d) (by rw [one_mul, sb_eq_subst, h.2.2]) (by rw [sb_eq_subst, h'.2.2]) h.dvd h'.dvd (g := g) (by simp)
  refine ⟨G, h1, .mk' ?_ (by rwa [one_mul, sb_eq_subst] at h2)⟩
  obtain ⟨H, hH⟩ := split G
  rw [h1] at hH
  convert (h.dvd2.add (h'.dvd2.mul_right G)).add (dvd_mul_right _ (C b * H)) using 1
  simp only [map_add, map_mul]
  linear_combination C b * X * hH
lemma LR.ex (L : LR π q) (a : R) : ∃ c, Br π q a c := by
  obtain ⟨G, -, h⟩ := (isLubinTateEndomorphism_zero L.two).add L (isLubinTateEndomorphism_one_X L.two) a
  exact ⟨_, by simpa using h⟩
lemma Br.comp (h2 : 2 ≤ q) (h : Br π q a c) (h' : Br π q b d) : Br π q (a * b) (c.subst d) := by
  refine .mk' ?_ ?_
  · have := map_dvd (sb h'.dvd) h.dvd2
    rw [map_pow, map_sub, map_mul, substHom_C₂, substHom_X₂, sb_eq_subst] at this
    convert ((pow_dvd_pow_of_dvd h'.dvd 2).trans this).add (h'.dvd2.mul_left (C a)) using 1
    rw [map_mul]; ring
  · rw [subst_comp_subst_apply (hs h'.dvd) (hs (X_dvd_lubinTateSeries π h2)), h'.2.2, ← ff_subst_eq_C_mul_add_pow h'.dvd,
      ← subst_comp_subst_apply (hs (X_dvd_lubinTateSeries π h2)) (hs h'.dvd), h.2.2, ← sb_eq_subst h'.dvd, ← sb_eq_subst h'.dvd]
    simp [substHom_C₂]
lemma Br.map {S : Type} [CommRing S] (g : R →+* S) (h2 : 2 ≤ q) (h : Br π q a c) :
    Br (g π) q (g a) (c.map g) := by
  refine ⟨by rw [coeff_map, h.1, map_zero], by rw [coeff_map, h.2.1], ?_⟩
  have := map_subst (hs (X_dvd_lubinTateSeries π h2)) (h := g) c
  rw [h.2.2] at this
  have e : MvPowerSeries.map g (ff π q) = ff (g π) q := by
    change PowerSeries.map g _ = _; simp
  rw [← e, ← this]
  change PowerSeries.map g _ = _; simp
lemma Br.of_map {S : Type} [CommRing S] {g : R →+* S} (hg : Function.Injective g) (h2 : 2 ≤ q)
    (h : Br (g π) q (g a) (c.map g)) : Br π q a c := by
  refine ⟨hg (by simpa using h.1), hg (by simpa using h.2.1), map_injective g hg ?_⟩
  have := map_subst (hs (X_dvd_lubinTateSeries π h2)) (h := g) c
  have e : MvPowerSeries.map g (ff π q) = ff (g π) q := by
    change PowerSeries.map g _ = _; simp
  rw [e, h.2.2] at this
  refine this.trans (by simp)

variable {F : Type} [NormedField F] [CompleteSpace F] [IsUltrametricDist F]
  {ι : R →+* F} (hι : ∀ r, ‖ι r‖ ≤ 1) {z : F}
include hι
lemma E_congr {z' : F} (e : z = z') (hz) (hz') (c : R⟦X⟧) : E hι (z := z) hz c = E hι (z := z') hz' c := by
  subst e; rfl
lemma eval_lubinTateSeries (hz : ‖z‖ < 1) : E hι hz (ff π q) = ι π * z + z ^ q := by simp [E_C, E_X]
lemma Br.ev_f (h2 : 2 ≤ q) (h : Br π q a c) (hz : ‖z‖ < 1) {w : F} (hw : ‖w‖ < 1) (e : ι π * z + z ^ q = w) :
    E hι hw c = ι π * E hι hz c + E hι hz c ^ q := by
  rw [E_congr hι (e.symm.trans (eval_lubinTateSeries hι hz).symm) hw (E_lt hι hz (X_dvd_lubinTateSeries π h2)), ← E_subst hι hz c (X_dvd_lubinTateSeries π h2), h.2.2]
  simp [E_C]
lemma Br.ev_mul (L : LR π q) (h : Br π q a c) (h' : Br π q b d) {e} (h'' : Br π q (a * b) e) (hz : ‖z‖ < 1) :
    E hι hz e = E hι (E_lt hι hz h'.dvd) c := by
  rw [h''.uniq L (h.comp L.two h'), E_subst hι hz c h'.dvd]
lemma Br.ev_unit (h : Br π q a c) (ha : IsUnit a) (hz : ‖z‖ < 1) : ‖E hι hz c‖ = ‖z‖ := by
  obtain ⟨H, hH⟩ := h.dvd2
  rw [show c = X * (C a + X * H) by linear_combination hH, map_mul, E_X, norm_mul,
    E_unit hι hz (by simpa), mul_one]
lemma Br.ev_eq (L : LR π q) (h : Br π q a c) (h' : Br π q b d) {w} (h'' : Br π q (a - b) w) (hz : ‖z‖ < 1) :
    E hι hz c = E hι hz d ↔ E hι hz w = 0 := by
  obtain ⟨G, h1, h2⟩ := h'.add L h'' 1
  rw [mul_one, add_sub_cancel] at h2
  have : E hι hz G ≠ 0 := norm_ne_zero_iff.1 (by rw [E_unit hι hz (by simp [h1])]; simp)
  rw [h.uniq L h2]; simp [this]
def Tow (p : F) (q : ℕ) (t : ℕ → F) : Prop := t 0 = 0 ∧ t 1 ≠ 0 ∧ ∀ n, p * t (n + 1) + t (n + 1) ^ q = t n
variable {t : ℕ → F}
omit hι [CompleteSpace F] in
lemma Tow.lt {p : F} (h : Tow p q t) (hp : ‖p‖ < 1) (h2 : 2 ≤ q) (n) : ‖t n‖ < 1 := by
  induction n with
  | zero => simp [h.1]
  | succ n ih =>
    by_contra! hn
    have a : ‖t (n + 1)‖ ≤ ‖t (n + 1) ^ q‖ := by rw [norm_pow]; exact le_self_pow₀ hn (by omega)
    have b : ‖p * t (n + 1)‖ < ‖t (n + 1) ^ q‖ := by
      rw [norm_mul]; exact (mul_lt_of_lt_one_left (by linarith) hp).trans_le a
    rw [← h.2.2 n, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm b.ne, max_eq_right b.le] at ih
    linarith
omit hι [CompleteSpace F] [IsUltrametricDist F] in
lemma Tow.ne {p : F} (h : Tow p q t) (h2 : 2 ≤ q) (n) : t (n + 1) ≠ 0 := by
  induction n with
  | zero => exact h.2.1
  | succ n ih => intro e; rw [← h.2.2, e, zero_pow (by omega)] at ih; simp at ih
lemma Tow.zero (L : LR π q) (h : Tow (ι π) q t) (ht : ∀ n, ‖t n‖ < 1) (n) :
    ∀ {a c}, Br π q a c → (E hι (ht n) c = 0 ↔ π ^ n ∣ a) := by
  induction n with
  | zero => exact fun hc => by simpa using (E_congr hι h.1 _ (by simp) _).trans (E_zero hι hc.dvd _)
  | succ n ih =>
    intro a c hc
    rcases L.loc a with ha | ⟨b, rfl⟩
    · refine iff_of_false (fun e => h.ne L.two n ?_) fun e =>
        L.nu (isUnit_of_dvd_unit ((dvd_pow_self _ (by omega)).trans e) ha)
      rw [← norm_eq_zero, ← hc.ev_unit hι ha (ht _), e, norm_zero]
    · obtain ⟨d, hd⟩ := L.ex b
      rw [hd.ev_mul hι L (isLubinTateEndomorphism_uniformizer L.two) (by rwa [mul_comm]), E_congr hι ((eval_lubinTateSeries hι _).trans (h.2.2 n)) _ (ht n),
        ih hd, pow_succ']
      exact ⟨mul_dvd_mul_left _, fun ⟨k, hk⟩ => ⟨k, sub_eq_zero.1 (L.reg _ (by linear_combination hk))⟩⟩
lemma Tow.inj (L : LR π q) (h : Tow (ι π) q t) (ht : ∀ n, ‖t n‖ < 1) (n) (hc : Br π q a c) (hd : Br π q b d) :
    E hι (ht n) c = E hι (ht n) d ↔ π ^ n ∣ a - b := by
  obtain ⟨w, hw⟩ := L.ex (a - b)
  rw [hc.ev_eq hι L hd hw, h.zero hι L ht n hw]
lemma Tow.br (h2 : 2 ≤ q) (h : Tow (ι π) q t) (ht : ∀ n, ‖t n‖ < 1) (hc : Br π q a c) (ha : IsUnit a) :
    Tow (ι π) q fun n => E hι (ht n) c :=
  ⟨(E_congr hι h.1 _ (by simp) _).trans (E_zero hι hc.dvd _),
    fun e => h.2.1 (by rw [← norm_eq_zero, ← hc.ev_unit hι ha (ht _), norm_eq_zero]; exact e),
    fun n => (hc.ev_f hι h2 _ _ (h.2.2 n)).symm⟩
end ClassFieldsTheory.LT
end
end
section
open Filter Topology
noncomputable section
namespace ClassFieldsTheory.LocalFieldAnalysis
open LT
variable {F : Type} [NormedField F] [IsUltrametricDist F] {a b : F}
lemma U (c : ‖a‖ < 1) (d : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt c d)
lemma V {r : ℝ} (c : ‖a‖ ≤ r) (d : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le c d)
lemma tri (c : F) (h : ‖a - c‖ < 1) (h' : ‖c - b‖ < 1) : ‖a - b‖ < 1 := by simpa using U h h'
lemma le_of (h : ‖a - b‖ < 1) (hb : ‖b‖ ≤ 1) : ‖a‖ ≤ 1 := by simpa using V h.le hb
omit [IsUltrametricDist F] in
lemma ml {r : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ r) : ‖a * b‖ ≤ r := by
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb
omit [IsUltrametricDist F] in
lemma pl (ha : ‖a‖ ≤ 1) (n : ℕ) : ‖a ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha
lemma np (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + b ^ n * (a - b) by ring]
    exact V (ml ha ih) (ml (pl hb n) le_rfl)
omit [IsUltrametricDist F] in
lemma le1 {Q : ℕ} (h2 : 2 ≤ Q) (h : ‖a ^ Q‖ ≤ max ‖a‖ 1) : ‖a‖ ≤ 1 := by
  by_contra! hn
  rw [max_eq_left hn.le, norm_pow] at h
  have := pow_lt_pow_right₀ hn (show 1 < Q by omega)
  rw [pow_one] at this; linarith
lemma sep {Q : ℕ} (h2 : 2 ≤ Q) (hQ : ‖(Q : F)‖ < 1) (ha : a ^ Q = a) (hb : b ^ Q = b) (h : ‖a - b‖ < 1) :
    a = b := by
  have a1 : ‖a‖ ≤ 1 := le1 h2 (by simp [ha])
  have b1 : ‖b‖ ≤ 1 := le1 h2 (by simp [hb])
  have e := Commute.mul_geom_sum₂ (Commute.all a b) Q
  rw [ha, hb] at e
  have e2 : ∑ i ∈ Finset.range Q, a ^ i * b ^ (Q - 1 - i) =
      ∑ i ∈ Finset.range Q, b ^ (Q - 1 - i) * (a ^ i - b ^ i) + b ^ (Q - 1) * Q := by
    rw [mul_comm, ← geom_sum₂_self, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ‖∑ i ∈ Finset.range Q, a ^ i * b ^ (Q - 1 - i)‖ < 1 := by
    rw [e2]
    refine U (lt_of_le_of_lt ?_ h) ((ml (pl b1 _) le_rfl).trans_lt hQ)
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun i _ => ml (pl b1 _) (np a1 b1 i)
  by_contra hn
  rw [mul_right_eq_self₀.1 e |>.resolve_right (sub_ne_zero.2 hn)] at e3
  simp at e3
open Polynomial in
omit [IsUltrametricDist F] in
lemma near [IsAlgClosed F] {P : F[X]} (hP : P.Monic) {z : F} (h : ‖P.eval z‖ < 1) :
    ∃ a, P.eval a = 0 ∧ ‖z - a‖ < 1 := by
  by_contra! hn
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hP] at h
  have : ∀ s : Multiset F, (∀ a ∈ s, 1 ≤ ‖z - a‖) → 1 ≤ ‖(s.map (z - ·)).prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro H
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact one_le_mul_of_one_le_of_one_le (H a (by simp)) (ih fun b hb => H b (by simp [hb]))
  exact (this _ fun a ha => hn a (isRoot_of_mem_roots ha)).not_gt h
variable [CompleteSpace F]
omit [IsUltrametricDist F] in
lemma lin (B : Subring F) (hB : IsClosed (B : Set F)) (h1 : ∀ b ∈ B, ‖b‖ ≤ 1) {p : F} (hp : p ∈ B)
    (hl : ‖p‖ < 1) (L : F →+ F) (hc : Continuous L) (hL : ∀ x, L (p * x) = p * L x)
    (h : ∀ a ∈ B, ∃ x ∈ B, ∃ a' ∈ B, a = L x + p * a') : ∀ a ∈ B, ∃ x ∈ B, L x = a := by
  choose! g hg k hk e using h
  intro a ha
  have m : ∀ n, k^[n] a ∈ B := fun n => by
    induction n with
    | zero => exact ha
    | succ n ih => rw [Function.iterate_succ_apply']; exact hk _ ih
  have hL' : ∀ n x, L (p ^ n * x) = p ^ n * L x := fun n x => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, hL, ih, mul_assoc]
  have bd : ∀ (n : ℕ) {y}, y ∈ B → ‖p ^ n * y‖ ≤ ‖p‖ ^ n := fun n y hy => by
    rw [mul_comm, ← norm_pow]; exact ml' (h1 y hy)
  have s : Summable fun n => p ^ n * g (k^[n] a) := .of_norm_bounded
    (summable_geometric_of_lt_one (norm_nonneg p) hl) fun n => bd n (hg _ (m n))
  have t := s.hasSum.tendsto_sum_nat
  refine ⟨_, hB.mem_of_tendsto t (.of_forall fun n => sum_mem fun i _ => mul_mem (pow_mem hp i) (hg _ (m i))), ?_⟩
  refine tendsto_nhds_unique ((hc.tendsto _).comp t) ?_
  have : ∀ n, L (∑ i ∈ Finset.range n, p ^ i * g (k^[i] a)) = a - p ^ n * k^[n] a := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih, hL', Function.iterate_succ_apply']
      linear_combination (-p ^ n) * e _ (m n)
  simp only [Function.comp_def, this]
  have z := squeeze_zero_norm (fun n => bd n (m n)) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg p) hl)
  simpa using z.const_sub a
where ml' {a b : F} (ha : ‖a‖ ≤ 1) : ‖a * b‖ ≤ ‖b‖ := ml ha le_rfl

open PowerSeries
variable {R : Type} [CommRing R] {ι : R →+* F} (hι : ∀ r, ‖ι r‖ ≤ 1) {z z' : F}
lemma E_comp {S : Type} [CommRing S] (g : S →+* R) {ι' : S →+* F} (h' : ∀ r, ‖ι' r‖ ≤ 1)
    (e : ∀ r, ι (g r) = ι' r) (hz : ‖z‖ < 1) (c : S⟦X⟧) : E hι hz (c.map g) = E h' hz c :=
  tsum_congr fun n => by rw [coeff_map, e]
lemma E_lip (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1) (c : R⟦X⟧) : ‖E hι hz c - E hι hz' c‖ ≤ ‖z - z'‖ := by
  rw [E_def, E_def, ← (summable_norm_coeff_mul_pow₄ hι hz c).of_norm.tsum_sub (summable_norm_coeff_mul_pow₄ hι hz' c).of_norm]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n => ?_
  rw [← mul_sub]; exact ml (hι _) (np hz.le hz'.le n)
lemma E_inj (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1) {c : R⟦X⟧} {e : R} (he : ‖ι e‖ = 1) (h : X ^ 2 ∣ c - C e * X)
    (H : E hι hz c = E hι hz' c) : z = z' := by
  obtain ⟨d, hd⟩ := h
  rw [sub_eq_iff_eq_add.1 hd] at H
  simp only [map_add, map_mul, map_pow, E_X, E_C] at H
  have : ι e * (z' - z) = z ^ 2 * (E hι hz d - E hι hz' d) + (z + z') * (E hι hz' d * (z - z')) := by
    linear_combination -H
  have k := congrArg norm this
  rw [norm_mul, he, one_mul, norm_sub_rev] at k
  by_contra hn
  have p := norm_pos_iff.2 (sub_ne_zero.2 hn)
  refine ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)).ne' k <;> rw [norm_mul]
  · exact (mul_le_mul_of_nonneg_left (E_lip hι hz hz' d) (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left p
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero))
  · exact (mul_le_mul_of_nonneg_left (ml (E_le hι hz' d) le_rfl) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left p (U hz hz'))
lemma E_tw (g : F →+* F) (hg : ∀ x, ‖g x‖ = ‖x‖) (σ : R →+* R) (h : ∀ r, g (ι r) = ι (σ r)) (hz : ‖z‖ < 1)
    (c : R⟦X⟧) : g (E hι hz c) = E hι ((hg z).trans_lt hz) (c.map σ) := by
  rw [E_comp hι σ (ι' := ι.comp σ) (fun r => hι _) (fun _ => rfl)]
  exact E_uniq _ _ (g.comp (E hι hz)) (fun c => (hg _).trans_le (E_le hι hz c)) (fun r => by simp [E_C, h])
    (by simp [E_X]) c
end ClassFieldsTheory.LocalFieldAnalysis
end
end
section
open Filter Topology
noncomputable section
namespace ClassFieldsTheory.LocalFieldAnalysis
open _root_.ClassFieldsTheory.LT
variable {R : Type} [CommRing R] {F : Type} [NormedField F]
structure IsLubinTateFrobenius (ι : R →+* F) (π : R) (q : ℕ) (σ : F →+* F) : Prop where
  lr : LR π q
  le : ∀ r, ‖ι r‖ ≤ 1
  ne : ι π ≠ 0
  lt : ‖ι π‖ < 1
  iso : ∀ z, ‖σ z‖ = ‖z‖
  fix : ∀ r, σ (ι r) = ι r
  fr : ∀ z, ‖z‖ ≤ 1 → ‖σ z - z ^ q‖ < 1
  per : ∀ z : F, ‖z‖ ≤ 1 → ∃ a f, 0 < f ∧ ‖z - a‖ < 1 ∧ σ^[f] a = a
def TT (F : Type) [Field F] (q : ℕ) : Set F := {z | ∃ f, 0 < f ∧ z ^ q ^ f = z}
def B0 (ι : R →+* F) (q : ℕ) : Subring F := Subring.closure (Set.range ι ∪ TT F q)
def BB (ι : R →+* F) (q : ℕ) : Subring F := (B0 ι q).topologicalClosure
variable {ι : R →+* F} {π : R} {q : ℕ} {σ : F →+* F}
lemma le_B {x : F} (h : x ∈ B0 ι q) : x ∈ BB ι q := Subring.le_topologicalClosure _ h
lemma T_B0 {x : F} (h : x ∈ TT F q) : x ∈ B0 ι q := Subring.subset_closure (.inr h)
lemma i_B0 (r : R) : ι r ∈ B0 ι q := Subring.subset_closure (.inl ⟨r, rfl⟩)
lemma clB : IsClosed (BB ι q : Set F) := Subring.isClosed_topologicalClosure _
def iB (ι : R →+* F) (q : ℕ) : R →+* BB ι q := ι.codRestrict _ fun r => le_B (i_B0 r)
lemma ind0 {P : F → Prop} (h1 : ∀ r, P (ι r)) (h2 : ∀ z ∈ TT F q, P z)
    (h3 : ∀ a ∈ BB ι q, ∀ b ∈ BB ι q, P a → P b → P (a + b))
    (h4 : ∀ a ∈ BB ι q, ∀ b ∈ BB ι q, P a → P b → P (a * b)) {x : F} (h : x ∈ B0 ι q) : P x := by
  induction h using Subring.closure_induction with
  | mem x h => exact h.elim (fun ⟨r, e⟩ => e ▸ h1 r) (h2 x)
  | zero => simpa using h1 0
  | one => simpa using h1 1
  | add a b ha hb => exact h3 _ (le_B ha) _ (le_B hb) ‹_› ‹_›
  | neg a ha => simpa using h4 _ (le_B (i_B0 (-1))) _ (le_B ha) (h1 _) ‹_›
  | mul a b ha hb => exact h4 _ (le_B ha) _ (le_B hb) ‹_› ‹_›
lemma ind {P : F → Prop} (hc : IsClosed {x | P x}) (h : ∀ x ∈ B0 ι q, P x) {x : F} (hx : x ∈ BB ι q) : P x :=
  closure_minimal (t := {x | P x}) h hc hx
namespace IsLubinTateFrobenius
variable (S : IsLubinTateFrobenius ι π q σ)
include S
lemma cont : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ S.iso).continuous
lemma dvd_iff {c : BB ι q} : iB ι q π ∣ c ↔ (ι π)⁻¹ * c ∈ BB ι q :=
  ⟨fun ⟨d, e⟩ => by rw [e]; simp [iB, S.ne], fun h => ⟨⟨_, h⟩, Subtype.ext (by simp [iB, S.ne])⟩⟩
lemma norm_natCast_pow_residueCard_lt_one {f : ℕ} (hf : 0 < f) : ‖((q ^ f : ℕ) : F)‖ < 1 := by
  obtain ⟨c, e⟩ := S.lr.bin 1 one_pos S.lr.two
  have : ‖(q : F)‖ < 1 := by
    rw [← map_natCast ι, ← Nat.choose_one_right q, e, map_mul, mul_comm]
    exact (ml (S.le _) le_rfl).trans_lt S.lt
  rw [Nat.cast_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) this hf.ne'
lemma two {f : ℕ} (hf : 0 < f) : 2 ≤ q ^ f := S.lr.two.trans (Nat.le_self_pow hf.ne' q)
lemma T_le {z : F} (h : z ∈ TT F q) : ‖z‖ ≤ 1 := by
  obtain ⟨f, hf, e⟩ := h; exact le1 (S.two hf) (by simp [e])
variable [IsUltrametricDist F]
lemma B_le {z : F} (h : z ∈ BB ι q) : ‖z‖ ≤ 1 :=
  ind (P := fun z => ‖z‖ ≤ 1) (isClosed_le continuous_norm continuous_const)
    (fun _ => ind0 S.le (fun _ => S.T_le) (fun _ _ _ _ => V) fun _ _ _ _ => ml) h
lemma sT {z : F} (h : z ∈ TT F q) : σ z = z ^ q := by
  have := S.fr z (S.T_le h)
  obtain ⟨f, hf, e⟩ := h
  exact sep (S.two hf) (S.norm_natCast_pow_residueCard_lt_one hf) (by rw [← map_pow, e]) (by rw [← pow_mul, mul_comm, pow_mul, e]) this
lemma sB {z : F} (h : z ∈ BB ι q) : σ z ∈ BB ι q :=
  ind (P := fun z => σ z ∈ BB ι q) (clB.preimage S.cont)
    (fun _ => ind0 (P := fun z => σ z ∈ BB ι q) (fun r => by rw [S.fix]; exact le_B (i_B0 r))
      (fun _ h => by rw [S.sT h]; exact pow_mem (le_B (T_B0 h)) _)
      (fun _ _ _ _ a b => by rw [map_add]; exact add_mem a b) fun _ _ _ _ a b => by
        rw [map_mul]; exact mul_mem a b) h
def s : BB ι q →+* BB ι q := σ.restrict _ _ fun _ => S.sB
lemma s_coe (b : BB ι q) : (S.s b : F) = σ b := rfl
lemma s_fix (r : R) : S.s (iB ι q r) = iB ι q r := Subtype.ext (S.fix r)
omit [IsUltrametricDist F] in
lemma bin (i) (a : 0 < i) (b : i < q) : iB ι q π ∣ q.choose i := by
  simpa using map_dvd (iB ι q) (S.lr.bin i a b)
lemma frob (b : BB ι q) : iB ι q π ∣ S.s b - b ^ q := by
  have e : ∀ b : BB ι q, iB ι q π ∣ S.s b - b ^ q ↔ (ι π)⁻¹ * (σ b - b ^ q) ∈ BB ι q := fun b => S.dvd_iff
  obtain ⟨W, hW, -⟩ := binom S.lr.two S.bin
  refine (e b).2 (ind (P := fun z => (ι π)⁻¹ * (σ z - z ^ q) ∈ BB ι q) (clB.preimage ?_)
    (fun _ => ind0 (P := fun z => (ι π)⁻¹ * (σ z - z ^ q) ∈ BB ι q) (fun r => (e (iB ι q r)).1 ?_) (fun z h => by simp [S.sT h])
      (fun a ha b hb h h' => (e (⟨a, ha⟩ + ⟨b, hb⟩)).1 ?_) fun a ha b hb h h' => (e (⟨a, ha⟩ * ⟨b, hb⟩)).1 ?_) b.2)
  · have := S.cont; fun_prop
  · rw [S.s_fix, ← map_pow, ← map_sub]; exact map_dvd _ (S.lr.frob r)
  · rw [hW, map_add]
    convert (((e ⟨a, ha⟩).2 h).add ((e ⟨b, hb⟩).2 h')).sub
      (dvd_mul_right _ (⟨a, ha⟩ * ⟨b, hb⟩ * W ⟨a, ha⟩ ⟨b, hb⟩)) using 1; ring
  · rw [mul_pow, map_mul]
    convert (((e ⟨a, ha⟩).2 h).mul_right (S.s ⟨b, hb⟩)).add (((e ⟨b, hb⟩).2 h').mul_left (⟨a, ha⟩ ^ q)) using 1
    ring
lemma uniformizer_dvd_frobenius_iterate_sub_pow (f : ℕ) (b : BB ι q) : iB ι q π ∣ S.s^[f] b - b ^ q ^ f := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    simpa using (S.frob (S.s^[f] b)).add (ih.trans (sub_dvd_pow_sub_pow _ _ q))
lemma exists_iterate_frobenius_eq_self {z : F} (h : z ∈ B0 ι q) : ∃ f, 0 < f ∧ σ^[f] z = z := by
  have k : ∀ {f z} (g), σ^[f] z = z → (σ ^ (f * g)) z = z := fun g h => by
    rw [RingHom.coe_pow]; exact (Function.IsPeriodicPt.mul_const h g :)
  refine ind0 (P := fun z => ∃ f, 0 < f ∧ σ^[f] z = z) (fun r => ⟨1, one_pos, S.fix r⟩) (fun z h => ?_)
    (fun a _ b _ ⟨f, hf, e⟩ ⟨g, hg, e'⟩ => ⟨f * g, by positivity, ?_⟩)
    (fun a _ b _ ⟨f, hf, e⟩ ⟨g, hg, e'⟩ => ⟨f * g, by positivity, ?_⟩) h
  · have : ∀ n, σ^[n] z = z ^ q ^ n := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', ih, map_pow, S.sT h, ← pow_mul, pow_succ']
    exact h.imp fun f h => ⟨h.1, (this f).trans h.2⟩
  · rw [← RingHom.coe_pow, map_add, k g e, mul_comm, k f e']
  · rw [← RingHom.coe_pow, map_mul, k g e, mul_comm f, k f e']
lemma disc {c : BB ι q} (h : ‖(c : F)‖ < 1) : iB ι q π ∣ c := by
  have cl : IsClosed {x : F | (ι π)⁻¹ * x ∈ BB ι q} := clB.preimage (by fun_prop)
  have o : IsOpen {x : F | ‖x‖ < 1} := isOpen_lt continuous_norm continuous_const
  refine S.dvd_iff.2 (closure_minimal ?_ cl (o.inter_closure ⟨h, c.2⟩))
  rintro z ⟨h, hz⟩
  obtain ⟨f, hf, e⟩ := S.exists_iterate_frobenius_eq_self hz
  let b : BB ι q := ⟨z, le_B hz⟩
  have e1 : S.s^[f] b = b := Subtype.ext
    ((Function.Semiconj.iterate_right (f := Subtype.val) (fun b => S.s_coe b) f b).trans e)
  have e2 := S.uniformizer_dvd_frobenius_iterate_sub_pow f b
  rw [e1] at e2
  have e3 : ∀ n, iB ι q π ∣ b - b ^ (q ^ f) ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_mul]
      simpa using e2.add (ih.trans (sub_dvd_pow_sub_pow _ _ (q ^ f)))
  have t := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).comp
    (tendsto_pow_atTop_atTop_of_one_lt (S.two hf))).const_sub z
  rw [sub_zero] at t
  exact cl.mem_of_tendsto t (.of_forall fun n => S.dvd_iff.1 (e3 n))
variable [IsAlgClosed F]
open Polynomial in
lemma teich {z : F} (h : ‖z‖ ≤ 1) : ∃ w ∈ TT F q, ‖z - w‖ < 1 := by
  obtain ⟨a, f, hf, h1, e⟩ := S.per z h
  have ha := le_of (norm_sub_rev z a ▸ h1) h
  have : ∀ n, ‖σ^[n] a‖ ≤ 1 ∧ ‖σ^[n] a - a ^ q ^ n‖ < 1 := fun n => by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Function.iterate_succ_apply', S.iso, pow_succ, pow_mul]
      exact ⟨ih.1, tri _ (S.fr _ ih.1) ((np ih.1 (pl ha _) q).trans_lt ih.2)⟩
  have k := (this f).2
  rw [e, norm_sub_rev] at k
  obtain ⟨w, h2, h3⟩ := near (P := X ^ q ^ f - X) (z := a) (monic_X_pow_sub (by
    rw [degree_X]; exact_mod_cast S.two hf)) (by simpa)
  exact ⟨w, ⟨f, hf, by simpa [sub_eq_zero] using h2⟩, tri _ h1 h3⟩
lemma appr (u : R) {z a : F} (h : ‖z‖ ≤ 1) (ha : a ∈ BB ι q) (e : z ^ q = ι u * z + a) :
    ∃ w ∈ BB ι q, ‖z - w‖ < 1 ∧ ∃ a' ∈ BB ι q, a = σ w - ι u * w + ι π * a' := by
  obtain ⟨w, hw, h1⟩ := S.teich h
  have m := le_B (ι := ι) (T_B0 hw)
  obtain ⟨d, hd⟩ := S.disc (c := ⟨a, ha⟩ - (S.s ⟨w, m⟩ - iB ι q u * ⟨w, m⟩)) (by
    change ‖a - (σ w - ι u * w)‖ < 1
    rw [S.sT hw, show a - (w ^ q - ι u * w) = (z ^ q - w ^ q) + ι u * (w - z) by rw [e]; ring]
    exact U ((np h (S.T_le hw) q).trans_lt h1) ((ml (S.le u) (norm_sub_rev _ _).le).trans_lt h1))
  exact ⟨w, m, h1, d, d.2, sub_eq_iff_eq_add'.1 (congrArg Subtype.val hd)⟩
variable [CompleteSpace F]
open Polynomial in
theorem eps {u : R} (hu : ‖ι u‖ = 1) : ∃ e : BB ι q, ‖(e : F)‖ = 1 ∧ S.s e = iB ι q u * e := by
  have h2 := S.lr.two
  have H := lin (BB ι q) clB (fun _ => S.B_le) (le_B (i_B0 π)) S.lt
    (σ.toAddMonoidHom - AddMonoidHom.mulLeft (ι u))
    (by have := S.cont; change Continuous fun x => σ x - ι u * x; fun_prop)
    (fun x => by simp [S.fix]; ring) (fun a ha => by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ q - (C (ι u) * X + C a) : F[X]) (by
        rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
        · exact_mod_cast (by omega)
        · exact degree_linear_le.trans_lt (by exact_mod_cast h2))
      have e : z ^ q = ι u * z + a := by simpa [sub_eq_zero] using hz
      obtain ⟨w, m, -, h⟩ := S.appr u (le1 h2 (e ▸ V ((ml hu.le le_rfl).trans (le_max_left _ _))
        ((S.B_le ha).trans (le_max_right _ _)))) ha e
      exact ⟨w, m, h⟩)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (ι u) (show 0 < q - 1 by omega)
  have n : ‖z‖ = 1 := by
    have := congrArg norm hz
    rwa [norm_pow, hu, pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)] at this
  obtain ⟨w, m, h1, a, ha, e⟩ := S.appr u n.le (zero_mem _) (by
    rw [← hz, ← pow_succ, add_zero]; congr 1; omega)
  obtain ⟨x, hx, e'⟩ := H a ha
  replace e' : σ x - ι u * x = a := e'
  refine ⟨⟨w, m⟩ + iB ι q π * ⟨x, hx⟩, ?_, Subtype.ext ?_⟩
  · change ‖w + ι π * x‖ = 1
    have : ‖-(z - w) + x * ι π‖ < 1 := U (by rwa [norm_neg]) ((ml (S.B_le hx) le_rfl).trans_lt S.lt)
    rw [show w + ι π * x = z + (-(z - w) + x * ι π) by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [n]; exact this.ne'), n, max_eq_left this.le]
  · change σ (w + ι π * x) = ι u * (w + ι π * x)
    rw [map_add, map_mul, S.fix]; linear_combination ι π * e' - e
omit [IsAlgClosed F] in
lemma hs {u : R} (hu : IsUnit u) (n : ℕ) (a : BB ι q) :
    ∃ r, iB ι q u * r - iB ι q π ^ (n + 1) * S.s r = a := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨x, hx, e⟩ := lin (BB ι q) clB (fun _ => S.B_le) (le_B (i_B0 π)) S.lt
    (AddMonoidHom.mulLeft (ι u) - (AddMonoidHom.mulLeft (ι π ^ (n + 1))).comp σ.toAddMonoidHom)
    (by have := S.cont; change Continuous fun x => ι u * x - ι π ^ (n + 1) * σ x; fun_prop)
    (fun x => by simp [S.fix]; ring) (fun a ha => ⟨ι v * a, mul_mem (le_B (i_B0 v)) ha, ι π ^ n * σ (ι v * a),
      mul_mem (pow_mem (le_B (i_B0 π)) n) (S.sB (mul_mem (le_B (i_B0 v)) ha)), by
        change a = ι u * (ι v * a) - ι π ^ (n + 1) * σ (ι v * a) + _
        rw [← mul_assoc, ← map_mul ι, hv, map_one]; ring⟩) a a.2
  exact ⟨⟨x, hx⟩, Subtype.ext e⟩
end IsLubinTateFrobenius
end ClassFieldsTheory.LocalFieldAnalysis
end
end
section
open PowerSeries
noncomputable section
namespace ClassFieldsTheory.LocalFieldAnalysis
open _root_.ClassFieldsTheory.LT
section
variable {A : Type} [CommRing A] {p v : A} {q : ℕ} {s : A →+* A}
lemma map_substHom {d : A⟦X⟧} (h : X ∣ d) (e : d.map s = d) (c : A⟦X⟧) : (sb h c).map s = sb h (c.map s) := by
  have := map_subst (hs h) (h := s) c
  rw [sb_eq_subst, sb_eq_subst]
  refine this.trans ?_
  change subst (d.map s) _ = _
  rw [e]
lemma substHom_substHom {d d' : A⟦X⟧} (h : X ∣ d) (h' : X ∣ d') (c : A⟦X⟧) : sb h' (sb h c) = c.subst (sb h' d) := by
  rw [sb_eq_subst, sb_eq_subst, sb_eq_subst, subst_comp_subst_apply (hs h) (hs h')]
theorem theta (h2 : 2 ≤ q) (reg : ∀ r, p * r = 0 → r = 0) (bin : ∀ i, 0 < i → i < q → p ∣ (q.choose i : A))
    (frob : ∀ r, p ∣ s r - r ^ q) (hp : s p = p) (hv : s v = v)
    (hs' : ∀ n a, ∃ r, v * r - p ^ (n + 1) * s r = a) (hi : ∀ n r, v * p * r = p ^ (n + 2) * s r → r = 0)
    {e : A} (he : s e = v * e) {c : A⟦X⟧} (hc : Br p q v c) (hc' : c.map s = c) :
    ∃ θ : A⟦X⟧, X ^ 2 ∣ θ - C e * X ∧ sb (X_dvd_lubinTateSeries p h2) (θ.map s) = C (v * p) * θ + θ ^ q ∧
      θ.map s = sb hc.dvd θ := by
  let φ := (sb (X_dvd_lubinTateSeries p h2)).comp (map s)
  have F : Fr p q s φ := ⟨h2, reg, bin, frob, fun r => by simp [φ, substHom_C₂], by simp [φ, substHom_X₂]⟩
  obtain ⟨G, h0, hG⟩ := F.ex hs' (y := 0) (w := X) (by simp [show q ≠ 0 by omega]) F.x (dvd_zero _) dvd_rfl he
  rw [zero_add] at hG
  obtain ⟨H, hH⟩ := split G
  have d : X ^ 2 ∣ X * G - C e * X := ⟨H, by rw [hH, h0]; ring⟩
  have d1 : X ∣ X * G := dvd_mul_right _ _
  generalize X * G = θ at hG d d1
  have ef : (ff p q).map s = ff p q := by simp [hp]
  refine ⟨θ, d, hG, uniq h2 F.x F.c hi ?_ ?_ (by simpa using map_dvd (map s) d1)
    (hc.dvd.trans (by simpa [substHom_X₂] using map_dvd (sb hc.dvd) d1)) ?_⟩
  · have := congrArg (map s) hG
    simp only [φ, RingHom.comp_apply] at this ⊢
    rw [map_substHom _ ef] at this
    simpa [hp, hv] using this
  · have := congrArg (sb hc.dvd) hG
    simp only [φ, RingHom.comp_apply] at this ⊢
    rw [map_substHom _ hc', substHom_substHom, sb_eq_subst _ c, hc.2.2]
    rw [substHom_substHom, sb_eq_subst _ (ff p q), ff_subst_eq_C_mul_add_pow hc.dvd] at this
    rw [this, map_add, RingHom.map_mul, substHom_C₂, RingHom.map_pow]
  · have a := map_dvd (map s) d
    have b := map_dvd (sb hc.dvd) d
    simp only [RingHom.map_pow, map_sub, RingHom.map_mul, map_X, map_C, substHom_X₂, substHom_C₂, he] at a b
    convert (a.sub ((pow_dvd_pow_of_dvd hc.dvd 2).trans b)).sub (hc.dvd2.mul_left (C e)) using 1
    ring
end
variable {R : Type} [CommRing R] {F : Type} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F] [CompleteSpace F]
  {ι : R →+* F} {π : R} {q : ℕ} {σ : F →+* F}
theorem IsLubinTateFrobenius.main (S : IsLubinTateFrobenius ι π q σ) {u : R} (hu : IsUnit u) {c} (hc : Br π q u c) {t : ℕ → F} (ht : Tow (ι π) q t) :
    ∃ s, Tow (ι (u * π)) q s ∧ ∀ n, σ (s n) = s n → ∀ h : ‖σ (t n)‖ < 1, E S.le h c = t n := by
  have h2 := S.lr.two
  have nu : ‖ι u‖ = 1 := by
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    refine (S.le u).antisymm ?_
    rw [← norm_one (α := F), ← map_one ι, ← hv, map_mul, mul_comm]; exact ml (S.le v) le_rfl
  obtain ⟨e, n1, he⟩ := S.eps nu
  obtain ⟨θ, d, h1, h3⟩ := theta (p := iB ι q π) (v := iB ι q u) h2
    (fun r h => Subtype.ext ((mul_eq_zero.1 (congrArg Subtype.val h)).resolve_left S.ne)) S.bin S.frob
    (S.s_fix _) (S.s_fix _) (S.hs hu) (fun n r h => by
      have k : ι u * ι π * r = ι π ^ (n + 2) * σ r := congrArg Subtype.val h
      have k := congrArg norm k
      rw [norm_mul, norm_mul, norm_mul, nu, one_mul, norm_pow, S.iso, pow_succ', mul_assoc,
        mul_right_inj' (norm_ne_zero_iff.2 S.ne), eq_comm, mul_left_eq_self₀] at k
      exact Subtype.ext (norm_eq_zero.1 (k.resolve_left (pow_lt_one₀ (norm_nonneg _) S.lt (by omega)).ne)))
    he (hc.map (iB ι q) h2) (by ext n; simp [S.s_fix])
  have hB : ∀ r, ‖(BB ι q).subtype r‖ ≤ 1 := fun r => S.B_le r.2
  have dθ : X ∣ θ := by simpa using ((dvd_pow_self X two_ne_zero).trans d).add (dvd_mul_left X (C e))
  have k1 : ∀ {z} (hz : ‖z‖ < 1), E hB hz (θ.map S.s) = E hB (E_lt S.le hz hc.dvd) θ := fun hz => by
    rw [h3, sb_eq_subst, E_subst hB hz θ (hc.map (iB ι q) h2).dvd]
    exact E_congr hB (E_comp hB _ S.le (fun _ => rfl) hz c) _ _ _
  have k2 : ∀ {z w} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1), ι π * z + z ^ q = w →
      E hB hw (θ.map S.s) = ι (u * π) * E hB hz θ + E hB hz θ ^ q := fun hz hw e => by
    have := congrArg (E hB hz) h1
    rw [map_add, map_mul, map_pow, E_C, ← map_mul, sb_eq_subst, E_subst hB hz _ (X_dvd_lubinTateSeries _ h2)] at this
    exact (E_congr hB (e.symm.trans (eval_lubinTateSeries (π := iB ι q π) (q := q) hB hz).symm) _ _ _).trans this
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have uv : ∀ n, IsUnit (v ^ n) := fun n => (IsUnit.of_mul_eq_one_right _ hv).pow n
  choose b hb using fun n => S.lr.ex (v ^ n)
  have tl := ht.lt S.lt h2
  have T := fun n => ht.br S.le h2 tl (hb n) (uv n)
  have zl := fun n m => E_lt S.le (tl m) (hb n).dvd
  refine ⟨fun n => E hB (zl n n) θ, ⟨(E_congr hB (T 0).1 _ (by simp) _).trans (E_zero hB dθ _), fun h => (T 1).2.1 ?_,
    fun n => ?_⟩, fun n h hl => ?_⟩
  · exact E_inj hB _ (by simp) n1 d (h.trans (E_zero hB dθ _).symm)
  · rw [← k2 _ (zl (n + 1) n) ((T (n + 1)).2.2 n), k1]
    refine E_congr hB (hc.ev_mul S.le S.lr (hb (n + 1)) ?_ _).symm _ _ _
    rw [pow_succ', ← mul_assoc, hv, one_mul]; exact hb n
  · rw [E_tw hB σ S.iso S.s (fun _ => rfl), k1] at h
    have h := E_inj hB _ _ n1 d h
    rw [E_congr S.le (E_map S.le (tl n) σ S.iso S.fix _) _ (E_lt S.le hl (hb n).dvd)] at h
    obtain ⟨a, ha⟩ := S.lr.ex (u * v ^ n)
    rw [← hc.ev_mul S.le S.lr (hb n) ha, (hb n).ev_mul S.le S.lr hc (mul_comm u _ ▸ ha)] at h
    exact E_inj S.le _ _ (by simpa [E_C] using E_unit S.le (tl n) (c := C (v ^ n)) (by simpa using uv n))
      (hb n).dvd2 h
end ClassFieldsTheory.LocalFieldAnalysis
end
end
section
open Polynomial
noncomputable section
namespace ClassFieldsTheory.LT
variable {R : Type} [CommRing R] {π : R} {q : ℕ}
def it (π : R) (q : ℕ) : ℕ → R[X]
  | 0 => X
  | n + 1 => C π * it π q n + it π q n ^ q
def PP (π : R) (q n : ℕ) : R[X] := it π q n ^ (q - 1) + C π
lemma lubinTateIterate_isMonicOfDegree [Nontrivial R] (h : 2 ≤ q) (n : ℕ) : (it π q n).IsMonicOfDegree (q ^ n) := by
  induction n with
  | zero => simpa [it] using isMonicOfDegree_X R
  | succ n ih =>
    have := ih.pow q
    rw [← pow_succ] at this
    refine this.add_left ((natDegree_C_mul_le _ _).trans_lt ?_)
    rw [ih.1]; exact Nat.pow_lt_pow_right h n.lt_succ_self
lemma PP_isMonicOfDegree [Nontrivial R] (h : 2 ≤ q) (n : ℕ) : (PP π q n).IsMonicOfDegree (q ^ n * (q - 1)) :=
  ((lubinTateIterate_isMonicOfDegree (π := π) h n).pow (q - 1)).add_right (by
    rw [natDegree_C]; exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
lemma lubinTateIterate_eval_zero (h : 2 ≤ q) (n : ℕ) : (it π q n).eval 0 = 0 := by
  induction n with
  | zero => simp [it]
  | succ n ih => simp [it, ih, show q ≠ 0 by omega]
lemma lubinTateDivisionPoly_coeff_zero (h : 2 ≤ q) (n : ℕ) : (PP π q n).coeff 0 = π := by
  simp [coeff_zero_eq_eval_zero, PP, lubinTateIterate_eval_zero h, show q - 1 ≠ 0 by omega]
lemma lubinTateIterate_map_eq_X_pow {S : Type} [CommRing S] {g : R →+* S} (h : g π = 0) (n : ℕ) : (it π q n).map g = X ^ q ^ n := by
  induction n with
  | zero => simp [it]
  | succ n ih => simp [it, ih, h, ← pow_mul, pow_succ]
lemma LR.prime (L : LR π q) [Nontrivial R] : Prime π :=
  ⟨fun e => one_ne_zero (L.reg 1 (by simp [e])), L.nu, fun a _ h => (L.loc a).elim
    (fun u => .inr (u.dvd_mul_left.1 h)) .inl⟩
theorem LR.irr [IsDomain R] (L : LR π q) (n : ℕ) : Irreducible (PP π q n) := by
  have m := PP_isMonicOfDegree (π := π) L.two n
  have hP : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime L.prime.ne_zero).2 L.prime
  refine (m.2.isEisensteinAt_of_mem_of_notMem hP.ne_top (fun {i} hi => ?_) ?_).irreducible hP
    m.2.isPrimitive (by rw [m.1]; have := L.two; exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
  · have h0 : Ideal.Quotient.mk (Ideal.span {π}) π = 0 := by simp
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, PP, Polynomial.map_add, Polynomial.map_pow, lubinTateIterate_map_eq_X_pow h0,
      map_C, h0, ← pow_mul, coeff_add, coeff_X_pow, if_neg (by rw [m.1] at hi; omega)]
    simp
  · rw [lubinTateDivisionPoly_coeff_zero L.two, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    exact L.nu (.of_mul_eq_one c (sub_eq_zero.1 (L.reg _ (by linear_combination -hc))))

variable {F : Type} [NormedField F] {ι : R →+* F} {t s : ℕ → F}
lemma Tow.it (h : Tow (ι π) q t) (n m : ℕ) : (it π q n).eval₂ ι (t (m + n)) = t m := by
  induction n generalizing m with
  | zero => simp [LT.it]
  | succ n ih =>
    rw [LT.it, eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, show m + (n + 1) = m + 1 + n by omega, ih, h.2.2]
lemma Tow.root (h : Tow (ι π) q t) (h2 : 2 ≤ q) (n : ℕ) : (PP π q n).eval₂ ι (t (n + 1)) = 0 := by
  rw [PP, eval₂_add, eval₂_pow, add_comm n, h.it, eval₂_C]
  have := h.2.2 0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h2
  rw [h.1] at this
  exact mul_left_cancel₀ h.2.1 (by simp only [Nat.add_succ_sub_one]; linear_combination this)
variable [CompleteSpace F] [IsUltrametricDist F] (hι : ∀ r, ‖ι r‖ ≤ 1)
lemma Tow.surj (L : LR π q) (r : Fin q → R) (hr : ∀ i j, π ∣ r i - r j → i = j) (h : Tow (ι π) q t)
    (ht : ∀ n, ‖t n‖ < 1) (h' : Tow (ι π) q s) (n : ℕ) : ∃ a c, Br π q a c ∧ s n = E hι (ht n) c := by
  classical
  induction n with
  | zero => exact ⟨0, 0, isLubinTateEndomorphism_zero L.two, by simp [h'.1]⟩
  | succ n ih =>
    obtain ⟨a, c, hc, e⟩ := ih
    choose d hd using fun i => L.ex (a + π ^ n * r i)
    have m : (X ^ q + (C (ι π) * X - C (s n)) : F[X]).IsMonicOfDegree q :=
      (isMonicOfDegree_X_pow F q).add_right (lt_of_le_of_lt (by compute_degree) L.two)
    have inj : Function.Injective fun i => E hι (ht (n + 1)) (d i) := fun i j e => by
      obtain ⟨k, hk⟩ := (h.inj hι L ht _ (hd i) (hd j)).1 e
      have reg : ∀ n x, π ^ n * x = 0 → x = 0 := fun n => by
        induction n with
        | zero => simp
        | succ n ih => exact fun x e => ih x (L.reg _ (by linear_combination e))
      exact hr i j ⟨k, sub_eq_zero.1 (reg n _ (by linear_combination hk))⟩
    have := roots_eq_of_natDegree_le_card_of_ne_zero
      (S := Finset.univ.image fun i => E hι (ht (n + 1)) (d i)) (fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        have e1 := (hd i).ev_f hι L.two (ht (n + 1)) (ht n) (h.2.2 n)
        rw [(h.inj hι L ht n (hd i) hc).2 (by simp), ← e] at e1
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
        linear_combination -e1)
      (by rw [m.1, Finset.card_image_of_injective _ inj]; simp) m.2.ne_zero
    have hs : s (n + 1) ∈ (X ^ q + (C (ι π) * X - C (s n)) : F[X]).roots := (mem_roots m.2.ne_zero).2 (by
      simp only [IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
      linear_combination h'.2.2 n)
    rw [this] at hs
    obtain ⟨i, -, e⟩ := Finset.mem_image.1 (Finset.mem_def.2 hs)
    exact ⟨_, _, hd i, e.symm⟩
include hι in
lemma Tow.comm (L : LR π q) (r : Fin q → R) (hr : ∀ i j, π ∣ r i - r j → i = j) (h : Tow (ι π) q t)
    (ht : ∀ n, ‖t n‖ < 1) (g g' : F →+* F) (hg : ∀ x, ‖g x‖ = ‖x‖) (e : ∀ r, g (ι r) = ι r)
    (hg' : ∀ x, ‖g' x‖ = ‖x‖) (e' : ∀ r, g' (ι r) = ι r) (n : ℕ) : g (g' (t n)) = g' (g (t n)) := by
  have tw : ∀ g : F →+* F, (∀ r, g (ι r) = ι r) → Tow (ι π) q fun n => g (t n) := fun g e =>
    ⟨by simp [h.1], by simpa using h.2.1, fun n => by beta_reduce; rw [← h.2.2 n, map_add, map_mul, map_pow, e]⟩
  obtain ⟨a, c, hc, e1⟩ := h.surj hι L r hr ht (tw g e) n
  obtain ⟨b, d, hd, e2⟩ := h.surj hι L r hr ht (tw g' e') n
  obtain ⟨w, hw⟩ := L.ex (a * b)
  have a1 := hc.ev_mul hι L hd hw (ht n)
  have a2 := hd.ev_mul hι L hc (mul_comm a b ▸ hw) (ht n)
  have b1 := E_map hι (ht n) g hg e d
  have b2 := E_map hι (ht n) g' hg' e' c
  rw [E_congr hι e1 _ (E_lt hι (ht n) hc.dvd), ← a2, ← e2] at b1
  rw [E_congr hι e2 _ (E_lt hι (ht n) hd.dvd), ← a1, ← e1] at b2
  exact b1.trans b2.symm
end ClassFieldsTheory.LT
end
end
