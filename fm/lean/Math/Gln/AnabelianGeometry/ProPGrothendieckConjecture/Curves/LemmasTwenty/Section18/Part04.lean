import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part07
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.R
open ProPGrothendieck.CurveTowers.R
open AbsoluteGrothendieck.L0 (Qb)
section
open PowerSeries
theorem exists_coeff_series_ne_zero_and_pow_dvd {k : Type} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] {G : k⟦X⟧} (g : G ≠ 0) {o : k} (o0 : o ≠ 0) {M : ℕ} (m0 : M ≠ 0) : ∃ A₀, ∀ A ≠ A₀, ∃ m, ∀ i ≥ m, ∃ f ≤ m, ∃ κ, ¬ p ^ (f + 1) ∣ κ ∧
    ∀ H, H = G ^ A * (C o + X) ^ (A + 2 * M * (p ^ i - 1)) → coeff κ H ≠ 0 ∧ ∀ n, coeff n H ≠ 0 → p ^ f ∣ n := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, u = C o + X := ⟨_, rfl⟩
  have iu : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel u (by simpa [hu])
  have u0 := left_ne_zero_of_mul_eq_one iu
  have cu : ∀ n, coeff n (u ^ n) = 1 := fun n => by
    have : u ^ n = ((Polynomial.X + Polynomial.C o) ^ n : Polynomial k) := by simp [hu, add_comm]
    rw [this, Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow]; simp
  have uq : ∀ A B, A < B → (∃ c, (G * u) ^ A = C c * u ^ (2 * M)) → ¬ ∃ c, (G * u) ^ B = C c * u ^ (2 * M) := by
    rintro A B l ⟨c, a⟩ ⟨c', b⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt l
    have c0 : c ≠ 0 := by rintro rfl; exact pow_ne_zero A (mul_ne_zero g u0) (by simpa using a)
    have e := pow_right_comm (G * u) A (A + r + 1)
    rw [a, b] at e
    have := congrArg (coeff (2 * M * (r + 1))) (mul_right_cancel₀ (pow_ne_zero (2 * M * A) u0) (show C (c ^ (A + r + 1)) * u ^ (2 * M * (r + 1)) * _ = C (c' ^ A) * _ by
      rw [map_pow, map_pow]; linear_combination e))
    rw [coeff_C_mul, cu, coeff_C, if_neg (by positivity), mul_one] at this
    exact pow_ne_zero _ c0 this
  obtain ⟨A₀, h⟩ : ∃ A₀, ∀ A ≠ A₀, ¬ ∃ c, (G * u) ^ A = C c * u ^ (2 * M) := by
    by_cases e : ∃ A c, (G * u) ^ A = C c * u ^ (2 * M)
    · exact e.imp fun B b A n a => (lt_or_gt_of_ne n).elim (fun l => uq _ _ l a b) fun l => uq _ _ l b a
    · exact ⟨0, fun A _ a => e ⟨A, a⟩⟩
  refine ⟨A₀, fun A n => ?_⟩
  have iv : u⁻¹ ^ (2 * M) * u ^ (2 * M) = 1 := by rw [← mul_pow, mul_comm, iu, one_pow]
  obtain ⟨m, n0, hm⟩ : ∃ m ≠ 0, coeff m ((G * u) ^ A * u⁻¹ ^ (2 * M)) ≠ 0 := by
    by_contra! e
    refine h A n ⟨coeff 0 ((G * u) ^ A * u⁻¹ ^ (2 * M)), ?_⟩
    rw [show C _ = (G * u) ^ A * u⁻¹ ^ (2 * M) from PowerSeries.ext fun j => by rw [coeff_C]; split_ifs with z; exacts [z ▸ rfl, (e j z).symm], mul_assoc, iv, mul_one]
  refine ⟨m, fun i l => ?_⟩
  rw [← hu]
  have lt : ∀ i ≥ m, m < p ^ i := fun i l => l.trans_lt (Nat.lt_pow_self hp.out.one_lt)
  have : CharP k⟦X⟧ p := charP_of_injective_ringHom (f := C) C_injective p
  have e : G ^ A * u ^ (A + 2 * M * (p ^ i - 1)) = (G * u) ^ A * u⁻¹ ^ (2 * M) * (C (o ^ p ^ i) + X ^ p ^ i) ^ (2 * M) := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero i hp.out.ne_zero)
    rw [map_pow, ← add_pow_char_pow, ← hu, hr, Nat.succ_sub_one, Nat.succ_eq_add_one]
    linear_combination -(G ^ A * u ^ (A + 2 * M * r)) * iv
  have z : coeff m (G ^ A * u ^ (A + 2 * M * (p ^ i - 1))) ≠ 0 := by
    have := X_pow_dvd_iff.1 (((show X ^ p ^ i = C (o ^ p ^ i) + X ^ p ^ i - C (o ^ p ^ i) by ring).dvd.trans (sub_dvd_pow_sub_pow _ _ (2 * M))).mul_left ((G * u) ^ A * u⁻¹ ^ (2 * M))) m (lt i l)
    rw [mul_sub, ← e, map_sub, sub_eq_zero, ← map_pow, coeff_mul_C] at this
    exact this ▸ mul_ne_zero hm (pow_ne_zero _ (pow_ne_zero _ o0))
  generalize G ^ A * u ^ (A + 2 * M * (p ^ i - 1)) = H at z
  have s : ∃ κ, ¬ p ^ (m + 1) ∣ κ ∧ coeff κ H ≠ 0 := ⟨m, fun d => (lt _ m.le_succ).not_ge (Nat.le_of_dvd n0.bot_lt d), z⟩
  have t : ∃ f κ, ¬ p ^ (f + 1) ∣ κ ∧ coeff κ H ≠ 0 := ⟨m, s⟩
  obtain ⟨κ, a, b⟩ := Nat.find_spec t
  refine ⟨_, Nat.find_min' t s, κ, a, ?_⟩
  rintro _ rfl
  refine ⟨b, fun n c => by_contra fun d => ?_⟩
  rcases q : Nat.find t with _ | f
  · simp [q] at d
  · exact Nat.find_min t (q ▸ f.lt_succ_self) ⟨n, q ▸ d, c⟩
end
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
theorem coeff_unit_and_pow_dvd_of_residues {s : ℕ → Qb p} {ω₀ : Qb p} {M j : ℕ} (s1 : ∀ m, ‖s m‖ ≤ 1) (sj : ‖s j‖ = 1) (pj : ¬ p ∣ j) (m0 : M ≠ 0) (o1 : ‖ω₀‖ = 1) : ∃ A₀, ∀ A ≠ A₀, ∃ m, ∀ i ≥ m, ∃ f ≤ m, ∃ κ, ¬ p ^ (f + 1) ∣ κ ∧
    ∀ (y T : ℕ) (ω c : Qb p) (a : (Qb p)[X]) (t : ℕ → Qb p), ‖ω‖ ≤ 1 → ω ^ p ^ y = ω₀ → ‖c‖ = 1 → (∀ m, ‖a.coeff m‖ ≤ 1 ∧ ‖t m‖ ≤ 1 ∧ ‖a.coeff m - t m‖ < 1 ∧ (m ≤ T + 1 → ‖t m ^ p ^ y - c * s m‖ < 1)) →
      ∀ n ≤ T, ∀ x, x = (derivative a ^ A * (C ω + X) ^ (A + 2 * M * (p ^ i - 1))).coeff n → (n = κ → ¬ ‖x‖ < 1) ∧ (¬ ‖x‖ < 1 → p ^ f ∣ n) := by
  let r := IsLocalRing.residue (algebraicIntegerValuationSubring p)
  have k : ∀ x : algebraicIntegerValuationSubring p, r x = 0 ↔ ‖x.1‖ < 1 := fun x => by
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (Qb p) NNReal)) (a := x)).trans (by rw [PadicAlgCl.valuation_def]; rfl)
  have : CharP (IsLocalRing.ResidueField (algebraicIntegerValuationSubring p)) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast r, k]; exact norm_lt_one_of_valuation_ge_pos hasValuationEq_prime_one.le one_pos)
  let G := PowerSeries.mk fun m => r ⟨_, r2_O.2 (s1 (m + 1))⟩ * (m + 1)
  obtain ⟨A₀, h⟩ := exists_coeff_series_ne_zero_and_pow_dvd p (G := G) (fun e => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := j) (by rintro rfl; simp at pj)
    have := congrArg (PowerSeries.coeff j) e
    rw [PowerSeries.coeff_mk, map_zero, mul_eq_zero, k, ← Nat.cast_succ, CharP.cast_eq_zero_iff _ p] at this
    exact this.elim sj.not_lt pj) (o := r ⟨ω₀, r2_O.2 o1.le⟩) (mt (k _).1 o1.not_lt) m0
  refine ⟨A₀, fun A n => (h A n).imp fun m h i l => (h i l).imp fun f => And.imp_right (Exists.imp fun κ => And.imp_right fun h y T ω c a t w1 wy c1 ha n nT x hx => ?_)⟩
  obtain ⟨h1, h2⟩ := h _ rfl
  generalize A + 2 * M * (p ^ i - 1) = e at *
  let φ := (iterateFrobenius _ p y).comp r
  let a' : PowerSeries (algebraicIntegerValuationSubring p) := PowerSeries.mk fun m => ⟨_, r2_O.2 (ha (m + 1)).1⟩ * (m + 1)
  let χ := a' ^ A * (PowerSeries.C ⟨ω, r2_O.2 w1⟩ + PowerSeries.X) ^ e
  have e1 : x = (PowerSeries.coeff n χ).1 := by
    have : PowerSeries.map (algebraicIntegerValuationSubring p).subtype a' = derivative a := PowerSeries.ext fun m => by simp [a', coeff_derivative]
    rw [hx, ← coeff_coe, ← ValuationSubring.coe_subtype, ← PowerSeries.coeff_map]
    simp [χ, this]
  have e2 : PowerSeries.X ^ (T + 1) ∣ PowerSeries.map φ a' - PowerSeries.C (r ⟨c, r2_O.2 c1.le⟩) * G := PowerSeries.X_pow_dvd_iff.2 fun m o => by
    have u := (k (⟨_, r2_O.2 (ha (m + 1)).1⟩ - ⟨_, r2_O.2 (ha (m + 1)).2.1⟩)).2 (ha (m + 1)).2.2.1
    have v := (k (⟨_, r2_O.2 (ha (m + 1)).2.1⟩ ^ p ^ y - ⟨c, r2_O.2 c1.le⟩ * ⟨_, r2_O.2 (s1 (m + 1))⟩)).2 ((ha (m + 1)).2.2.2 o)
    rw [map_sub, sub_eq_zero] at u v
    rw [map_pow, map_mul, ← u] at v
    ((first | rewrite [map_sub] | erw [map_sub] | simp only [map_sub] | skip); (first | rewrite [PowerSeries.coeff_map] | erw [PowerSeries.coeff_map] | simp only [PowerSeries.coeff_map] | skip); (first | rewrite [PowerSeries.coeff_C_mul] | erw [PowerSeries.coeff_C_mul] | simp only [PowerSeries.coeff_C_mul] | skip); (first | rewrite [PowerSeries.coeff_mk] | erw [PowerSeries.coeff_mk] | simp only [PowerSeries.coeff_mk] | skip); (first | rewrite [PowerSeries.coeff_mk] | erw [PowerSeries.coeff_mk] | simp only [PowerSeries.coeff_mk] | skip); (first | rewrite [map_mul] | erw [map_mul] | simp only [map_mul] | skip); (first | rewrite [map_add] | erw [map_add] | simp only [map_add] | skip); (first | rewrite [map_natCast] | erw [map_natCast] | simp only [map_natCast] | skip); (first | rewrite [map_one] | erw [map_one] | simp only [map_one] | skip); (first | rewrite [← mul_assoc] | erw [← mul_assoc] | simp only [← mul_assoc] | skip); (first | rewrite [← v] | erw [← v] | simp only [← v] | skip); (try with_reducible rfl))
    exact sub_self _
  have e3 := PowerSeries.X_pow_dvd_iff.1 ((e2.trans (sub_dvd_pow_sub_pow _ _ A)).mul_right ((PowerSeries.C (r ⟨ω₀, r2_O.2 o1.le⟩) + PowerSeries.X) ^ e)) n (by omega)
  have e4 : φ ⟨ω, r2_O.2 w1⟩ = r ⟨ω₀, r2_O.2 o1.le⟩ := (map_pow r _ _).symm.trans (congrArg r (Subtype.ext wy))
  rw [sub_mul, show PowerSeries.map φ a' ^ A * _ = PowerSeries.map φ χ by simp only [χ, map_mul, map_pow, map_add, PowerSeries.map_C, PowerSeries.map_X, e4], map_sub, sub_eq_zero, mul_pow, mul_assoc, ← map_pow,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_map] at e3
  have e5 : ‖x‖ < 1 ↔ PowerSeries.coeff n (G ^ A * (PowerSeries.C (r ⟨ω₀, r2_O.2 o1.le⟩) + PowerSeries.X) ^ e) = 0 := by
    rw [e1, ← k, ← map_eq_zero (iterateFrobenius _ p y), show iterateFrobenius _ p y (r _) = _ from e3, mul_eq_zero_iff_left (pow_ne_zero A (mt (k ⟨c, r2_O.2 c1.le⟩).1 c1.not_lt))]
  exact ⟨fun o => mt e5.1 (o ▸ h1), fun o => h2 n (mt e5.2 o)⟩
theorem pow_prime_pow_mul_eq_self₃ {x : Qb p} {n : ℕ} (h : x ^ p ^ n = x) (i : ℕ) : x ^ p ^ (n * i) = x := by
  induction i with
  | zero => simp
  | succ i k => rw [mul_add_one, pow_add, pow_mul, k, h]
theorem te_mul₃ {a b : Qb p} (h : PadicElementCondition a) (k : PadicElementCondition b) : PadicElementCondition (a * b) :=
  let ⟨i, i0, h⟩ := h; let ⟨j, j0, k⟩ := k; ⟨i * j, mul_ne_zero i0 j0, (mul_pow a b _).trans (congrArg₂ (· * ·) (pow_prime_pow_mul_eq_self₃ h j) (mul_comm j i ▸ pow_prime_pow_mul_eq_self₃ k i))⟩
theorem exists_te_vg_add_sub {a b : Qb p} (h : PadicElementCondition a) (k : PadicElementCondition b) : ∃ s, PadicElementCondition s ∧ ValuationAtLeast₂ (a + b - s) 1 := by
  obtain ⟨s, t, l⟩ : ∃ s, PadicElementCondition s ∧ ‖a + b - s‖ < 1 := by
    rcases (cl_0.1 (cl_add (cl_te' h) (cl_te' k))).eq_or_lt with e | e
    · obtain ⟨N, s, x, y, z⟩ := AbsoluteGenusZero.exists_teichmuller_rootOfUnity_near e
      exact ⟨s, padicElementCondition_of_pow_eq_one x y, z⟩
    · exact ⟨0, ⟨1, one_ne_zero, by simp [hp.out.ne_zero]⟩, by simpa⟩
  refine ⟨s, t, ?_⟩
  have u := Vg_add_pow_pow_sub (cl_te' h) (cl_te' k)
  have v := Vg_add_pow_pow_sub (cl_te' t) (cl_0.2 l.le)
  obtain ⟨i, i0, h⟩ := h
  obtain ⟨j, j0, k⟩ := k
  obtain ⟨n, n0, t⟩ := t
  have w := cl_sub (v (i * (j * n))) (u (i * (j * n)))
  rw [pow_prime_pow_mul_eq_self₃ h, mul_left_comm, pow_prime_pow_mul_eq_self₃ k, ← mul_assoc, mul_comm _ n, pow_prime_pow_mul_eq_self₃ t, add_sub_cancel, mul_zero, add_zero] at w
  obtain z | z := eq_or_ne (a + b - s) 0
  · exact z ▸ cl_z 1
  refine le_of_eq_of_le (norm_eq_of_norm_sub_lt_norm₃ ?_).symm w
  rw [show ∀ x y : Qb p, x - s - y - (x - a - b) - (a + b - s) = -y by intros; ring, norm_neg, norm_pow]
  exact pow_lt_self_of_lt_one₀ (norm_pos_iff.2 z) l (Nat.one_lt_pow (by positivity) hp.out.one_lt)
theorem exists_te_vg_mul_sub {γ : ℝ} (g0 : 0 ≤ γ) {x y : Qb p} (u : ∃ t, PadicElementCondition t ∧ ValuationAtLeast₂ (x - t) γ) (v : ∃ t, PadicElementCondition t ∧ ValuationAtLeast₂ (y - t) γ) : ∃ t, PadicElementCondition t ∧ ValuationAtLeast₂ (x * y - t) γ := by
  obtain ⟨a, h, u⟩ := u
  obtain ⟨b, k, v⟩ := v
  have := cl_add (cl_mono (cl_mul u (cl_add (cl_mono v g0) (cl_te' k))) (add_zero γ).ge) (cl_mono (cl_mul (cl_te' h) v) (zero_add γ).ge)
  rw [show (x - a) * (y - b + b) + a * (y - b) = x * y - a * b by ring] at this
  exact Exists.intro (a * b) (And.intro (te_mul₃ h k) this)
variable (p) in
def nearRootOfUnityOrZero {γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : Subsemiring (Qb p) where
  carrier := {x | ∃ t, PadicElementCondition t ∧ ValuationAtLeast₂ (x - t) γ}
  one_mem' := ⟨1, ⟨1, one_ne_zero, one_pow _⟩, by simpa using cl_z γ⟩
  zero_mem' := ⟨0, ⟨1, one_ne_zero, by simp [hp.out.ne_zero]⟩, by simpa using cl_z γ⟩
  add_mem' := fun ⟨a, h, u⟩ ⟨b, k, v⟩ => (exists_te_vg_add_sub h k).imp fun s o => ⟨o.1, by
    convert cl_add (cl_add u v) (cl_mono o.2 g1) using 1
    ring⟩
  mul_mem' := exists_te_vg_mul_sub g0
theorem coeff_mul_mem_subsemiring {S : Subsemiring (Qb p)} {f g : (Qb p)[X]} (h : ∀ i, f.coeff i ∈ S) (k : ∀ i, g.coeff i ∈ S) (i : ℕ) : (f * g).coeff i ∈ S := coeff_mul f g i ▸ sum_mem fun _ _ => mul_mem (h _) (k _)
theorem coeff_pow_mem_subsemiring {S : Subsemiring (Qb p)} {f : (Qb p)[X]} (h : ∀ i, f.coeff i ∈ S) (n : ℕ) : ∀ i, (f ^ n).coeff i ∈ S := by
  induction n with
  | zero => intro i; rw [pow_zero, coeff_one]; split_ifs; exacts [one_mem S, zero_mem S]
  | succ n e => exact pow_succ f n ▸ coeff_mul_mem_subsemiring e h
end ProPGrothendieck.CurveTowers.T.R
