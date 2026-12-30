import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section22.Part13
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.V
open Polynomial Finset Filter
variable {K S : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {E : Subfield K} {f : Cubic K} {r : ℕ} {u w b : Fin r → K} {x y : S → K} {γ : Fin r → S → K}
omit [IsUltrametricDist K] in
theorem aeval_apply_eq_eval_pointwise (P : K[X]) (v : S) : aeval x P v = P.eval (x v) := by rw [aeval_eq_sum_range, eval_eq_sum_range]; simp
section
variable (o : ∀ v, LiesOnCubicCurve f (x v) (y v) ∧ 1 < ‖x v‖ ∧ ‖f.b‖ < ‖x v‖ ∧ ‖f.c‖ < ‖x v‖ ∧ ‖f.d‖ < ‖x v‖ ∧ ∀ l, ‖u l‖ < ‖x v‖ ∧ ‖w l‖ < ‖x v‖ ∧ ‖b l‖ ^ 2 < ‖x v‖) (hγ : ∀ l v, γ l v = ph (x v) (y v) (u l) (w l) + b l)
include o
theorem sub_div_mem_principalUnits_and_norm_sub (l v) : (x v - u l) / x v ∈ shU K ∧ ‖x v - u l‖ = ‖x v‖ := by
  have x0 := one_pos.trans (o v).2.1
  have : (x v - u l) / x v ∈ shU K := by
    rw [sub_div, div_self (norm_pos_iff.1 x0), sub_eq_add_neg]
    exact add_mem_principalUnits (one_mem _) (by simpa using norm_div_pow_succ_lt_one (o v).2.1 ((o v).2.2.2.2.2 l).1 0)
  exact ⟨this, by simpa [div_eq_one_iff_eq x0.ne'] using sh_n1 this⟩
include hγ
theorem sh_hs (v) : 1 ≤ ‖y v / x v‖ ∧ ‖x v‖ = ‖y v / x v‖ ^ 2 ∧ ‖y v‖ = ‖y v / x v‖ ^ 3 ∧ ∀ l, ‖γ l v‖ ≤ ‖y v / x v‖ := by
  obtain ⟨a, h1, c, d, e, g⟩ := o v
  have x0 := one_pos.trans h1
  have k := sh_n1 (sq_div_cube_mem_principalUnits a h1 c d e)
  rw [norm_div, norm_pow, norm_pow, div_eq_one_iff_eq (pow_pos x0 3).ne'] at k
  have k2 : ‖x v‖ = ‖y v / x v‖ ^ 2 := by rw [norm_div, div_pow, k]; field_simp
  have k1 : 1 ≤ ‖y v / x v‖ := (one_le_sq_iff₀ (norm_nonneg _)).1 (h1.le.trans_eq k2)
  have k3 : ‖y v‖ = ‖y v / x v‖ ^ 3 := by rw [pow_succ, ← k2, norm_div]; field_simp
  refine ⟨k1, k2, k3, fun l => hγ l v ▸ sh_le ?_ ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ((g l).2.2.le.trans_eq k2))⟩
  rw [ph, norm_div, norm_div, (sub_div_mem_principalUnits_and_norm_sub o l v).2]
  exact div_le_div_of_nonneg_right (sh_le le_rfl ((g l).2.1.le.trans (k2.trans_le ((pow_le_pow_right₀ k1 (by omega)).trans_eq k3.symm)))) x0.le
variable (L : shL E.toSubring x y γ)
include L
theorem sh_h1 (l : Fin r) (bl : b l ∈ E) (fa : f.a = 1) {n : ℕ} (n0 : n ≠ 0) {R : ℝ} {A B : K[X]} {t : K} (c : ∀ m, A.coeff m ∈ E ∧ B.coeff m ∈ E) (ht : ‖t‖ * R < 1) {κ : Kˣ} (e : κ.1 • ((X - C (u l)) ^ (2 * n) * (1 - t • X)) = A ^ 2 - B ^ 2 * f.toPoly)
    {H : (MvPolynomial (Fin 2) E)[X]} (d : H.natDegree ≤ 2 * n) (h : ∀ x y, LiesOnCubicCurve f x y → x ≠ u l → A.eval x + B.eval x * y = (x - u l) ^ (2 * n) * H.eval₂ (MvPolynomial.eval₂Hom E.subtype ![x, y]) (ph x y (u l) (w l))) :
    ∃ (g : S → K) (q : ℕ) (C : ℝ), g ∈ shR E.toSubring x y γ q (Pi.single l (2 * n)) ∧ ∀ v, ‖g v‖ ≤ C ∧ (‖x v‖ < R → g v * (y v / x v) ^ (2 * n) ∈ shU K) := by
  have x0 : ∀ v, x v ≠ 0 := fun v => norm_pos_iff.1 (one_pos.trans (o v).2.1)
  have xu : ∀ v, x v - u l ≠ 0 := fun v => norm_pos_iff.1 ((one_pos.trans (o v).2.1).trans_eq (sub_div_mem_principalUnits_and_norm_sub o l v).2.symm)
  have pw : ∀ i, (γ l - b l • 1) ^ i ∈ shR E.toSubring x y γ i (Pi.single l i) := fun i => by
    induction i with
    | zero => simpa using sh_x (i := 0) le_rfl
    | succ i ih => rw [pow_succ, Pi.single_add]; exact sh_mul L ih (sub_mem (by simpa using sh_g (l := l) (i := 1) (by simp) le_rfl) (smul_mem_of_mem_subring bl (by simpa using sh_x (i := 0) (by omega))))
  choose q hq using fun i => sh_mv L le_rfl (H.coeff i)
  obtain ⟨d1, d2⟩ := sh_par (A := A) (B := B) (g := f.toPoly) (m := 2 * n + 1) (by rw [Cubic.natDegree_of_a_ne_zero (by simp [fa])]; decide) (e ▸ (natDegree_smul_le _ _).trans (natDegree_mul_le.trans (add_le_add (by simp)
    (natDegree_sub_le_of_le (by simp) ((natDegree_smul_le _ _).trans natDegree_X_le) : _ ≤ max 1 1))))
  rw [Cubic.natDegree_of_a_ne_zero (by simp [fa])] at d2
  obtain ⟨C, hC⟩ := sh_bd (sh_hs o hγ) (aeval_add_aeval_mul_mem_poleFiltration (O := ⊤) (n := 0) (q := 2 * (2 * n)) (B := A) (B' := B) (fun _ => trivial) (fun _ => trivial) (by omega) (by rcases d2 with rfl | d2 <;> [simp; skip] <;> omega))
  refine ⟨fun v => (A.coeff n)⁻¹ * ((A.eval (x v) + B.eval (x v) * y v) / (x v - u l) ^ (2 * n)), ∑ i ∈ range (H.natDegree + 1), (q i + i), ‖(A.coeff n)⁻¹‖ * C, ?_, fun v => ⟨?_, fun m => ?_⟩⟩
  · convert smul_mem_of_mem_subring (O := E.toSubring) (E.inv_mem (c n).1) (sum_mem (t := range (H.natDegree + 1)) fun i m => poleFiltration_mono (sh_mul L (hq i) (pw i)) (single_le_sum (f := fun i => q i + i) (fun _ _ => Nat.zero_le _) m) (n' := Pi.single l (2 * n)) fun k => by
      have := mem_range.1 m
      by_cases z : k = l <;> simp [z]
      omega) using 1
    funext v
    rw [h _ _ (o v).1 (sub_ne_zero.1 (xu v)), mul_div_cancel_left₀ _ (pow_ne_zero _ (xu v)), eval₂_eq_sum_range, Pi.smul_apply, Finset.sum_apply]
    refine congrArg _ (sum_congr rfl fun i _ => congrArg₂ _ (Eq.trans ?_ (MvPolynomial.map_eval₂Hom _ _ (Pi.evalRingHom (fun _ => K) v) _).symm) (by simp [hγ]))
    congr 2
    funext j; fin_cases j <;> rfl
  · have := hC v
    rw [pow_mul, ← (sh_hs o hγ v).2.1, Pi.add_apply, Pi.mul_apply, aeval_apply_eq_eval_pointwise, aeval_apply_eq_eval_pointwise] at this
    rw [norm_mul, norm_div, norm_pow, (sub_div_mem_principalUnits_and_norm_sub o l v).2]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos (norm_pos_iff.2 (x0 v)) _)).2 this) (norm_nonneg _)
  obtain ⟨a, h1, c, d, g, k⟩ := o v
  convert mul_mem (mul_mem (div_dominant_monomial_mem_principalUnits a h1 c d g (k l).1 ((norm_mul _ _).trans_lt ((mul_le_mul_of_nonneg_left m.le (norm_nonneg _)).trans_lt ht)) e) (pow_mem (inv_mem_principalUnits (sub_div_mem_principalUnits_and_norm_sub o l v).1) (2 * n))) (pow_mem (sq_div_cube_mem_principalUnits a h1 c d g) n) using 1
  have := x0 v
  have := xu v
  simp only [inv_div, div_pow, ← div_div, div_eq_mul_inv _ (A.coeff n)]
  generalize (A.coeff n)⁻¹ = α
  field_simp
  ring
theorem sh_h (un : Nonempty S → ∀ C, ∃ v, C < ‖y v / x v‖) {M : ℕ} (M3 : 3 ≤ M) {g : Fin r → S → K} {q : Fin r → ℕ} {C : Fin r → ℝ} (h : ∀ l, g l ∈ shR E.toSubring x y γ (q l) (Pi.single l M)) (c : ∀ l v, ‖g l v‖ ≤ C l) :
    ∏ l, g l ∈ shR E.toSubring x y γ M fun _ => M := by
  obtain z | z := isEmpty_or_nonempty S
  · rw [Subsingleton.elim (∏ l, g l) 0]; exact zero_mem _
  have k : ∀ T : Finset (Fin r), ∏ l ∈ T, g l ∈ shR E.toSubring x y γ (∑ l ∈ T, q l) (∑ l ∈ T, Pi.single l M) := fun T => by
    induction T using Finset.cons_induction with
    | empty => simpa using sh_x (i := 0) le_rfl
    | cons l T _ ih => rw [prod_cons, sum_cons, sum_cons]; exact sh_mul L (h l) ih
  obtain ⟨A, B, B', -, -, a1, a2, e⟩ := exists_normalForm_of_mem_poleFiltration (x := x) (y := y) (γ := γ) (a := ∏ l, g l) (n := fun _ => M) E.toSubring.one_mem (Nat.le_add_left 3 (∑ l, q l)) (by
    simpa using poleFiltration_mono (k univ) (Nat.le_add_right _ 3) fun l => by simp [Pi.single_apply])
  have m : ∑ l, aeval (γ l) (A l) ∈ shR E.toSubring x y γ M fun _ => M := sum_mem fun l _ => by
    simpa using sh_ae (fun j => (a2 j).1 l) (γ l) 1 fun i t => by simpa using sh_g (t.trans (a1 l)) (t.trans (a1 l))
  obtain ⟨D, d⟩ := sh_bd (sh_hs o hγ) m
  obtain ⟨b1, b2⟩ := natDegree_le_of_norm_le_mul_pow (sh_hs o hγ) (un z) M3 (B := B) (B' := B') (C := ∏ l, C l + D) fun v => by
    have t : ‖(∏ l, g l) v‖ ≤ ∏ l, C l := by rw [Finset.prod_apply, norm_prod]; exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => c l v
    rw [← sub_eq_iff_eq_add'.2 e, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (t.trans (le_mul_of_one_le_right ((norm_nonneg _).trans t) (one_le_pow₀ (sh_hs o hγ v).1))) (d v))
  exact e ▸ add_mem m (aeval_add_aeval_mul_mem_poleFiltration (fun j => (a2 j).2.1) (fun j => (a2 j).2.2) b1 b2)
omit L in
theorem exists_norm_sum_smul_mul_div_pow_lt_one (R : ℝ) (M N : ℕ) : ∃ δ > (0 : ℝ), ∀ η : Fin r → K, (∀ l, ‖η l‖ < δ) → ∀ v, ‖x v‖ < R → ‖(∑ l, η l • γ l ^ M) v * (y v / x v) ^ N‖ < 1 := by
  refine ⟨((|R| + 1) ^ (M + N))⁻¹, by positivity, fun η h v m => ?_⟩
  obtain ⟨a, c, -, d⟩ := sh_hs o hγ v
  rw [Finset.sum_apply, sum_mul]
  refine sum_induction _ (fun z : K => ‖z‖ < 1) (fun _ _ => sh_lt) (by simp) fun l _ => ?_
  have s : ‖y v / x v‖ ≤ |R| + 1 := (le_self_pow₀ a two_ne_zero).trans (c.ge.trans (m.le.trans ((le_abs_self R).trans (lt_add_one _).le)))
  rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, mul_assoc, norm_mul, norm_mul, norm_pow, norm_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((d l).trans s) M) (pow_le_pow_left₀ (norm_nonneg _) s N) (by positivity) (by positivity)) (norm_nonneg _)).trans_lt ?_
  rw [← pow_add, ← lt_div_iff₀ (by positivity), one_div]
  exact h l
end
theorem exists_bounded_coeff_eq_pow_mul (L : shL E.toSubring x y γ) {π : K} (e : π ∈ E) (π0 : π ≠ 0) (π1 : ‖π‖ < 1) {q : ℕ} (q2 : 2 ≤ q) {N} (hN : N ∈ shR E.toSubring x y γ (q + 1) fun _ => q) {κ : Fin r → K} (k : ∀ l, κ l ∈ E) :
    ∃ C₀ : ℝ, ∀ ν : Fin r → K, (∀ l, ν l ∈ E.toSubring ⊓ shO K) → ∀ j D, D = (q + 1) * (j + 1) → ∃ (A : Fin r → K[X]) (B B' : K[X]), 2 * B.natDegree ≤ D ∧ 2 * B'.natDegree + 3 ≤ D ∧ (∀ l, (A l).natDegree ≤ D ∧ (A l).coeff D = κ l ^ (j + 1) * ν l) ∧
      (∀ P ∈ Set.range A ∪ {B, B'}, ∀ i, P.coeff i ∈ E ∧ ‖P.coeff i‖ ≤ C₀ ^ D) ∧ ∑ l, aeval (γ l) (A l) + aeval x B + aeval x B' * y = (N + ∑ l, κ l • γ l ^ (q + 1)) ^ j * (N + ∑ l, (κ l * ν l) • γ l ^ (q + 1)) := by
  have πO : π ∈ E.toSubring ⊓ shO K := ⟨e, π1.le⟩
  obtain ⟨a, L'⟩ := (sh_sc e π1 L).exists
  have ω0 := pow_ne_zero a π0
  have ωO := pow_mem πO a
  generalize π ^ a = ω at L' ω0 ωO
  obtain ⟨c, c1, c2⟩ := ((eventually_smul_mem_integral_poleFiltration e π1 ωO.1 ω0 hN 1 (one_mem _)).and (eventually_all.2 fun l => sh_ev e π1 (div_mem (k l) (pow_mem ωO.1 (q + 1))))).exists
  have σ0 := pow_ne_zero c π0
  have σO := pow_mem πO c
  generalize π ^ c = σ at c1 c2 σ0 σO
  refine ⟨‖σ⁻¹‖, fun ν n j D hD => ?_⟩
  have jD : j + 1 ≤ D := hD ▸ Nat.le_mul_of_pos_left _ (by omega)
  have qD : q + 1 ≤ D := hD ▸ Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨D, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  have t : ∀ ν : Fin r → K, σ • (N + ∑ l, (κ l * ν l) • γ l ^ (q + 1)) - ∑ l, (σ * (κ l / ω ^ (q + 1)) * ν l) • (ω • γ l) ^ (q + 1) = (σ * 1) • N := fun ν => by
    rw [smul_add, smul_sum, mul_one, add_sub_assoc, ← sum_sub_distrib, sum_eq_zero fun l _ => by rw [_root_.smul_pow, smul_smul, smul_smul, sub_eq_zero]; congr 1; field_simp, add_zero]
  obtain ⟨A, B, B', b1, b2, a1, a2, z⟩ := exists_normalForm_of_mem_poleFiltration ωO (by omega) (sh_lp L' (fun l => mul_mem (c2 l) (one_mem _)) (fun l => mul_mem (c2 l) (n l)) ((t 1).symm ▸ c1) ((t ν).symm ▸ c1) j D hD)
  have v : ∀ l, (σ * (κ l / ω ^ (q + 1)) * 1) ^ j * (σ * (κ l / ω ^ (q + 1)) * ν l) * ω ^ (D + 1) = σ ^ (j + 1) * (κ l ^ (j + 1) * ν l) := fun l => by
    rw [hD, pow_mul]; simp only [mul_pow, div_pow]; field_simp; ring
  have s : ∀ a ∈ E.toSubring ⊓ shO K, σ⁻¹ ^ (j + 1) * a ∈ E ∧ ‖σ⁻¹ ^ (j + 1) * a‖ ≤ ‖σ⁻¹‖ ^ (D + 1) := fun a m => ⟨mul_mem (pow_mem (E.inv_mem σO.1) _) m.1, by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) m.2).trans (pow_le_pow_right₀ (by rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.2 σ0)).2 σO.2) jD)⟩
  refine ⟨fun l => σ⁻¹ ^ (j + 1) • (A l + monomial (D + 1) (σ ^ (j + 1) * (κ l ^ (j + 1) * ν l))), σ⁻¹ ^ (j + 1) • B, σ⁻¹ ^ (j + 1) • B', by have := natDegree_smul_le (σ⁻¹ ^ (j + 1)) B; omega, by have := natDegree_smul_le (σ⁻¹ ^ (j + 1)) B'; omega,
    fun l => ⟨(natDegree_smul_le _ _).trans (natDegree_add_le_of_degree_le ((a1 l).trans D.le_succ) (natDegree_monomial_le _)), by simp [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (a1 l)), σ0]⟩, ?_, ?_⟩
  · rintro _ (⟨l, rfl⟩ | rfl | rfl) i <;> rw [coeff_smul] <;> refine s _ ?_
    · rw [coeff_add, coeff_monomial, ← v]
      refine add_mem ((a2 i).1 l) ?_
      split_ifs
      exacts [mul_mem (mul_mem (pow_mem (mul_mem (c2 l) (one_mem _)) _) (mul_mem (c2 l) (n l))) (pow_mem ωO _), zero_mem _]
    exacts [(a2 i).2.1, (a2 i).2.2]
  simp only [_root_.smul_pow, smul_smul, v, smul_mul_smul_comm, ← pow_succ, Pi.one_apply, sub_eq_iff_eq_add] at z
  simp only [mul_one] at z
  rw [← inv_smul_smul₀ (pow_ne_zero (j + 1) σ0) (_ ^ j * _), z]
  simp only [map_smul, map_add, aeval_monomial, ← Algebra.smul_def, inv_pow, smul_add, sum_add_distrib, smul_sum, smul_mul_assoc]
  ring
theorem sh_of (t2 : T2) (ut : MultipleNearOrigin) : ShapeLemma := by
  intro p K _ _ _ _ _ π hp p2 π0 π1 E f r u w b _ e cl hf h
  have := Fact.mk hp
  obtain ⟨R₀, r1, r2, r3, r4, r5⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop ‖f.b‖).and ((eventually_ge_atTop ‖f.c‖).and ((eventually_ge_atTop ‖f.d‖).and
    (eventually_all.2 fun l => (eventually_ge_atTop ‖u l‖).and ((eventually_ge_atTop ‖w l‖).and (eventually_ge_atTop (‖b l‖ ^ 2)))))))).exists
  refine ⟨R₀, fun R => ?_⟩
  let S := {v : K × K // LiesOnCubicCurve f v.1 v.2 ∧ R₀ < ‖v.1‖}
  obtain ⟨x, hx⟩ : ∃ x : S → K, x = fun v => v.1.1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : S → K, y = fun v => v.1.2 := ⟨_, rfl⟩
  have o : ∀ v, LiesOnCubicCurve f (x v) (y v) ∧ 1 < ‖x v‖ ∧ ‖f.b‖ < ‖x v‖ ∧ ‖f.c‖ < ‖x v‖ ∧ ‖f.d‖ < ‖x v‖ ∧ ∀ l, ‖u l‖ < ‖x v‖ ∧ ‖w l‖ < ‖x v‖ ∧ ‖b l‖ ^ 2 < ‖x v‖ := hx ▸ hy ▸ fun v =>
    ⟨v.2.1, r1.trans_lt v.2.2, r2.trans_lt v.2.2, r3.trans_lt v.2.2, r4.trans_lt v.2.2, fun l => ⟨(r5 l).1.trans_lt v.2.2, (r5 l).2.1.trans_lt v.2.2, (r5 l).2.2.trans_lt v.2.2⟩⟩
  have fE : f.b ∈ E ∧ f.c ∈ E ∧ f.d ∈ E := ⟨(hf (by simp)).1, (hf (by simp)).1, (hf (by simp)).1⟩
  have L := slope_add_relations fE h x y fun v => ⟨(o v).1, fun l z => ((o v).2.2.2.2.2 l).1.ne (by rw [z])⟩
  obtain ⟨γ, hγ, L⟩ : ∃ γ : Fin r → S → K, (∀ l v, γ l v = ph (x v) (y v) (u l) (w l) + b l) ∧ shL E.toSubring x y γ := ⟨_, fun _ _ => rfl, L⟩
  choose M M0 hM using fun l => ut p K π hp p2 π0 π1 E f (u l) (w l) R cl (fun a m => (hf m).2) (h l).1 (by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨fE.1, fE.2.1, fE.2.2, (h l).2.1 (by simp), (h l).2.1 (by simp)⟩)
  have n0 : ∏ l, M l ≠ 0 := prod_ne_zero_iff.2 fun l _ => M0 l
  have : ∀ l, ∃ (g : S → K) (q : ℕ) (C : ℝ), g ∈ shR E.toSubring x y γ q (Pi.single l (2 * (2 * ∏ l, M l))) ∧ ∀ v, ‖g v‖ ≤ C ∧ (‖x v‖ < R → g v * (y v / x v) ^ (2 * (2 * ∏ l, M l)) ∈ shU K) := fun l => by
    obtain ⟨k, z⟩ := ((dvd_prod_of_mem M (mem_univ l)).mul_left 2).mul_left 2
    obtain ⟨A, B, t, c, -, ht, ⟨κ, a⟩, H, d, g⟩ := hM l k (by rintro rfl; omega)
    rw [← z] at a d g
    exact sh_h1 o hγ L l ((h l).2.1 (by simp)) (h l).1.1 (by omega) c ht a d g
  choose g q C g1 g2 using this
  obtain ⟨n, hn⟩ : ∃ n, 2 * (2 * ∏ l, M l) = n + 1 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  rw [hn] at g1 g2
  obtain ⟨κ₀, k1, k2⟩ := sh_top (sh_h o hγ L (fun ⟨v⟩ c => by
    obtain ⟨a, m⟩ := NormedField.exists_lt_norm K (max R₀ (c ^ 2))
    obtain ⟨d, z⟩ := IsAlgClosed.exists_pow_nat_eq (f.toPoly.eval a) two_pos
    refine ⟨⟨(a, d), ⟨v.2.1.1, v.2.1.2.1, z⟩, (le_max_left _ _).trans_lt m⟩, lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_⟩
    rw [← (sh_hs o hγ _).2.1, hx]
    exact (le_max_right _ _).trans_lt m) (by omega) g1 fun l v => (g2 l v).1)
  obtain ⟨δ, δ0, hδ⟩ := exists_norm_sum_smul_mul_div_pow_lt_one o hγ R (n + 1) ((n + 1) * r)
  have U : ∀ κ : Fin r → K, (∀ l, ‖κ l - κ₀ l‖ < δ) → ∀ v, ‖x v‖ < R → (∏ l, g l - ∑ l, κ₀ l • γ l ^ (n + 1) + ∑ l, κ l • γ l ^ (n + 1)) v * (y v / x v) ^ ((n + 1) * r) ∈ shU K := fun κ m v c => by
    convert add_mem_principalUnits (prod_mem fun l (_ : l ∈ univ) => (g2 l v).2 c) (hδ _ m v c) using 1
    simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul, sub_smul, sum_sub_distrib, Pi.add_apply, Pi.sub_apply, Finset.prod_apply]
    ring
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one π1).norm.eventually_lt_const (u := δ) (by simpa using δ0)).exists
  have : ∀ l, ∃ κ ∈ E, κ ≠ 0 ∧ ‖κ - κ₀ l‖ < δ := fun l => by
    by_cases z : κ₀ l = 0
    · exact ⟨_, pow_mem e N, pow_ne_zero N π0, by rwa [z, sub_zero]⟩
    · exact ⟨_, k1 l, z, by simpa using δ0⟩
  choose κ κ1 κ2 κ3 using this
  obtain ⟨C₀, hC⟩ := exists_bounded_coeff_eq_pow_mul L e π0 π1 (by omega) k2 κ1
  choose m m0 a ha using fun l => (t2 p K π hp p2 π0 π1).2.1 _ (cl (κ1 l)) (κ2 l)
  have m1 : ∏ l, m l ≠ 0 := prod_ne_zero_iff.2 fun l _ => m0 l
  choose c hc using fun l => dvd_prod_of_mem m (mem_univ l)
  obtain ⟨s, m', s1, s2⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mul_ne_zero n.succ_ne_zero m1) p hp.ne_one
  refine ⟨C₀, m', s1, fun i i0 hi => ?_⟩
  obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_pow i p hp.pos)).1 hi.symm
  have d0 : d ≠ 0 := by rintro rfl; have := Nat.one_lt_pow i0 hp.one_lt; omega
  have ν1 : ∀ l, ((κ l ^ m l / π ^ a l) ^ (c l * d))⁻¹ ∈ shU K := fun l => inv_mem_principalUnits (pow_mem (show _ ∈ shU K from ha l) _)
  obtain ⟨k, hk⟩ := (eventually_all.2 fun l => (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (ν1 l)).comp (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt)).const_mul (κ l)).norm.eventually_lt_const (u := δ) (by simpa using δ0)).exists
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (mul_ne_zero (mul_ne_zero m1 d0) (pow_ne_zero k hp.ne_zero))
  rw [Nat.succ_eq_add_one] at hj s2
  obtain ⟨A, B, B', b1, b2, a1, a2, z⟩ := hC (fun l => ((κ l ^ m l / π ^ a l) ^ (c l * d))⁻¹ ^ p ^ k) (fun l => pow_mem (Subring.mem_inf.2 ⟨E.inv_mem (pow_mem (div_mem (pow_mem (κ1 l) _) (zpow_mem e _)) _), (sh_n1 (ν1 l)).le⟩) _) j _ rfl
  refine ⟨s + k, _, fun l => a l * (c l * d * p ^ k : ℕ), A, B, B', by rw [← hj, hd, ← mul_assoc, ← mul_assoc, s2]; ring, b1, b2, fun l => ⟨(a1 l).1, ?_⟩, a2, fun x' y' t1 t2 t3 => ?_⟩
  · rw [(a1 l).2, ← hj, hc l, zpow_mul, zpow_natCast, ← inv_pow, ← pow_mul, inv_div, div_pow, ← pow_mul, mul_assoc (m l), mul_assoc (m l), mul_div_cancel₀ _ (pow_ne_zero _ (κ2 l))]
  have t4 : ‖x ⟨(x', y'), t1, t2⟩‖ < R := hx ▸ t3
  have := mul_mem (pow_mem (U κ κ3 _ t4) j) (U (fun l => κ l * ((κ l ^ m l / π ^ a l) ^ (c l * d))⁻¹ ^ p ^ k) (fun l => by
    have := sh_lt (hk l) (κ3 l)
    rwa [Function.comp_apply, sub_pow_char_pow, one_pow, mul_sub, mul_one, sub_add_sub_cancel] at this) _ t4)
  rw [mul_pow, mul_mul_mul_comm, ← pow_succ, ← pow_mul, mul_right_comm (n + 1), ← Pi.pow_apply, ← Pi.mul_apply (_ ^ j), ← z] at this
  simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, aeval_apply_eq_eval_pointwise, hγ, hx, hy] at this
  exact this
end ProPGrothendieck.CurveTowers.U.V
