import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Dense
noncomputable section
namespace FormsAsCovers.Powers.Bands
open GaussianFoundations Rules Filter Topology MeasureTheory Real
variable {L : Lin} [World L] {Z : GaussianFoundations.Flow} {C : Square L Z} [C.Wide] {S : Zeros.Spectrum Z} {A : Z → ℝ} {ε : ℝ}

theorem exists_abs_bound (h : ∀ c, ∃ M, Bound c M A) (r : ℝ) : ∃ M ≥ 0, ∀ z, |A z| ≤ M * exp (-r * |Z.pos z| - Z.pos z / 2) := by
  obtain ⟨M, a⟩ := h (-r); obtain ⟨M', b⟩ := h r
  refine ⟨max M M', le_max_of_le_left a.nonneg, fun z => ?_⟩
  obtain e | e := abs_choice (Z.pos z) <;> rw [e]
  exacts [(a.mono (le_max_left M M') z).trans_eq (by ring_nf), (b.mono (le_max_right M M') z).trans_eq (by ring_nf)]

theorem IsTheta.tsum {ι : Type} {f : ι → Z → ℝ} {u : ι → ℝ} (h : ∀ k, IsTheta C (f k)) (s : Summable u) (b : ∀ c, |c| ≤ 1 → ∀ k, Bound c (u k) (f k)) :
    (∀ z, Summable (f · z)) ∧ IsTheta C fun z => ∑' k, f k z := by
  have l (k z) : ‖f k z‖ ≤ u k := by simpa using b (1 / 2) (by norm_num) k z
  have sum (z) := s.of_norm_bounded (l · z)
  have c := continuous_tsum (fun k => (h k).continuous) s l
  have part (t : Finset ι) : IsTheta C (∑ k ∈ t, f k) := Finset.sum_induction _ _ (fun _ _ => .add) .zero fun k _ => h k
  have tail (t : Finset ι) (c) (m : |c| ≤ 1) : Bound c (∑' k : {k // k ∉ t}, u k) ((fun z => ∑' k, f k z) - ∑ k ∈ t, f k) := fun z => by
    rw [Pi.sub_apply, Finset.sum_apply, ← (sum z).sum_add_tsum_subtype_compl t, add_sub_cancel_left]
    exact tsum_of_norm_bounded (E := ℝ) ((s.subtype _).hasSum.mul_right _) fun k => b c m k z
  obtain ⟨K, k⟩ := exists_size_le Z
  have near (t) := k (c.sub (part t).continuous) (tail t 1 (by simp)) (tail t (-1) (by simp))
  refine ⟨sum, fun z => tsum_nonneg fun k => (h k).nonneg z, c, by simpa using (near ∅).1, fun ε p => ?_⟩
  obtain ⟨t, small⟩ := (((tendsto_tsum_compl_atTop_zero u).mul_const K).eventually_le_const (u := ε / 2) (by simpa)).exists
  obtain ⟨ψ, fin, e, d⟩ := (part t).near _ (half_pos p)
  have := size_add_le (near t).1 ((part t).integrable.sub (integrable_open fin.isOpen))
  rw [sub_add_sub_cancel] at this
  exact ⟨ψ, fin, by linarith, by linarith [(near t).2]⟩

theorem exists_theta_below [Zeros.Riemann] (G : S.Gives C.energy) (c : Continuous A) (k : HasCompactSupport A) (p : 0 < ε) :
    ∃ θ θ', IsTheta C θ ∧ IsTheta C θ' ∧ ∀ z, θ z - θ' z ∈ Set.Icc (A z - ε * exp (-Z.pos z / 2)) (A z) := by
  have half (x : ℝ) : (0 - 1 / 2) * x = -x / 2 := by ring
  obtain ⟨Φ, theta, decay, big⟩ : ∃ Φ, IsTheta C Φ ∧ (∀ c, ∃ M, Bound c M Φ) ∧ ∀ z, |Z.pos z| ≤ 1 → exp (-Z.pos z / 2) ≤ Φ z := by
    let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
    obtain ⟨θ, θ', u, u', b, d⟩ := exists_theta_test G (Zeros.flowTestFunctions.comp_pos (Z := Z) (φ := fun x => f x * (2 * exp (-x / 2))) (f.contDiff.mul (by fun_prop))
      f.hasCompactSupport.mul_right) one_pos
    refine ⟨θ, u, fun c => (d c).2, fun z l => ?_⟩
    have := (abs_le.1 (b z)).1
    simp only [Pi.sub_apply, half, f.one_of_mem_closedBall (x := Z.pos z) (by simpa [f])] at this
    linarith [show 0 ≤ θ' z from u'.nonneg z]
  obtain ⟨K, K0, decay⟩ := exists_abs_bound decay 1
  have slid (x z) : |slide x Φ z| ≤ K * exp (-|Z.pos z - x| - Z.pos z / 2) := by
    grw [slide_apply, abs_mul, abs_exp, decay, Z.pos_mul, Z.pos_real, mul_left_comm, ← exp_add]
    apply le_of_eq; ring_nf
  have geo : Summable fun j : ℤ => exp (-|(j : ℝ)|) := .of_nat_of_neg (by simpa using summable_exp_neg_nat) (by simpa using summable_exp_neg_nat)
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt p (1 + K * exp 1 * ∑' j : ℤ, exp (-|(j : ℝ)|))
  obtain ⟨θ, θ', u, u', near, far⟩ := exists_theta G c k d
  obtain ⟨M, M0, far⟩ := exists_abs_bound (A := θ - θ' - A) (fun r => by
    rw [sub_eq_add_neg _ A, ← neg_one_smul ℝ A]; exact ⟨_, (far r).1.choose_spec.add ((exists_decay c k r).choose_spec.smul _)⟩) 2
  let a (j : ℤ) := min δ (M * exp (2 - 2 * |(j : ℝ)|))
  have a0 (j) : 0 ≤ a j := by positivity
  obtain ⟨sum, v⟩ := IsTheta.tsum (fun j : ℤ => (theta.slide j).smul (a0 j)) (geo.mul_left (M * K * exp 2)) fun c l j z => by
    grw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (a0 j), slid, show a j ≤ _ from min_le_right ..]
    rw [mul_mul_mul_comm, mul_assoc (M * K), mul_assoc (M * K), ← exp_add, ← exp_add, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    linarith [neg_abs_le (c * Z.pos z), abs_mul c (Z.pos z), mul_le_of_le_one_left (abs_nonneg (Z.pos z)) l, abs_sub_abs_le_abs_sub (Z.pos z) j]
  refine ⟨θ, _, u, u'.add v, fun z => ?_⟩
  obtain ⟨n, l⟩ : ∃ n : ℤ, |Z.pos z - n| ≤ 1 := ⟨_, (abs_sub_round _).trans (by norm_num)⟩
  have b := near z
  rw [half] at b
  have lo : |(θ - θ' - A) z| ≤ ∑' j, (a j • slide j Φ) z := by
    refine le_trans ?_ ((sum z).le_tsum n fun j _ => mul_nonneg (a0 j) ((theta.slide j).nonneg z))
    have e : exp (-Z.pos z / 2) ≤ slide n Φ z := by
      grw [slide_apply, ← big _ (by rwa [Z.pos_mul, Z.pos_real]), Z.pos_mul, Z.pos_real, ← exp_add]; apply le_of_eq; ring_nf
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e (a0 n))
    rw [min_mul_of_nonneg _ _ (exp_pos _).le, mul_assoc, ← exp_add]
    exact le_min b ((far z).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [abs_sub_abs_le_abs_sub (n : ℝ) (Z.pos z), abs_sub_comm (Z.pos z) n])) M0))
  have hi := hasSum_le (fun j => ?_) (sum z).hasSum (((Equiv.subRight n).hasSum_iff.2 geo.hasSum).mul_left (δ * (K * (exp 1 * exp (-Z.pos z / 2)))))
  · simp only [Pi.sub_apply, abs_le] at b lo
    rw [Pi.add_apply]; constructor <;> linarith [mul_le_mul_of_nonneg_right small.le (exp_pos (-Z.pos z / 2)).le]
  refine (mul_le_mul (min_le_left ..) ((le_abs_self _).trans (slid j z)) ((theta.slide j).nonneg z) d.le).trans ?_
  simp only [Function.comp_apply, Equiv.subRight_apply, mul_assoc, ← exp_add, Int.cast_sub]
  gcongr δ * (K * exp ?_); linarith [abs_sub_le (j : ℝ) (Z.pos z) n, abs_sub_comm (Z.pos z) j]

theorem IsTheta.exists_sub_mem {θ Φ : Z → ℝ} (h : IsTheta C θ) (k : IsTheta C Φ) (m : mass Φ ≠ 0) (n : comass Φ ≠ 0) :
    ∃ a b : ℝ, θ - (a • Φ + b • Bands.slide 1 Φ) ∈ balanced C := by
  obtain ⟨a, b, e, e'⟩ : ∃ a b : ℝ, a * mass Φ + b * mass (Bands.slide 1 Φ) = mass θ ∧ a * comass Φ + b * comass (Bands.slide 1 Φ) = comass θ := by
    have : exp 1 - 1 ≠ 0 := by simp [sub_eq_zero]
    refine ⟨(exp 1 * mass θ / mass Φ - comass θ / comass Φ) / (exp 1 - 1), (comass θ / comass Φ - mass θ / mass Φ) / (exp 1 - 1) / exp (-1 / 2), ?_⟩
    simp only [slide_eq_shift, mass_smul, comass_smul, mass_shift, comass_shift, Z.exp_real]; constructor <;> field_simp <;> ring
  have pos {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) := And.intro ((k.smul p).add ((k.slide 1).smul q)) (degrees_add (k.smul p).integrable ((k.slide 1).smul q).integrable)
  obtain ⟨u, d⟩ := pos (negPart_nonneg a) (negPart_nonneg b)
  obtain ⟨v, d'⟩ := pos (posPart_nonneg a) (posPart_nonneg b)
  rw [← posPart_sub_negPart a, ← posPart_sub_negPart b] at e e'
  refine ⟨a⁺ - a⁻, b⁺ - b⁻, _, _, ⟨h.add u, v, ?_⟩, by module⟩
  simp only [degrees_add h.integrable u.integrable, d, d', mass_smul, comass_smul]; constructor <;> linarith
end FormsAsCovers.Powers.Bands
