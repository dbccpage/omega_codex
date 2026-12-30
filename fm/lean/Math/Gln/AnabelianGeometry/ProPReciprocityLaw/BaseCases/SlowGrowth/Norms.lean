import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Slow
open Filter MumfordTateTateForms MumfordTateTateForms.LG Comparison

variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {ι : ℂ →+* ℂ_[p]}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y : Fin n → ℂ} {Z : LevelRing.Lin n g}

theorem norm_combination_le {J : Type} [Fintype J] {c x : J → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ j, ‖ι (c j)‖ ≤ 1) (hx : ∀ j, ‖ι (x j)‖ ≤ M) : ‖ι (∑ j, c j * x j)‖ ≤ M := by
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM fun j _ => ?_
  rw [map_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc j)).trans (hx j)

theorem thetaNorm_nonneg (u : Fin g → ℂ) : 0 ≤ thetaNorm Φ ι y u := norm_nonneg _

theorem norm_theta_le (i : Φ.ι) (u : Fin g → ℂ) : ‖ι (Φ.θ i y u)‖ ≤ thetaNorm Φ ι y u :=
  norm_le_pi_norm (fun i => ι (Φ.θ i y u)) i

theorem norm_theta_mul_le (i j : Φ.ι) (u : Fin g → ℂ) :
    ‖ι (Φ.θ i y u * Φ.θ j y u)‖ ≤ thetaNorm Φ ι y u ^ 2 := by
  rw [map_mul, norm_mul, sq]
  exact mul_le_mul (norm_theta_le i u) (norm_theta_le j u) (norm_nonneg _) (thetaNorm_nonneg u)

variable (Φ ι y) in
theorem exists_norm_theta_eq (u : Fin g → ℂ) : ∃ i, ‖ι (Φ.θ i y u)‖ = thetaNorm Φ ι y u := by
  have : Nonempty Φ.ι := ⟨Φ.o⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖ι (Φ.θ i y u)‖
  exact ⟨i, (norm_theta_le i u).antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi)⟩

variable (G : IsGoodFibre Φ ι r y Z)
include G

theorem norm_two : ‖ι 2‖ = 1 := by
  have h : ‖((2 : ℕ) : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 G.ne_two)
  rw [← h, ← norm_algebraMap' ℂ_[p] ((2 : ℕ) : ℚ_[p]), map_natCast, map_ofNat, Nat.cast_ofNat]

theorem thetaNorm_pos (u : Fin g → ℂ) : 0 < thetaNorm Φ ι y u := by
  obtain ⟨l, -, hΦ⟩ := G.fam
  obtain ⟨Θ, -, -, -, -, hθ⟩ := hΦ.klein y G.integral.mem
  obtain ⟨i, hi⟩ := Θ.nz u
  rw [hθ] at hi
  exact (norm_pos_iff.2 ((map_ne_zero ι).2 hi)).trans_le (norm_theta_le i u)

theorem norm_form_le (j : Option (Fin g)) (u : Fin g → ℂ) :
    ‖ι (form Φ r y j u)‖ ≤ thetaNorm Φ ι y u :=
  norm_combination_le (thetaNorm_nonneg u) (fun _ => G.norm_const_le_one _) fun i => norm_theta_le i u

theorem thetaNorm_zero : thetaNorm Φ ι y 0 = 1 := by
  obtain ⟨l, -, hΦ⟩ := G.fam
  obtain ⟨c, _, hc⟩ := hΦ.zero
  obtain ⟨i, hi⟩ := exists_norm_theta_eq Φ ι y 0
  refine le_antisymm ?_ (by simpa [G.form_zero] using norm_form_le G none 0)
  rw [← hi, (hc y G.integral.mem).1 i]
  exact G.norm_le_one (c i).2

theorem thetaNorm_add_mul_sub_le (u v : Fin g → ℂ) :
    thetaNorm Φ ι y (u + v) * thetaNorm Φ ι y (u - v) ≤
      thetaNorm Φ ι y u ^ 2 * thetaNorm Φ ι y v ^ 2 := by
  obtain ⟨l, -, hΦ⟩ := G.fam
  obtain ⟨i, hi⟩ := exists_norm_theta_eq Φ ι y (u + v)
  obtain ⟨j, hj⟩ := exists_norm_theta_eq Φ ι y (u - v)
  obtain ⟨c, hc⟩ := hΦ.add i j
  rw [← hi, ← hj, ← norm_mul, ← map_mul, hc y G.integral.mem]
  refine norm_combination_le (by positivity) (fun s => G.norm_le_one (c s).2) fun s => ?_
  rw [map_mul, norm_mul]
  exact mul_le_mul (norm_theta_mul_le _ _ u) (norm_theta_mul_le _ _ v) (norm_nonneg _) (sq_nonneg _)

theorem thetaNorm_double (u : Fin g → ℂ) : thetaNorm Φ ι y (u + u) = thetaNorm Φ ι y u ^ 4 := by
  refine le_antisymm ?_ ?_
  · simpa [thetaNorm_zero G, ← pow_add] using thetaNorm_add_mul_sub_le G u u
  obtain ⟨l, -, hΦ⟩ := G.fam
  obtain ⟨i, hi⟩ := exists_norm_theta_eq Φ ι y u
  obtain ⟨c, hc⟩ := hΦ.null i
  rw [← hi, ← norm_pow, ← map_pow, hc y G.integral.mem]
  exact norm_combination_le (thetaNorm_nonneg _) (fun s => G.norm_le_one (c s).2)
    fun s => norm_theta_le s _

theorem thetaNorm_add_mul_sub (u v : Fin g → ℂ) :
    thetaNorm Φ ι y (u + v) * thetaNorm Φ ι y (u - v) =
      thetaNorm Φ ι y u ^ 2 * thetaNorm Φ ι y v ^ 2 := by
  refine (thetaNorm_add_mul_sub_le G u v).antisymm
    (le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (thetaNorm_nonneg _) (thetaNorm_nonneg _)) ?_)
  have h := thetaNorm_add_mul_sub_le G (u + v) (u - v)
  rw [show u + v + (u - v) = u + u by abel, show u + v - (u - v) = v + v by abel,
    thetaNorm_double G, thetaNorm_double G] at h
  linarith

theorem eventually_norm_form {𝓖 : Filter (Fin g → ℂ)} (h𝓖 : IsGenericFilter Φ ι y 𝓖) :
    ∀ᶠ u in 𝓖, ‖ι (form Φ r y none u)‖ = thetaNorm Φ ι y u := by
  classical
  have e : LevelRing.frm Φ y (∑ i, MvPolynomial.C (r none i : ℂ) * MvPolynomial.X i) = form Φ r y none := by
    ext u
    simp [LevelRing.frm, form]
  have h := h𝓖.norm_eq _ 1 (MvPolynomial.IsHomogeneous.sum Finset.univ _ _
    fun i _ => MvPolynomial.isHomogeneous_C_mul_X (r none i : ℂ) i)
  simp only [e, pow_one] at h
  refine h (fun d => ?_) (by simp [G.form_zero])
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  refine norm_combination_le zero_le_one (fun _ => G.norm_const_le_one _) fun i => ?_
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

theorem eventually_form_ne_zero {𝓖 : Filter (Fin g → ℂ)} (h𝓖 : IsGenericFilter Φ ι y 𝓖) :
    ∀ᶠ u in 𝓖, form Φ r y none u ≠ 0 :=
  (eventually_norm_form G h𝓖).mono fun u hu =>
    (map_ne_zero ι).1 (norm_pos_iff.1 (hu ▸ thetaNorm_pos G u))

end MainClauses.AnabelianReciprocity.ProP.Seeds.Slow
