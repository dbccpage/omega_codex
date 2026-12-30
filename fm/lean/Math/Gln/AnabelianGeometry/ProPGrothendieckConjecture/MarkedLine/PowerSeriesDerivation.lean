import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.CrossRatios
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.GaussPoints

noncomputable section
namespace ProPGrothendieck.MarkedLine
open AbsoluteGrothendieck AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.CrossedProductTowers PowerSeries Filter
variable {p : ℕ} [Fact p.Prime] (G : L0.GaussField₂ p 1)
theorem norm_coeff_le_norm_sum_range (c : ℕ → G.C') (N n) (h : n < N) : ‖(c n).1‖ ≤ ‖∑ i ∈ Finset.range N, (c i).1 * G.θ 0 ^ i‖ := by
  classical
  have := G.gauss (∑ i ∈ Finset.range N, MvPolynomial.monomial (Finsupp.single 0 i) (c i))
  simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, pow_zero, Finsupp.prod_single_index, Subfield.coe_subtype] at this
  have e : (∑ i ∈ Finset.range N, MvPolynomial.monomial (Finsupp.single (0 : Fin 1) i) (c i)).coeff (Finsupp.single 0 n) = c n := by
    simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, (Finsupp.single_injective _).eq_iff, h]
  obtain z | z := eq_or_ne (c n) 0
  · simp [z]
  rw [this, ← e] at *
  exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun m => ‖((MvPolynomial.coeff m _ : G.C') : G.CC)‖₊) (MvPolynomial.mem_support_iff.2 z))
theorem norm_theta_zero_le_one : ‖G.θ 0‖ ≤ 1 := by
  have := G.gauss (MvPolynomial.X 0)
  rw [MvPolynomial.eval₂_X] at this
  simp [this, mvPolynomialGaussNorm, MvPolynomial.support_X]
theorem exists_hom_logDerivation_comm_derivative {O : Type} [CommRing O] (j : O →+* G.CC) (h1 : ∀ a, j a ∈ G.C') (h2 : ∀ a, ‖j a‖ ≤ 1) : ∃ Φ : O⟦X⟧ →+* G.CC, (∀ a, Φ a ∈ G.FF) ∧ (∀ a, Φ (C a) = j a) ∧
    (∀ (I : Type) [Fintype I] (α : I → G.CC) (w : I → O⟦X⟧), (∀ i, α i ∈ G.C') → ∑ i, α i * Φ (w i) = 0 → ∀ n, ∑ i, α i * j (coeff n (w i)) = 0) ∧
    ∀ (hL : GaussFieldAbelConverse.GenOver G.FF G.FF 0 Polynomial.X) (D : Fin 1 → _), isLogDerivations (G.ext hL) D → D 0 (Φ X) ≠ 0 ∧ ∀ a, D 0 (Φ a) = Φ (PowerSeries.derivative (R := O) a) * D 0 (Φ X) := by
  have hq : p.Prime := Fact.out
  have p0 : (p : G.CC) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
  obtain ⟨y, hy⟩ : ∃ y, y = p * G.θ 0 := ⟨_, rfl⟩
  have y1 : ‖y‖ < 1 := by
    rw [hy, norm_mul, G.norm_p]
    exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)) (norm_theta_zero_le_one G)
  have yF : y ∈ G.FF := hy ▸ mul_mem (natCast_mem _ _) (GA.theta_mem_gaussField₄ G 0)
  have le : ∀ (a : O⟦X⟧) n, ‖j (coeff n a) * y ^ n‖ ≤ ‖y‖ ^ n := fun a n => by
    rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) (h2 _)
  have sm := fun a => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (le a) (summable_geometric_of_lt_one (norm_nonneg _) y1)
  have hC : ∀ a, ∑' n, j (coeff n (C a)) * y ^ n = j a := fun a => by rw [tsum_eq_single 0 fun n o => by simp [coeff_C, o]]; simp
  let Φ : O⟦X⟧ →+* G.CC :=
    { toFun a := ∑' n, j (coeff n a) * y ^ n
      map_one' := by simp
      map_zero' := by simp
      map_add' a b := by simp only [map_add, add_mul]; exact (sm a).of_norm.tsum_add (sm b).of_norm
      map_mul' a b := by
        rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (sm a) (sm b)]
        refine tsum_congr fun n => ?_
        rw [coeff_mul, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k o => by rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 o, map_mul]; ring }
  have hs : ∀ a, HasSum (fun n => j (coeff n a) * y ^ n) (Φ a) := fun a => (sm a).of_norm.hasSum
  have hX : Φ X = y := (tsum_eq_single 1 fun n o => by simp [coeff_X, o]).trans (by simp)
  have hF : ∀ a, Φ a ∈ G.FF := fun a => (show IsClosed (G.FF : Set G.CC) from G.FF_eq ▸ isClosed_closure).mem_of_tendsto (hs a)
    (.of_forall fun s => sum_mem fun n _ => mul_mem (GA.mem_gaussField_of_mem_constants G (h1 _)) (pow_mem yF _))
  have hn : ∀ a, ‖Φ a‖ ≤ 1 := fun a => IsUltrametricDist.norm_tsum_le_of_forall_le fun n => (le a n).trans (pow_le_one₀ (norm_nonneg _) y1.le)
  replace hC : ∀ a, Φ (C a) = j a := hC
  clear_value Φ
  refine ⟨Φ, hF, hC, fun I _ α w a e n => ?_, fun hL D hD => ?_⟩
  · have t := (hasSum_sum (s := Finset.univ) fun i _ => (hs (w i)).mul_left (α i)).tendsto_sum_nat.norm
    rw [e, norm_zero] at t
    have := ge_of_tendsto t ((eventually_gt_atTop n).mono fun N o => (norm_coeff_le_norm_sum_range G (fun n => ⟨(∑ i, α i * j (coeff n (w i))) * p ^ n,
      mul_mem (sum_mem fun i _ => mul_mem (a i) (h1 _)) (pow_mem (natCast_mem _ _) _)⟩) N n o).trans_eq (by simp only [hy, mul_pow, Finset.sum_mul, mul_assoc]))
    simpa [p0] using norm_le_zero_iff.1 this
  obtain ⟨-, d1, d2, d3, d4, B, d5⟩ := hD (0 : Fin 1)
  have dy : D 0 y = y := by
    rw [hy, d2 _ (natCast_mem _ _) _ (GA.theta_mem_gaussField₄ G 0), d3 _ (natCast_mem _ _), show D 0 (G.θ 0) = G.θ 0 from d4 (0 : Fin 1)]; simp
  rw [hX, dy]
  refine ⟨hy ▸ mul_ne_zero p0 fun o => GA.theta_not_mem_constants G 0 (o ▸ zero_mem _), fun a => ?_⟩
  have : ∀ N a, ‖D 0 (Φ a) - Φ (PowerSeries.derivative (R := O) a) * y‖ ≤ ‖y‖ ^ N * (B + 1) := Nat.rec (fun a => by
    simpa using (norm_sub_le ..).trans (add_le_add (d5 _ (hF a) (hn a)) ((norm_mul_le ..).trans (mul_le_one₀ (hn _) (norm_nonneg _) y1.le)))) fun N o a => by
      obtain ⟨b, c, rfl⟩ : ∃ b c, a = X * b + C c := ⟨_, _, eq_X_mul_shift_add_const a⟩
      rw [pow_succ', mul_assoc, show _ - _ = y * (D 0 (Φ b) - Φ (PowerSeries.derivative (R := O) b) * y) by
        rw [map_add, d1 _ (hF _) _ (hF _), hC, d3 _ (h1 _), map_mul, d2 _ (hF _) _ (hF _), hX, dy]; simp [hX]; ring, norm_mul]
      exact mul_le_mul_of_nonneg_left (o b) (norm_nonneg _)
  simpa [sub_eq_zero] using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) y1).mul_const (B + 1)) fun N => this N a
end ProPGrothendieck.MarkedLine
