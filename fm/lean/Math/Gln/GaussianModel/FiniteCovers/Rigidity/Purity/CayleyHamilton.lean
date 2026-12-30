import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.SixExponentials
import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.PowerSums

namespace FiniteCoverTheory.Rigid.Purity
open GaussianFoundations.SlidingFunctions.Traces GaussianFoundations.Motives.Classic Filter Topology Polynomial Real
open scoped ComplexConjugate
variable {α : ℂ}

theorem exists_relation {s : Multiset ℂ} {F : Subfield ℂ} (f : ∀ k, (s.map (· ^ k)).sum ∈ F) (i : ∀ α ∈ s, IsIntegral ℤ α) {σ : ℂ →+* ℂ} {b η : ℝ}
    (b₀ : 0 < b) (l : ∀ α ∈ s, ‖σ α‖ < b) (p : 0 < η) {N} (n : s.card = N) : ∃ (r : ℕ) (g : Fin N → ℂ),
    (∀ l, g l ∈ F ∧ IsIntegral ℤ (g l) ∧ ‖σ (g l)‖ ≤ η * b ^ (r * (N - l))) ∧ (s.map (X - C ·)).prod ∣ X ^ (r * N) - ∑ l, g l • X ^ (r * l) := by
  obtain ⟨δ, d, one, small⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ η / 2 ^ N := ⟨min 1 (η / 2 ^ N), by positivity, by simp⟩
  obtain ⟨r, l⟩ : ∃ r : ℕ, ∀ α ∈ s, (‖σ α‖ / b) ^ r ≤ δ := (s.finite_toSet.eventually_all.2 fun α m =>
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one b₀).2 (l α m))).eventually_le_const d).exists
  let Q := ((s.map (· ^ r)).map (X - C ·)).prod
  have m : Q.Monic := monic_multisetProd_X_sub_C _
  have e : Q.roots = _ := roots_multiset_prod_X_sub_C _
  have deg : Q.natDegree = N := by rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, n]
  refine ⟨r, fun l => -Q.coeff l, fun k => ⟨neg_mem (coeff_mem (F := F.toSubring) m (esymm_mem fun k => ?_) _), .neg ?_, ?_⟩, ?_⟩
  · simpa [e, pow_mul] using f (r * k)
  · refine coeff_mem (F := (integralClosure ℤ ℂ).toSubring) m (fun k => multiset_sum_mem _ (Multiset.forall_mem_map_iff.2 fun t h =>
      multiset_prod_mem _ fun x j => ?_)) _
    obtain ⟨α, m, rfl⟩ := Multiset.mem_map.1 (e ▸ Multiset.mem_of_le (Multiset.mem_powersetCard.1 h).1 j)
    exact (i α m).pow r
  · rw [map_neg, norm_neg, ← coeff_map]
    refine (coeff_le_of_roots_le (B := δ * b ^ r) _ m (IsAlgClosed.splits _) ?_).trans ?_
    · simpa [(IsAlgClosed.splits Q).roots_map, e, div_pow, div_le_iff₀ (pow_pos b₀ r)] using l
    · rw [deg, mul_pow, ← pow_mul, mul_right_comm]
      gcongr
      grw [pow_le_of_le_one d.le one (by omega), Nat.choose_le_two_pow, small]
      simp
  · convert Multiset.prod_dvd_prod_of_dvd (S := s) _ _ fun α _ => sub_dvd_pow_sub_pow X (C α) r
    trans Q.comp (X ^ r)
    · conv_rhs => rw [m.as_sum, deg, Finset.sum_range]
      simp [pow_mul, smul_eq_C_mul]
    · simp [Q, multiset_prod_comp]

theorem exists_rat {β : ℝ} (h : ∀ᶠ p : Nat.Primes in cofinite, ∃ α : ℂ, IsIntegral ℤ α ∧ ‖α‖ = exp (β * log p)) : ∃ q : ℚ, q = β := by_contra fun ne => by
  let p := Fin.valEmbedding (n := 3) |>.trans (Set.Infinite.natEmbedding _ (frequently_cofinite_iff_infinite.1 h.frequently))
  refine six_exponentials (x := ![1, β]) (.restrict_scalars' ℕ (K := ℚ) ((LinearIndependent.pair_iff' one_ne_zero).2 fun q e => ne ⟨q, ?_⟩))
    (independent_log (p := fun a => (p a).1.1) (fun _ _ e => p.injective (Subtype.ext (Subtype.ext e))) fun a => (p a).1.2)
    (Fin.forall_fin_two.2 ⟨fun a => ?_, fun a => ?_⟩)
  · simpa [Rat.smul_def] using congrArg Complex.re e
  · simpa [Complex.exp_log, (p a).1.2.ne_zero] using isAlgebraic_natCast (R := ℚ) (A := ℂ) (p a).1.1
  · obtain ⟨α, i, e⟩ := (p a).2
    have : IsIntegral ℤ (‖α‖ : ℂ) := .of_pow two_pos (Complex.mul_conj' α ▸ i.mul (i.map (starRingEnd ℂ).toIntAlgHom))
    simpa [e] using (this.tower_top (A := ℚ)).isAlgebraic

def Balanced (α : ℂ) : Prop := ∀ τ : ℂ →+* ℂ, ‖τ α‖ * ‖τ (conj α)‖ = ‖α‖ ^ 2

theorem balanced {q : ℚ} {p : Nat.Primes} (e : ‖α‖ = exp (q * log p)) : Balanced α := fun τ => by
  have : ‖α‖ ^ q.den = (p : ℝ) ^ q.num := by
    rw [e, ← exp_nat_mul, ← rpow_intCast, rpow_def_of_pos (mod_cast p.2.pos), ← mul_assoc, mul_comm]
    congr 2
    exact_mod_cast q.den_mul_eq_num
  rw [← norm_mul, ← map_mul, Complex.mul_conj', map_pow, norm_pow]
  congr 1
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) q.den_ne_zero, ← norm_pow, ← map_pow, ← Complex.ofReal_pow, this]
  simp

theorem Balanced.le (h : Balanced α) {σ : ℂ ≃+* ℂ} (k : Balanced (σ α)) (b : BddAbove (Set.range fun τ : ℂ →+* ℂ => ‖τ α‖)) : ‖σ α‖ ≤ ‖α‖ := by
  rcases eq_or_ne α 0 with rfl | n
  · simp
  refine le_of_sq_le_sq (le_of_mul_le_mul_left ?_ ((norm_pos_iff.2 n).trans_le (le_ciSup b (.id ℂ)))) (norm_nonneg _)
  rw [Real.iSup_mul_of_nonneg (sq_nonneg _)]
  refine ciSup_le fun τ => ?_
  let ρ := (τ.comp conj).comp σ.symm.toRingHom
  calc _ = ‖(ρ.comp conj).comp σ.toRingHom α‖ * ‖α‖ ^ 2 := by rw [← k ρ, ← h τ]; simp [ρ]; ring
    _ ≤ _ := by gcongr; exact le_ciSup b _

theorem Balanced.eq (h : Balanced α) (l : ∀ τ : ℂ →+* ℂ, ‖τ α‖ ≤ ‖α‖) (τ : ℂ →+* ℂ) : ‖τ α‖ = ‖α‖ := (l τ).eq_of_not_lt fun n => by
  have : ‖τ (conj α)‖ ≤ _ := l (τ.comp conj)
  nlinarith [h τ, norm_nonneg (τ α)]

theorem map_mem_aroots (i : IsIntegral ℤ α) (σ : ℂ →+* ℂ) : σ α ∈ (minpoly ℚ α).aroots ℂ :=
  mem_aroots.2 ⟨minpoly.ne_zero i.tower_top, minpoly.aeval_algHom _ σ.toRatAlgHom α⟩

theorem norm_map_sum_le {s : Multiset ℂ} {σ : ℂ →+* ℂ} {B : ℝ} (h : ∀ α ∈ s, ‖σ α‖ ≤ B) : ‖σ s.sum‖ ≤ s.card * B := by
  rw [map_multiset_sum]
  exact (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ B (by simpa using h)).trans (by simp))

end FiniteCoverTheory.Rigid.Purity
