import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeneratorValueStatements

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P
open scoped Classical
theorem X_pow_dvd_of_X_pow_dvd_derivation_add_smul {Ω : Type} [Field Ω] {γ : Ω} (n : γ ≠ 0) {f : PolynomialPowerSeries Ω} {M : ℕ} (h : X ^ M ∣ WeightedDerivative 0 f + γ • f) : X ^ M ∣ f := X_pow_dvd_iff.2 fun j l => by_contra fun o => by
  have e := X_pow_dvd_iff.1 h j l
  rw [map_add, WeightedDerivative, coeff_mk, mul_zero, zero_smul, zero_add, add_eq_zero_iff_eq_neg] at e
  have := Polynomial.degree_derivative_lt o
  rw [e, Polynomial.degree_neg, show coeff j (γ • f) = Polynomial.C γ * coeff j f from Polynomial.smul_eq_C_mul γ, Polynomial.degree_C_mul n] at this
  exact this.false
theorem card_filter_rel_lt {k r : Type} [Field k] [CharZero k] [Fintype r] (R : r → r → Prop) (μ : r → k) (h : ∀ a b, R a b ↔ ∃ i : ℕ, μ a = μ b + (1 + i)) (a : r) :
    (Finset.univ.filter (R a)).card < Fintype.card r ∧ ∀ b, R a b → (Finset.univ.filter (R b)).card < (Finset.univ.filter (R a)).card := by
  have ir : ∀ a, ¬ R a a := fun a o => let ⟨i, e⟩ := (h a a).1 o; i.cast_add_one_ne_zero (R := k) (by linear_combination -e)
  refine ⟨Finset.card_lt_card ⟨Finset.subset_univ _, fun o => ir a (by simpa using o (Finset.mem_univ a))⟩, fun b o => Finset.card_lt_card ⟨fun c m => ?_, fun s => ir b (by simpa using s (show b ∈ _ by simpa using o))⟩⟩
  obtain ⟨i, e⟩ := (h a b).1 o
  obtain ⟨j, f⟩ := (h b c).1 (Finset.mem_filter.1 m).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (h a c).2 ⟨j + 1 + i, by push_cast; linear_combination e + f⟩⟩
theorem residueMapsRaiseWeight_holds : ResidueMapsRaiseWeight := by
  intro k Ω r s _ _ _ _ _ _ μ ν m n u N hm hn h
  have c1 := card_filter_rel_lt (fun a b => ∃ i : ℕ, μ a = μ b + (1 + i)) μ fun _ _ => .rfl
  have c2 := card_filter_rel_lt (fun a b => ∃ i : ℕ, ν b = ν a + (1 + i)) (-ν) fun _ _ => exists_congr fun i => ⟨fun e => by simp only [Pi.neg_apply]; linear_combination e, fun e => by simp only [Pi.neg_apply] at e; linear_combination e⟩
  generalize hρ : (fun a => (Finset.univ.filter fun b => ∃ i : ℕ, μ a = μ b + (1 + i)).card) = ρ
  generalize hσ : (fun a => (Finset.univ.filter fun b => ∃ i : ℕ, ν b = ν a + (1 + i)).card) = σ
  simp only [congrFun hρ, congrFun hσ] at c1 c2
  have key : ∀ d a b M, ρ a + σ b < d → M + d ≤ N + Fintype.card r + Fintype.card s → (¬ ∃ i : ℕ, μ a = ν b + i) → X ^ M ∣ u a b := fun d => by
    induction d with
    | zero => omega
    | succ d ih =>
      intro a b M l1 l2 o
      refine X_pow_dvd_of_X_pow_dvd_derivation_add_smul (γ := algebraMap k Ω (μ a - ν b)) ((map_ne_zero _).2 fun e => o ⟨0, by simpa [sub_eq_zero] using e⟩) ((mul_dvd_mul_iff_left X_ne_zero).1 ?_)
      rw [← pow_succ', ← dvd_sub_left (c := (m * u - u * n) a b)]
      · exact (pow_dvd_pow _ (by omega)).trans (h a b)
      rw [Matrix.sub_apply, mul_apply, mul_apply]
      refine dvd_sub (Finset.dvd_sum fun c _ => ?_) (Finset.dvd_sum fun c _ => ?_)
      · by_cases z : m a c = 0
        · simp [z]
        obtain ⟨i, e⟩ := hm a c z
        have := (c1 a).2 c ⟨i, by rw [e, add_assoc]⟩
        exact (ih c b _ (by omega) (by omega) fun ⟨j, f⟩ => o ⟨j + 1 + i, by push_cast; linear_combination e + f⟩).mul_left _
      · by_cases z : n c b = 0
        · simp [z]
        obtain ⟨i, e⟩ := hn c b z
        have := (c2 b).2 c ⟨i, by rw [e, add_assoc]⟩
        exact (ih a c _ (by omega) (by omega) fun ⟨j, f⟩ => o ⟨j + 1 + i, by push_cast; linear_combination e + f⟩).mul_right _
  intro a b
  have := (c1 a).1
  have := (c2 b).1
  exact or_iff_not_imp_right.2 (key _ a b N (show _ < Fintype.card r + Fintype.card s by omega) (by omega))
end ProPGrothendieck.SO.F
