import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.DerivationConstants.AutomorphismCommutation

noncomputable section
namespace AbsoluteGrothendieck.W80.Ker
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

theorem embeddings_near_isometry_agree {A B : Type} [NormedField A] [NormedField B] [IsUltrametricDist B] [CharZero B]
    (K L : Subfield A) (o : A)
    (F : Polynomial A) (hL : GaussFieldAbelConverse.GenOver K L o F) (ho : ‖o‖ ≤ 1) (φ : A →+* B) (hn : ∀ a, ‖φ a‖ = ‖a‖)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (h2 : ε < ‖F.derivative.eval o‖) (j1 j2 : L →+* B)
    (e1 : ∀ a : L, ‖j1 a - φ a‖ ≤ ε * ‖(a : A)‖) (e2 : ∀ a : L, ‖j2 a - φ a‖ ≤ ε * ‖(a : A)‖)
    (hK : ∀ a : L, (a : A) ∈ K → j2 a = j1 a) (a : L) : j2 a = j1 a := by
  have n1 : ∀ a : L, ‖j1 a‖ = ‖(a : A)‖ := fun a => by
    rw [← hn]; exact norm_eq_of_norm_sub_le_mul_lt_one h1 (by rw [hn]; exact e1 a)
  have n2 : ∀ a : L, ‖j2 a‖ = ‖(a : A)‖ := fun a => by
    rw [← hn]; exact norm_eq_of_norm_sub_le_mul_lt_one h1 (by rw [hn]; exact e2 a)
  have hle : ∀ a ∈ K, a ∈ L := fun a ha => hL.2.2.2.2 ▸ Subfield.subset_closure (Or.inl ha)
  let x : L := ⟨o, hL.2.2.2.2 ▸ Subfield.subset_closure (Or.inr rfl)⟩
  let c : ℕ → L := fun n => ⟨F.coeff n, hle _ (hL.2.1 n).1⟩
  have hs : ∑ n ∈ F.support, c n * x ^ n = 0 := by
    apply Subtype.ext
    push_cast
    have := hL.2.2.1
    rwa [Polynomial.eval_eq_sum] at this
  have hd : ((∑ n ∈ F.support, c n * n * x ^ (n - 1) : L) : A) = F.derivative.eval o := by
    push_cast
    rw [Polynomial.derivative_eval]
    rfl
  have hx : j2 x = j1 x := by
    refine root_eq_of_norm_sub_lt_norm_derivative (fun n => j1 (c n)) F.support (fun n => by rw [n1]; exact (hL.2.1 n).2)
      (by rw [n1]; exact ho) (by rw [n2]; exact ho) ?_ ?_ ?_
    · simpa only [map_sum, map_mul, map_pow, map_zero] using congrArg j1 hs
    · have := congrArg j2 hs
      simp only [map_sum, map_mul, map_pow, map_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun n _ => by rw [hK (c n) (hL.2.1 n).1]
    · have h3 := n1 (∑ n ∈ F.support, c n * n * x ^ (n - 1))
      rw [hd] at h3
      simp only [map_sum, map_mul, map_pow, map_natCast] at h3
      rw [h3, ← sub_sub_sub_cancel_right _ _ (φ x)]
      exact ((ultrametric_norm_sub_le₃ (e2 x) (e1 x)).trans (mul_le_of_le_one_right h0 ho)).trans_lt h2
  have hc : Subfield.closure ((K : Set A) ∪ {o}) ≤ (RingHom.eqLocusField j2 j1).map L.subtype := by
    refine Subfield.closure_le.2 ?_
    rintro y (hy | rfl)
    · exact ⟨⟨y, hle y hy⟩, hK _ hy, rfl⟩
    · exact ⟨x, hx, rfl⟩
  obtain ⟨b, hb, hab⟩ := hc (by rw [← hL.2.2.2.2]; exact a.2 : (a : A) ∈ Subfield.closure ((K : Set A) ∪ {o}))
  rwa [← Subtype.ext (show (b : A) = a from hab)]

theorem exists_eps_lt_prime_rpow_neg_three_mul (p n : ℕ) [Fact p.Prime] : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∀ d : ℕ, d ≤ n → ε < (p : ℝ) ^ (-(3 * ((d : ℝ) - 1))) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  refine ⟨(p : ℝ) ^ (-(3 * ((n : ℝ) + 1))), by positivity,
    Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith), fun d hd => ?_⟩
  have : (d : ℝ) ≤ n := by exact_mod_cast hd
  exact Real.rpow_lt_rpow_of_exponent_lt hp (by linarith)

theorem natDegree_le_of_genOver_closure {A : Type} [NormedField A] (K : Subfield A) (a o : A) (Q F : Polynomial A) (h0 : Q ≠ 0)
    (hK : ∀ n, Q.coeff n ∈ K) (ha : Q.eval a = 0)
    (hL : GaussFieldAbelConverse.GenOver K (Subfield.closure ((K : Set A) ∪ {a})) o F) : F.natDegree ≤ Q.natDegree := by
  obtain ⟨hi, hd⟩ := isIntegral_and_minpoly_natDegree_le_of_mem_closure K a Q h0 hK ha (f := o) (hL.2.2.2.2 ▸ Subfield.subset_closure (Or.inr rfl))
  have := hL.2.2.2.1 ((minpoly K o).map (algebraMap K A))
    ((Polynomial.map_ne_zero_iff (algebraMap K A).injective).2 (minpoly.ne_zero hi))
    (fun n => by rw [Polynomial.coeff_map]; exact ((minpoly K o).coeff n).2)
    (by rw [Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval])
  rw [Polynomial.natDegree_map] at this
  exact this.trans hd

end AbsoluteGrothendieck.W80.Ker
end
