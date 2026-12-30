import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.DivisionByPrime

namespace AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PB p h)

theorem fr_div_prod {n : ℕ} {π : TT D.K (D.ρ n)} (hπ : Prime π) {ι : Type} (s : Finset ι) {q : ι → IteratedPowerSeries D.K}
    (hq : ∀ c, T2 (D.r n) (D.ρ n) (q c)) (hu : ∀ c, ∃ t ∈ TT D.K (D.ρ n), PowerSeries.coeff 1 (q c) * t = 1)
    {g : IteratedPowerSeries D.K} (hg : g ∈ frA D n) : ∀ f ∈ frA D n, (∏ c ∈ s, q c) * f = PowerSeries.C (π : PowerSeries D.K) * g →
    ∃ f' ∈ frA D n, f = PowerSeries.C (π : PowerSeries D.K) * f' := by
  classical
  induction s using Finset.induction_on with
  | empty => intro f _ e; exact ⟨g, hg, by simpa using e⟩
  | insert a s ha ih =>
    intro f hf e
    rw [Finset.prod_insert ha, mul_comm (q a), mul_assoc] at e
    obtain ⟨g', hg', e'⟩ := ih _ (mul_mem (fr_T2_A D (hq a)) hf) e
    exact fr_div_A D hπ (hq a) (hu a) hf hg' e'

theorem exists_prime_pow_smul_mem_levelSublattice (n : ℕ) (a : Fin h → ℤ_[p]) : ∃ k : ℕ, D.InLevelSublattice n ((p : ℤ_[p]) ^ k • a) := by
  have h1 : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h1).mul_const ‖D.β a‖).const_mul (D.r n)
  rw [zero_mul, mul_zero] at h2
  obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds (expConvergenceRadius_pos₅ (p := p)))).exists
  exact ⟨k, by rw [PB.InLevelSublattice, (D.β_smul _ _).1, norm_mul, D.norm_embedding_padicInt, norm_pow]; exact hk⟩

theorem bracket_sub_one_tate_and_coeff_one_unit {n : ℕ} {a : Fin h → ℤ_[p]} (ha : D.InLevelSublattice n a) (h0 : a ≠ 0) : T2 (D.r n) (D.ρ n) (D.br a - 1) ∧
    ∃ t ∈ TT D.K (D.ρ n), PowerSeries.coeff 1 (D.br a - 1) * t = 1 := by
  have hr := D.r_pos n
  have hρ := D.ρ_pos n
  obtain ⟨S, hS⟩ := T2_ring (K := D.K) hr hρ
  refine ⟨(hS _).1 (sub_mem ((hS _).2 (D.br_OP_and_ga_eq_one n ha).1.1) (one_mem _)), ?_⟩
  have h1 := (fr_TT_iff hρ _).2 (((T2_slice hr hρ _).1 (D.br_OP_and_ga_eq_one n ((D.Tn_zero_add_neg_act n).2.2.1 a ha)).1.1).1 0)
  have hb : D.β a ≠ 0 := fun e => h0 (D.β_inj (e.trans (fr_β_zero D).symm))
  refine ⟨_, mul_mem (fr_C_TT hρ (D.β a)⁻¹) h1, ?_⟩
  simp only [PB.br, ex, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one, (D.β_neg a).2]
  simp only [pow_one, pow_zero, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_mul,
    one_ne_zero, if_false, sub_zero]
  rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ hb, ← expSeries_add₅, add_neg_cancel, expSeries_zero₅, map_one, one_mul]

theorem fr_prime_of_nonunit {n : ℕ} {d : TT D.K (D.ρ n)} (hd : ¬ IsUnit d) :
    ∃ π : TT D.K (D.ρ n), Prime π ∧ π ∣ d := by
  have := fr_TT_pid D n
  have key : ∀ d : TT D.K (D.ρ n), d ≠ 0 → ¬ IsUnit d → ∃ π : TT D.K (D.ρ n), Prime π ∧ π ∣ d := by
    intro d h0 hd
    obtain ⟨π, h1, h2⟩ := WfDvdMonoid.exists_irreducible_factor hd h0
    exact ⟨π, h1.prime, h2⟩
  by_cases h0 : d = 0
  · obtain ⟨π, h1, -⟩ := key ⟨PowerSeries.X, fr_X_TT (D.ρ_pos n)⟩
      (fun e => PowerSeries.X_ne_zero (congrArg Subtype.val e)) (fun hu => by
        have := (hu.map (TT D.K (D.ρ n)).subtype).map (PowerSeries.constantCoeff (R := D.K))
        simp at this)
    exact ⟨π, h1, h0 ▸ dvd_zero π⟩
  · exact key d h0 hd

theorem fr_ker_mod {O : Type} [CommRing O] {π : O} (hπ : Prime π) {m : ℕ} (g : Matrix (Fin m) (Fin m) O)
    (hd : π ∣ g.det) : ∃ c : Fin m → O, (∃ i, ¬ π ∣ c i) ∧ ∀ k, π ∣ ∑ i, c i * g i k := by
  have hP : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  have h1 : (g.map (Ideal.Quotient.mk (Ideal.span {π}))).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hd
  obtain ⟨v, hv, h2⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h1
  choose c hc using fun i => Ideal.Quotient.mk_surjective (v i)
  refine ⟨c, ?_, fun k => ?_⟩
  · by_contra h3
    push Not at h3
    refine hv (funext fun i => ?_)
    rw [← hc i, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact h3 i
  · rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← Pi.zero_apply k (M := fun _ => O ⧸ Ideal.span {π}), ← h2]
    simp [Matrix.vecMul, dotProduct, hc]

end
end AbsoluteGrothendieck.ConstantClassPlane.Free
