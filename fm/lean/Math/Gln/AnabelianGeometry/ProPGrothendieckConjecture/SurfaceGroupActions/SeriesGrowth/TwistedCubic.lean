import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.DominantCoefficient

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open PowerSeries Filter
section
variable {p : ℕ} {h : ℕ} {C : Type} [NormedField C] [Algebra Ab C]

theorem weighted_character_sum_eq_zero (hp : p.Prime) (m : ℕ) (a : Ix h → ℕ) (i j : Ix h) (hij : j ≠ i) (g : Ab → C) (hi : ¬ p ^ m ∣ a i) :
    ∑ ζ ∈ (torsion_tuples_finite (h := h) hp m).toFinset, monomialCharacter C a ζ * g (ζ j) = 0 := by
  classical
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  obtain ⟨μ, hμ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ab (p ^ m)
  set η : Ix h → Ab := Function.update 1 i μ with hη
  have hηT : η ∈ PrimePowerTorsionTuples p m := fun j => by
    by_cases hj : j = i
    · subst hj; simpa [hη] using hμ.pow_eq_one
    · simp [hη, hj]
  have hc : monomialCharacter C a η = algebraMap Ab C (μ ^ a i) := by
    unfold monomialCharacter
    rw [Finset.prod_eq_single i]
    · simp [hη]
    · intro j _ hj; simp [hη, hj]
    · simp
  have hne : monomialCharacter C a η ≠ 1 := by
    rw [hc, ← map_one (algebraMap Ab C)]
    exact fun e => hi ((hμ.pow_eq_one_iff_dvd _).1 ((algebraMap Ab C).injective e))
  have hinv : η⁻¹ * η = 1 := by funext j; simp [torsion_tuple_apply_ne_zero hp hηT j]
  have hj : η j = 1 := by simp [hη, hij]
  have key : ∑ ζ ∈ (torsion_tuples_finite (h := h) hp m).toFinset, monomialCharacter C a (η * ζ) * g (ζ j) =
      ∑ ζ ∈ (torsion_tuples_finite (h := h) hp m).toFinset, monomialCharacter C a ζ * g (ζ j) := by
    refine Finset.sum_nbij' (η * ·) (η⁻¹ * ·) ?_ ?_ ?_ ?_ ?_
    · intro ζ hζ; simpa using torsion_tuple_mul_mem hηT (by simpa using hζ)
    · intro ζ hζ; simpa using torsion_tuple_mul_mem (torsion_tuple_inv_mem hηT) (by simpa using hζ)
    · intro ζ _; rw [← mul_assoc, hinv, one_mul]
    · intro ζ _; rw [← mul_assoc, mul_comm η, hinv, one_mul]
    · intro ζ _; simp [hj]
  simp only [monomialCharacter_mul, mul_assoc, ← Finset.mul_sum] at key
  by_contra h0
  exact hne (mul_right_cancel₀ h0 (key.trans (one_mul _).symm))

variable [CharZero C] [IsUltrametricDist C]

theorem bounded_tr_single_smul_one (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) (n : ℕ) (i j : Ix h) (hij : j ≠ i) (g : Ab → C)
    (hg : ∀ x, ‖g x‖ ≤ 1) (a : Ix h → ℕ) :
    Bd (p ^ n) 1 (tr p (Pi.single i (1 : C)) n a fun ζ => g (ζ j) • (1 : C⟦X⟧)) := by
  classical
  rw [tr_eq_expSeries_mul_sum hp]
  simp only [smul_smul, ← Finset.sum_smul]
  by_cases hi : p ^ (n + 2) ∣ a i
  · obtain ⟨b, hb⟩ := hi
    have h1 : ∑ l, (a l : C) * (Pi.single i (1 : C) : Ix h → C) l = (p : C) ^ (n + 2) * b := by
      rw [Finset.sum_eq_single i]
      · simp [hb]
      · intro l _ hl; simp [hl]
      · simp
    rw [h1]
    refine bd_one_mul (by positivity) (bd_ex_q hp hn n (IsUltrametricDist.norm_natCast_le_one C b))
      (bd_smul_le ?_ series_bounded_one)
    have := norm_sum_mul_le_ultrametric (torsion_tuples_finite (h := h) hp (n + 2)).toFinset (fun ζ => monomialCharacter C a ζ * g (ζ j)) (w := 1) (M := 1)
      zero_le_one zero_le_one fun ζ hζ => by
        rw [mul_one, norm_mul, norm_monomialCharacter hp a (m := n + 2) (by simpa using hζ), one_mul]
        exact hg _
    rwa [mul_one] at this
  · rw [weighted_character_sum_eq_zero hp _ a i j hij g hi, zero_smul, mul_zero]
    exact series_bounded_zero zero_le_one

theorem bounded_tr_C_mul_dd_mul (hp : p.Prime) (α : Ix h → C) (n : ℕ) (i : Ix h) (c : C) (hc : ‖c‖ ≤ 1) (G : (Ix h → Ab) → C⟦X⟧)
    (H : ∀ a, Bd (p ^ n) 1 (tr p α n a G)) (a : Ix h → ℕ) :
    Bd (p ^ n) 1 (tr p α n a fun ζ => PowerSeries.C c * dd α ζ i * G ζ) := by
  rw [tr_eq_mul_tr_of_eq_mul hp α n a (PowerSeries.C c) (G := (fun ζ => (dd α ζ i + 1) * G ζ) - G)
    (fun ζ _ => by simp only [Pi.sub_apply]; ring), tr_sub₂ hp, tr_dd_add_one_mul, ← smul_eq_C_mul]
  exact bd_smul_le hc (series_bounded_sub (by positivity) (H _) (H _))

theorem bounded_tr_dd_sub_pow_mul (hp : p.Prime) (α y : Ix h → C) (hy : ∀ i, ‖y i‖ ≤ 1) (n : ℕ) (i j : Ix h) (G : (Ix h → Ab) → C⟦X⟧)
    (H : ∀ a, Bd (p ^ n) 1 (tr p α n a G)) (k : ℕ) : ∀ a,
    Bd (p ^ n) 1 (tr p α n a fun ζ => (PowerSeries.C (y j) * dd α ζ i - PowerSeries.C (y i) * dd α ζ j) ^ k * G ζ) := by
  induction k with
  | zero => simpa using H
  | succ k ih =>
    intro a
    have h1 := series_bounded_sub (by positivity) (bounded_tr_C_mul_dd_mul hp α n i _ (hy j) _ ih a) (bounded_tr_C_mul_dd_mul hp α n j _ (hy i) _ ih a)
    rw [← tr_sub₂ hp] at h1
    convert h1 using 2
    funext ζ
    simp only [Pi.sub_apply]
    ring

theorem db_of_prime_of_norm_eq_inv (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) :
    HasDoubleZeroRow (h := 2) p (Pi.single (.inl 0) (1 : C)) (Pi.single (.inl 1) 1) (fun _ => ⊥) 1 := by
  classical
  set α : Ix 2 → C := Pi.single (.inl 0) 1 with hα
  set y : Ix 2 → C := Pi.single (.inl 1) 1 with hy
  refine ⟨fun i j ζ => (PowerSeries.C (y j) * dd α ζ i - PowerSeries.C (y i) * dd α ζ j) *
    (if ζ (.inr 1) = 1 then 1 else 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j n a k
    have hy1 : ∀ i, ‖y i‖ ≤ 1 := fun i => by
      rw [hy, Pi.single_apply]; split_ifs <;> simp
    have h1 := bounded_tr_dd_sub_pow_mul hp α y hy1 n i j _ (bounded_tr_single_smul_one hp hn n (.inl 0) (.inr 1) (by simp)
      (fun x => (if x = 1 then 1 else 0 : C) ^ k) (fun x => by
        rw [norm_pow]; refine pow_le_one₀ (norm_nonneg _) ?_; split_ifs <;> simp)) k a
    have h2 : (1 : ℝ) ≤ 1 * (1 * (p : ℝ) ^ ((n : ℝ) * (1 / 3))) ^ k := by
      rw [one_mul, one_mul]
      exact one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast hp.one_le) (by positivity))
    refine series_bounded_mono ?_ (by positivity) le_rfl h2
    convert h1 using 2
    funext ζ
    rw [Pi.pow_apply, mul_pow]
    congr 1
    rw [smul_eq_C_mul, mul_one, map_pow]
    split_ifs <;> simp
  · intro m ζ _ i j
    ring
  · intro m ζ _ i
    by_cases h1 : ζ (.inr 1) = 1
    · have h2 : dd α ζ (.inr 1) = 0 := by simp [dd, h1, hα, expSeries_zero₃]
      simp [sy, h1, Fin.sum_univ_two, h2, hy]
      ring
    · simp [sy, h1]
  · intro m ζ _ i v hv
    rw [(Submodule.mem_bot C).1 hv]
    simp [sy]
  · intro i j k
    ring
  · intro i j
    have h0 : ∀ i, coeff 0 (dd α 1 i) = 0 := fun i => by simp [-coeff_zero_eq_constantCoeff, dd, coeff_expSeries₂]
    have h1 : ∀ i, coeff 1 (dd α 1 i) = α i := fun i => by simp [dd, coeff_expSeries₂, coeff_one]
    simp only [Pi.one_apply, if_true, mul_one, map_sub, coeff_C_mul, h0, h1]
    constructor <;> ring
end

def twistedCubic (k : Type) [Field k] : AffineCurveWithVectorField k 2 :=
  ⟨0, ∅, fun _ => 1, Sum.elim (fun i => MvPolynomial.X 0 ^ (i : ℕ)) fun i => MvPolynomial.X 0 ^ (2 + (i : ℕ))⟩

theorem twistedCubic_ok (k : Type) [Field k] [CharZero k] : (twistedCubic k).IsSmoothIrreducibleNotLine := by
  have hon : ∀ z : _ → k, (twistedCubic k).LiesOnAffineCurve z := fun z f hf => absurd hf (Finset.notMem_empty f)
  refine ⟨fun z _ => ⟨rfl, fun h0 => ?_, fun w _ j => ?_⟩, .of_forall fun x => ⟨fun _ => x, hon _, rfl⟩,
    .of_forall fun z _ => ?_, fun f => ?_⟩
  · have := congrFun h0 (.inl 0)
    have h1 : (twistedCubic k).y (.inl 0) = 1 := pow_zero _
    simp [AffineCurveWithVectorField.jt, h1] at this
  · have : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst this
    have h1 : (twistedCubic k).V 0 = 1 := rfl
    simp [h1]
  · refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have h0 := congrFun hg (.inl 0)
    have h1 := congrFun hg (.inl 1)
    have h2 := congrFun hg (.inr 0)
    simp [AffineCurveWithVectorField.jt, twistedCubic, Fin.sum_univ_three, pow_two] at h0 h1 h2
    simp [h0] at h1
    simp [h0, h1] at h2
    intro i
    fin_cases i <;> simp [h0, h1, h2]
  · have key : ∀ z : _ → k, MvPolynomial.eval z f =
        (MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial k)) f).eval (z 0) := fun z => by
      induction f using MvPolynomial.induction_on with
      | C a => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f j hf =>
        have : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        subst this
        simp [hf]
    by_cases hg : (MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial k)) f) = 0
    · exact .inl fun z _ => by rw [key, hg, Polynomial.eval_zero]
    · refine .inr (eventually_cofinite.2 ?_)
      refine ((Polynomial.finite_setOfPred_isRoot hg).preimage (f := fun z : Fin ((twistedCubic k).m + 1) → k => z 0)
        fun a _ b _ e => funext fun j => ?_).subset fun z hz => ?_
      · rw [show j = 0 from Subsingleton.elim (α := Fin 1) _ _]; exact e
      · by_contra hc
        exact hz fun _ e => hc (by rw [key] at e; exact e)

theorem nonzeroRowExamples_holds : NonzeroRowExamples := by
  intro p hp
  have : Algebra.IsAlgebraic ℚ Ab := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra Ab ℂ_[p] := (IsAlgClosed.lift : Ab →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra
  refine ⟨inferInstance, Pi.single (.inl 0) 1, Pi.single (.inl 1) 1, twistedCubic _, fun h => ?_, db_of_prime_of_norm_eq_inv hp.out ?_, twistedCubic_ok _⟩
  · simpa using h (.inl 0) (.inl 1)
  · have := PadicComplex.norm_extends p (p : PadicAlgCl p)
    have h2 := PadicAlgCl.norm_extends p (p : ℚ_[p])
    simp only [map_natCast, Padic.norm_p] at this h2
    rw [← h2, ← this, PadicComplex.coe_natCast]
end ProPGrothendieck.SeriesGrowthTranscendence
