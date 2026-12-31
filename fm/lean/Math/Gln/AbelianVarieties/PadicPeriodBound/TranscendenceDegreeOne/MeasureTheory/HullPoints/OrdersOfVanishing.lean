import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.JetOrder
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.PolynomialLength

open MvPolynomial Fintype
noncomputable section
namespace TranscendenceDegreeOne.E.TS
open MumfordTateTateForms.LU MumfordTateTateForms.LG
variable {V P S O K ν : Type} [CommRing S] [CommRing O] [CommRing K]
def tay (w : V → S) : MvPolynomial V ℤ →+* MvPolynomial V S := (map (aeval (R := ℤ) w).toRingHom).comp
  (aeval (R := ℤ) fun u => (C (X u) + X u : MvPolynomial V (MvPolynomial V ℤ))).toRingHom
theorem van_iff {w : V → S} {i g} : Van w i g ↔ g ∈ (jetOrderIdeal V S i).comap (tay w) := forall₂_congr fun α _ => by
  rw [tay, RingHom.comp_apply, coeff_map]; rfl
theorem van_dot {σ : Type} [Fintype σ] {w : V → S} {i} {g : σ → MvPolynomial V ℤ} (h : ∀ p, Van w i (g p)) (R) : Van w i (g ⬝ᵥ R) :=
  van_iff.2 (Ideal.sum_mem _ fun p _ => Ideal.mul_mem_right _ _ (van_iff.1 (h p)))
abbrev ev (θ : S) : MvPolynomial (Option P) ℤ →ₐ[ℤ] MvPolynomial P S := aeval (·.elim (C θ) X)
theorem map_ev (f : S →+* K) (θ : S) (F : MvPolynomial (Option P) ℤ) : map f (ev θ F) = ev (f θ) F := by
  rw [ev, map_aeval, aeval_eq_eval₂Hom]
  congr 2
  · exact Subsingleton.elim _ _
  · funext o; cases o <;> simp
theorem ev_mon [Fintype P] (θ : S) (m : Option P →₀ ℕ) (a : ℤ) : ev θ (monomial m a) = monomial m.some (a * θ ^ m none) := by
  rw [ev, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_option, monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  simp [mul_assoc]
theorem ev_bd [Fintype P] (θ : S) {s F} (h : Low s F) : (ev (P := P) θ F).totalDegree ≤ s ∧ ∀ μ (φ : S →+* ℂ) (H : ℕ), ‖φ θ‖ ≤ Real.exp H →
    ‖φ ((ev θ F).coeff μ)‖ ≤ Real.exp ((card P + 2 + H) * s) := by
  classical
  have d : ∀ m ∈ F.support, m none + ∑ p, m (some p) ≤ s := fun m a => by
    have := (le_totalDegree a).trans h.1
    rwa [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option] at this
  have e : ev θ F = ∑ m ∈ F.support, monomial m.some (F.coeff m * θ ^ m none) := by
    conv_lhs => rw [F.as_sum, map_sum]
    simp only [ev_mon]
  rw [e]
  refine ⟨totalDegree_finsetSum_le fun m a => (totalDegree_monomial_le _ _).trans ?_, fun μ φ H b => ?_⟩
  · rw [Finsupp.sum_fintype _ _ (by simp)]; exact le_trans (Nat.le_add_left _ _) (d m a)
  have n : (mvPolynomialLength F : ℝ) ≤ Real.exp ((card P + 2) * s) := calc
    _ ≤ (2 : ℝ) ^ (s * (card P + 2)) := by exact_mod_cast (mvPolynomialLength_le_two_pow_of_low s F h).trans_eq (by simp)
    _ ≤ Real.exp 1 ^ (s * (card P + 2)) := by gcongr; linarith [Real.add_one_le_exp 1]
    _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [coeff_sum, map_sum, add_mul, Real.exp_add]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right n (Real.exp_pos _).le))
  rw [mvPolynomialLength, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun m a => ?_
  rw [coeff_monomial]
  split_ifs
  · rw [map_mul, map_pow, norm_mul, norm_pow, map_intCast, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs, mul_comm (H : ℝ), Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) b _).trans
      (pow_le_pow_right₀ (Real.one_le_exp H.cast_nonneg) (le_trans (Nat.le_add_right _ _) (d m a)))) (abs_nonneg _)
  · rw [map_zero, norm_zero]; positivity
theorem root_bd {f : Polynomial ℤ} (m : f.Monic) : ∃ H : ℕ, ∀ z : ℂ, f.aeval z = 0 → ‖z‖ ≤ Real.exp H := by
  obtain ⟨C, h⟩ := ((f.rootSet_finite ℂ).image norm).bddAbove
  exact ⟨⌈C⌉₊, fun z e => (h ⟨z, Polynomial.mem_rootSet.2 ⟨m.ne_zero, e⟩, rfl⟩).trans ((Nat.le_ceil C).trans (by linarith [Real.add_one_le_exp (⌈C⌉₊ : ℝ)]))⟩
theorem ev_int [Fintype ν] [DecidableEq ν] (f : O →+* K) (ψ : MvPolynomial P K →ₐ[K] Matrix ν ν K) (h : ∀ p, ∃ t : Matrix ν ν O, t.map f = ψ (X p)) (θ : O)
    (F : MvPolynomial (Option P) ℤ) : ∃ t : Matrix ν ν O, t.map f = ψ (ev (f θ) F) := by
  change ψ (ev (f θ) F) ∈ (f.mapMatrix (m := ν)).range
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => rw [map_add, map_add]; exact add_mem a b
  | mul_X p o a =>
    rw [map_mul, map_mul, ev, aeval_X]
    refine mul_mem a ?_
    cases o
    · exact ⟨Matrix.scalar _ θ, by simp [Matrix.algebraMap_eq_diagonal]⟩
    · exact h _

end TranscendenceDegreeOne.E.TS
