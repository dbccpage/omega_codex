import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part11

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter IntermediateField ProPGrothendieck.CurveTowers Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
theorem f2_nrm {F : Type} [Field F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) {p : ℕ} (hj : ∀ j : ℕ, 0 < j → j < p → v (j : F) = 1) (x : Fin p → F) {θ δ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (δ0 : 0 ≤ δ)
    (hx : ∀ i, v (x i) ≤ θ) (ht : ∀ b : ℕ, 0 < b → v (∑ i, x i ^ b) ≤ δ * θ) : v (∏ i, (1 + x i) - 1) ≤ max (δ * θ) (θ ^ p) := by
  classical
  let E : ℕ → F := fun j => ∑ t ∈ Finset.powersetCard j Finset.univ, ∏ i ∈ t, x i
  have eE : ∀ j, MvPolynomial.aeval x (MvPolynomial.esymm (Fin p) F j) = E j := fun j => by simp [MvPolynomial.esymm, E]
  have eP : ∀ b, MvPolynomial.aeval x (MvPolynomial.psum (Fin p) F b) = ∑ i, x i ^ b := fun b => by simp [MvPolynomial.psum]
  have pr : ∀ t : Finset (Fin p), v (∏ i ∈ t, x i) ≤ θ ^ t.card := fun t => by
    rw [map_prod, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => hx i
  have E1 : ∀ j, v (E j) ≤ 1 := fun j => CurveTowers.F.st_sum hv _ _ zero_le_one fun t _ => (pr t).trans (pow_le_one₀ θ0 θ1)
  have m1 : ∀ n : ℕ, v ((-1) ^ n) = 1 := fun n => by rw [map_pow, v.map_neg, map_one, one_pow]
  have mid : ∀ j, 0 < j → j < p → v (E j) ≤ δ * θ := fun j j0 jp => by
    have N := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum (Fin p) F j)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, eE, eP] at N
    have N' := congrArg v N
    rw [map_mul, hj j j0 jp, one_mul, map_mul, m1, one_mul] at N'
    rw [N']
    refine CurveTowers.F.st_sum hv _ _ (mul_nonneg δ0 θ0) fun a ha => ?_
    rw [map_mul, map_mul, m1, one_mul]
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    have a2 : 0 < a.2 := by have := Finset.HasAntidiagonal.mem_antidiagonal.1 h1; omega
    exact (mul_le_mul (E1 _) (ht _ a2) (v.nonneg _) zero_le_one).trans (one_mul _).le
  have e0 : E 0 = 1 := by simp [E]
  rw [Finset.prod_one_add, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin, Finset.sum_range_succ', show (∑ t ∈ Finset.powersetCard 0 Finset.univ, ∏ i ∈ t, x i) = 1 from e0, add_sub_cancel_right]
  refine CurveTowers.F.st_sum hv _ _ (le_max_of_le_left (mul_nonneg δ0 θ0)) fun j hj' => ?_
  rcases (Nat.succ_le_of_lt (Finset.mem_range.1 hj')).lt_or_eq with l | l
  · exact (mid _ j.succ_pos l).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    refine CurveTowers.F.st_sum hv _ _ (pow_nonneg θ0 _) fun t ht' => ?_
    exact (pr t).trans_eq (congrArg (θ ^ ·) ((Finset.mem_powersetCard.1 ht').2.trans l))
theorem f2_lim {p : ℕ} (hp : 2 ≤ p) {t : ℕ → ℝ} {C κ : ℝ} (h : ∀ k, t k ^ p ^ k ≤ C) (κ1 : 1 < κ) : ∀ᶠ k in atTop, t k ≤ κ := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt C κ1
  filter_upwards [eventually_ge_atTop N] with k hk
  by_contra! o
  have a : κ ^ N ≤ κ ^ p ^ k := pow_le_pow_right₀ κ1.le (hk.trans (Nat.lt_pow_self hp).le)
  exact absurd (h k) (not_le.2 (hN.trans_le (a.trans (pow_le_pow_left₀ (by linarith) o.le _))))
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ}
theorem norm_primitiveRoot_sub_one_le_norm_pow_sub_one (h : NormalizedValueCondition p v) {ζ : Qb p} (hζ : IsPrimitiveRoot ζ p) {a : ℕ} (n : ζ ^ a ≠ 1) : ‖ζ - 1‖ ≤ ‖ζ ^ a - 1‖ := by
  have hp := (Fact.out : p.Prime)
  have cp : a.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 fun d => n ((hζ.pow_eq_one_iff_dvd a).2 d)).symm
  obtain ⟨b, -, hb⟩ := (hζ.pow_of_coprime a cp).eq_pow_of_pow_eq_one hζ.pow_eq_one
  have nz : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 (by rw [← norm_pow, hζ.pow_eq_one, norm_one])
  have g := geom_sum_mul (ζ ^ a) b
  rw [hb] at g
  rw [← g, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [← h.2, map_sum]
  exact CurveTowers.F.st_sum h.1 _ _ zero_le_one fun i _ => by rw [h.2, norm_pow, norm_pow, nz, one_pow, one_pow]
theorem f2_triv (h : NormalizedValueCondition p v) {ζ : Qb p} (hζ : IsPrimitiveRoot ζ p) (g : RingAut F) (lin : ∀ c : Qb p, g (algebraMap _ F c) = algebraMap _ F c) (ine : ∀ a, v a ≤ 1 → v (g a - a) < 1) {Y : F} {a : ℕ}
    (hY : g Y = ζ ^ a • Y) (hs : v (Y ^ p - 1) ≤ ‖ζ - 1‖ ^ p) : ζ ^ a = 1 := by
  by_contra n
  have hp := (Fact.out : p.Prime)
  have hz : IsPrimitiveRoot (algebraMap (Qb p) F ζ) p := hζ.map_of_injective (algebraMap (Qb p) F).injective
  have z0 : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one hp.one_lt)
  have z1 : 0 < ‖ζ - 1‖ := norm_pos_iff.2 z0
  have z2 := (CurveTowers.F.g2_nz hζ).1
  have nz : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 (by rw [← norm_pow, hζ.pow_eq_one, norm_one])
  have fac := hz.pow_sub_pow_eq_prod_sub_mul Y 1 hp.pos
  obtain ⟨μ, hμ, le⟩ : ∃ μ ∈ Polynomial.nthRootsFinset p (1 : F), v (Y - μ) ≤ ‖ζ - 1‖ := by
    by_contra! o
    refine absurd hs (not_le.2 ?_)
    rw [← one_pow (M := F) p, fac, map_prod, show ‖ζ - 1‖ ^ p = ∏ _μ ∈ Polynomial.nthRootsFinset p (1 : F), ‖ζ - 1‖ by rw [Finset.prod_const, hz.card_nthRootsFinset]]
    exact Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => z1) (fun μ m => by simpa using o μ m) ⟨1, (Polynomial.mem_nthRootsFinset hp.pos _).2 (one_pow _)⟩
  obtain ⟨j, -, rfl⟩ := hz.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hp.pos _).1 hμ)
  rw [← map_pow] at le
  have vm : v (algebraMap (Qb p) F (ζ ^ j)) = 1 := by rw [h.2, norm_pow, nz, one_pow]
  have vY : v Y = 1 := (CurveTowers.T.L.d2_eq h.1 (by rw [vm]; exact le.trans_lt z2)).trans vm
  have k := ine ((Y - algebraMap (Qb p) F (ζ ^ j)) / algebraMap (Qb p) F (ζ - 1)) (by rw [map_div₀, h.2]; exact (div_le_one z1).2 le)
  have e : g ((Y - algebraMap (Qb p) F (ζ ^ j)) / algebraMap (Qb p) F (ζ - 1)) - (Y - algebraMap (Qb p) F (ζ ^ j)) / algebraMap (Qb p) F (ζ - 1) = algebraMap (Qb p) F (ζ ^ a - 1) * Y / algebraMap (Qb p) F (ζ - 1) := by
    rw [map_div₀, map_sub g, lin, lin, hY, Algebra.smul_def, map_sub (algebraMap (Qb p) F) (ζ ^ a) 1, map_one]
    ring
  rw [e, map_div₀, map_mul, h.2, h.2, vY, mul_one, div_lt_one z1] at k
  exact absurd (norm_primitiveRoot_sub_one_le_norm_pow_sub_one h hζ n) (not_le.2 k)
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
