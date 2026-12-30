import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.Logarithm
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.TeichmullerMap
noncomputable section
namespace ArtinSoluble.P.Honda
open Filter Topology Phase Finset
variable {p f : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  {B : Boundary p C} {x y : B.T} {u v : C} {r : ℝ}

theorem mixed (B : Boundary p C) (hf : 2 ≤ f) : Mixed p f C :=
  ⟨hf, norm_pos_iff.1 (by rw [B.norm_prime_eq_inv₈]; exact inv_pos.2 pR0), by rw [B.norm_prime_eq_inv₈]; exact inv_lt_one_of_one_lt₀ pR⟩

def SharpCongruentModP (x : B.T) (u : C) : Prop := ‖x‖ ≤ 1 ∧ ‖B.sharp x - u‖ ≤ ‖(p : C)‖

namespace SharpCongruentModP
theorem self (h : ‖x‖ ≤ 1) : SharpCongruentModP x (B.sharp x) := ⟨h, by simp⟩
theorem zero : SharpCongruentModP (0 : B.T) 0 := by simp [SharpCongruentModP]
theorem one : SharpCongruentModP (1 : B.T) 1 := by simp [SharpCongruentModP]
theorem le_iff (h : SharpCongruentModP x u) (hr : ‖(p : C)‖ ≤ r) : ‖x‖ ≤ r ↔ ‖u‖ ≤ r := by
  rw [← B.norm_sharp]; exact ⟨nle (norm_sub_rev _ u ▸ h.2.trans hr), nle (h.2.trans hr)⟩
theorem le (h : SharpCongruentModP x u) : ‖u‖ ≤ 1 := (h.le_iff (mixed B le_rfl).lt.le).1 h.1
theorem right (h : SharpCongruentModP x u) (e : ‖u - v‖ ≤ ‖(p : C)‖) : SharpCongruentModP x v := ⟨h.1, norm_sub_le_trans_ultrametric₂ h.2 e⟩
theorem add (h : SharpCongruentModP x u) (k : SharpCongruentModP y v) : SharpCongruentModP (x + y) (u + v) :=
  ⟨norm_add_le_of_le_ultrametric₄ h.1 k.1, norm_sub_le_trans_ultrametric₂ (b := B.sharp x + B.sharp y) (((B.teich 0).add' h.1 k.1).trans B.norm_prime_eq_inv₈.ge) (by rw [add_sub_add_comm]; exact norm_add_le_of_le_ultrametric₄ h.2 k.2)⟩
theorem sub (h : SharpCongruentModP x u) (k : SharpCongruentModP y v) : SharpCongruentModP (x - y) (u - v) := ⟨norm_sub_le_of_le_ultrametric₂ h.1 k.1, by
  refine le_of_eq_of_le (congrArg norm ?_) (norm_sub_le_of_le_ultrametric₂ h.2 ((self (norm_sub_le_of_le_ultrametric₂ h.1 k.1)).add k).2); rw [sub_add_cancel]; ring⟩
theorem mul (h : SharpCongruentModP x u) (k : SharpCongruentModP y v) : SharpCongruentModP (x * y) (u * v) := ⟨nmul h.1 k.1, by rw [map_mul]; exact norm_mul_sub_mul_le (self h.1).le k.le h.2 k.2⟩
theorem pow (h : SharpCongruentModP x u) (n : ℕ) : SharpCongruentModP (x ^ n) (u ^ n) := ⟨npow h.1 n, by rw [map_pow]; exact (norm_pow_sub_pow_le₂ (self h.1).le h.le n).trans h.2⟩
theorem dist (h : SharpCongruentModP x u) (k : SharpCongruentModP y u) : ‖x - y‖ ≤ ‖(p : C)‖ := ((h.sub k).le_iff le_rfl).2 (by simp)
theorem left (h : SharpCongruentModP x u) (e : ‖y - x‖ ≤ ‖(p : C)‖) : SharpCongruentModP y u := by
  simpa using h.add (y := y - x) (v := 0) ⟨e.trans (mixed B le_rfl).lt.le, by simpa [B.norm_sharp]⟩
end SharpCongruentModP

theorem norm_frobenius_le_one₂ (h : ‖x‖ ≤ 1) (l : ℤ) : ‖frobeniusZPow p l x‖ ≤ 1 := by rw [norm_frobeniusIterate]; exact Real.rpow_le_one (norm_nonneg _) h (by positivity)
theorem norm_frobenius_lt_one₂ (h : ‖x‖ < 1) (l : ℤ) : ‖frobeniusZPow p l x‖ < 1 := by rw [norm_frobeniusIterate]; exact Real.rpow_lt_one (norm_nonneg _) h (zpow_pos pR0 _)
theorem sharp_lt (h : ‖x‖ < 1) (l : ℤ) : ‖B.sharp (frobeniusZPow p l x)‖ < 1 := by rw [B.norm_sharp]; exact norm_frobenius_lt_one₂ h l

theorem root_le (n : ℕ) : ‖frobeniusZPow p (-n) x - frobeniusZPow p (-n) y‖ ≤ ‖(p : C)‖ ↔ ‖x - y‖ ≤ ‖(p : C)‖ ^ p ^ n := by
  rw [← map_sub, ← pow_le_pow_iff_left₀ (n := p ^ n) (norm_nonneg _) (norm_nonneg _) q_ne, ← norm_pow, frobenius_pow_prime_pow]; simp

theorem root_succ (n : ℕ) (x : B.T) : frobeniusZPow p (-(n + 1 : ℕ)) x ^ p = frobeniusZPow p (-n) x := by rw [← frobenius_one_eq_pow, frobenius_frobenius]; simp

theorem small (B : Boundary p C) : Tendsto (fun n : ℕ => ‖(p : C)‖ ^ p ^ n) atTop (𝓝 0) :=
  pow_tendsto (norm_nonneg _) (mixed B le_rfl).lt (pow_right_strictMono₀ hp.1.one_lt)

theorem tilt_ext {u : ℕ → C} (h : ∀ n : ℕ, SharpCongruentModP (frobeniusZPow p (-n) x) (u n)) (k : ∀ n : ℕ, SharpCongruentModP (frobeniusZPow p (-n) y) (u n)) : x = y :=
  eq_of_norm_sub_le_zero (ge_of_tendsto' (small B) fun n => (root_le n).1 ((h n).dist (k n)))

variable (B)
theorem exists_roots {u : ℕ → C} (h : ∀ n, u (n + 1) ^ p = u n) : ∃ x, ∀ n : ℕ, B.sharp (frobeniusZPow p (-n) x) = u n :=
  (B.sharp_surj u h).imp fun x hx n => by
    rw [← hx]; congr 1
    rw [RingEquiv.eq_symm_apply, iterateFrobeniusEquiv_def, frobenius_pow_prime_pow]; simp

theorem sharp_surj (u : C) : ∃ x, B.sharp x = u := by
  have := B.algClosed
  choose d hd using fun u : C => IsAlgClosed.exists_pow_nat_eq u hp.1.pos
  obtain ⟨x, hx⟩ := exists_roots B (u := fun n => d^[n] u) fun n => by rw [Function.iterate_succ_apply', hd]
  exact ⟨_, hx 0⟩

theorem exists_cg (h : ‖u‖ ≤ 1) : ∃ x : B.T, SharpCongruentModP x u := by
  obtain ⟨x, rfl⟩ := sharp_surj B u
  exact ⟨x, .self (B.norm_sharp x ▸ h)⟩

instance completeT : CompleteSpace B.T := by
  have M := mixed B le_rfl
  refine Metric.complete_of_convergent_controlled_sequences (fun n => ‖(p : C)‖ ^ p ^ n) (fun _ => pow_pos M.pos _) fun u hu => ?_
  simp only [dist_eq_norm] at hu
  have h1 n l := SharpCongruentModP.self (norm_frobenius_le_one₂ (p := p) ((hu 0 n 0 n.zero_le le_rfl).le.trans (by simpa using M.lt.le)) l)
  choose z hz hz' using fun n : ℕ => exists_lim_pow (u := fun k => B.sharp (frobeniusZPow p (-n) (u (k + n) - u 0))) M.pos.le M.lt (shift_mono 1) fun k => by
    have e := ((h1 (k + n) _).left ((root_le (x := u (k + 1 + n) - u 0) (k + n)).2 (by simpa using (hu _ (k + 1 + n) _ (by omega) le_rfl).le))).2
    have := (M.pow_sub (h1 _ _).le (h1 _ _).le e (le_refl k)).trans (mul_le_mul_of_nonneg_left e (by positivity))
    rwa [← map_pow, ← map_pow B.sharp, frobenius_pow_prime_pow, frobenius_pow_prime_pow, show (k : ℤ) + -(k + n : ℕ) = -n by omega] at this
  replace hz (n : ℕ) := (tendsto_add_atTop_iff_nat (f := fun k => B.sharp (frobeniusZPow p (-n) (u k - u 0))) n).1 (hz n)
  obtain ⟨x, hx⟩ := exists_roots B (u := z) fun n => tendsto_nhds_unique (((hz (n + 1)).pow p).congr fun k => by rw [← map_pow, root_succ]) (hz n)
  refine ⟨u 0 + x, tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) (small B))⟩
  have := (h1 n (-n)).right (v := z n) (by rw [norm_sub_rev]; simpa using hz' n 0)
  rw [← hx] at this
  rw [← sub_sub, ← root_le]
  exact this.dist (.self (B.norm_sharp _ ▸ this.le))

theorem exists_tilt {k : ℕ} (hk : 0 < k) {u : ℕ → C} (h1 : ∀ n, ‖u n‖ ≤ 1) (h : ∀ n, ‖u (n + 1) ^ p ^ k - u n‖ ≤ ‖(p : C)‖) :
    ∃ x : B.T, ∀ n : ℕ, SharpCongruentModP (frobeniusZPow p (-(k * n : ℕ)) x) (u n) := by
  choose t ht using fun n => exists_cg B (h1 n)
  obtain ⟨x, -, hx⟩ := exists_lim_pow (u := fun n => frobeniusZPow p (k * n : ℕ) (t n)) (e := fun n => p ^ (k * n)) (norm_nonneg _) (mixed B le_rfl).lt
    ((pow_right_strictMono₀ hp.1.one_lt).comp (strictMono_mul_left_of_pos hk)) fun n => by
      rw [← root_le]; simpa [mul_add, frobeniusIterate_natCast] using (((ht (n + 1)).pow (p ^ k)).right (h n)).dist (ht n)
  exact ⟨x, fun n => (ht n).left (by simpa using (root_le _).2 (hx n))⟩

variable {B} in
theorem SharpCongruentModP.law {R : Type} [CommRing R] [IsDomain R] {E : IntegralType p f R B.T} {E' : IntegralType p f R C} {l : ℤ} (hτ : ∀ a, SharpCongruentModP (frobeniusZPow p l (E.τ a)) (E'.τ a))
    (a : R) {x y : E.Pt} {u v : E'.Pt} (h : SharpCongruentModP (frobeniusZPow p l x.c) u.c) (k : SharpCongruentModP (frobeniusZPow p l y.c) v.c) : SharpCongruentModP (frobeniusZPow p l (a • x + y).c) (a • u + v).c := by
  have key U : SharpCongruentModP (frobeniusZPow p l (E.ev ![x.c, y.c] U)) (E'.ev ![u.c, v.c] U) := by
    induction U using MvPolynomial.induction_on with
    | C r => simpa using hτ r
    | add U V a b => simpa using a.add b
    | mul_X U i a => simp only [map_mul]; exact a.mul (by fin_cases i <;> simpa)
  have h0 := (mixed B le_rfl).pos
  obtain ⟨n, h1, h2⟩ := ((((tendsto_iff_norm_sub_tendsto_zero.1 (E.tendsto_law a x.lt y.lt)).rpow_const_nhds_zero (zpow_pos (pR0 (p := p)) l)).eventually_le_const h0).and
    ((tendsto_iff_norm_sub_tendsto_zero.1 (E'.tendsto_law a u.lt v.lt)).eventually_le_const h0)).exists
  rw [IntegralType.Pt.c_op, IntegralType.Pt.c_op]
  exact ((key _).right h2).left (by rwa [norm_sub_rev, ← map_sub, norm_frobeniusIterate])

theorem teichmuller_succ_eq_frobenius_inv (n : ℕ) (x : B.T) : B.tm (n + 1) x = B.ς (B.tm n (frobeniusZPow p (-1) x)) := by
  have := B.sharp_fr ((B.fr⁻¹ ^ (n + 1)) (frobeniusZPow p (-1) x))
  rw [← map_pow, ← map_pow, ← frobenius_one_eq_pow, frobenius_frobenius, ← RingAut.mul_apply, pow_succ', mul_inv_cancel_left] at this
  rw [B.teichmuller_apply, B.teichmuller_apply, this, pow_succ']; simp

variable (f) in
def TwoSidedLogarithm (n : ℕ) (l : ℤ) (x : B.T) : C := ∑' i : ℤ, (p : C) ^ (-i) * B.tm n (frobeniusZPow p (l + f * i) x)

theorem twoSidedLogarithm_succ (n : ℕ) (l : ℤ) (x : B.T) : TwoSidedLogarithm f B (n + 1) l x = B.ς (TwoSidedLogarithm f B n (l - 1) x) := by
  rw [TwoSidedLogarithm, TwoSidedLogarithm, (AddMonoidHomClass.isometry_of_norm B.ς B.norm_ς).isClosedEmbedding.map_tsum]
  refine tsum_congr fun i => ?_
  rw [map_mul, map_zpow₀, map_natCast, teichmuller_succ_eq_frobenius_inv, frobenius_frobenius]; ring_nf

variable {B} in
theorem tendsto_hondaLog_twoSidedLogarithm (hf : 2 ≤ f) (hx : ‖x‖ < 1) {l : ℤ} {u : ℕ → C} (hu : ∀ k, ‖u k‖ < 1) (h : ∀ k : ℕ, SharpCongruentModP (frobeniusZPow p (l - f * k) x) (u k)) :
    Tendsto (fun k => p ^ k * lg p f (u k)) atTop (𝓝 (TwoSidedLogarithm f B 0 l x)) := by
  have M := mixed B hf
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun k => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one M.pos.le M.lt))
  let F (i : ℤ) := (p : C) ^ (-i) * B.sharp (frobeniusZPow p (f * i + (l - f * k)) x)
  have e : TwoSidedLogarithm f B 0 l x = p ^ k * ∑' i, F i := by
    rw [TwoSidedLogarithm, ← (Equiv.subRight (k : ℤ)).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    simp only [F, Equiv.subRight_apply, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ M.ne, show ∀ x, B.tm 0 x = B.sharp x from fun _ => rfl]; ring_nf
  have h1 : HasSum (fun n : ℕ => F n) _ := (M.hasSum (sharp_lt hx (l - f * k))).congr_fun fun n => by
    rw [← map_pow, ← pow_mul, frobenius_pow_prime_pow]; simp [F, div_eq_inv_mul]
  have h2 (n : ℕ) : ‖F (-(n + 1))‖ ≤ ‖(p : C)‖ ^ n :=
    nmul' (by rw [neg_neg, zpow_add_one₀ M.ne]; exact nmul' (by simp) M.lt.le) (sharp_lt hx _).le
  rw [e, (h1.of_nat_of_neg_add_one ((summable_geometric_of_lt_one M.pos.le M.lt).of_norm_bounded h2).hasSum).tsum_eq,
    ← mul_sub, norm_mul, norm_pow, norm_sub_rev, add_sub_right_comm]
  exact mul_le_of_le_one_right (by positivity) (norm_add_le_of_le_ultrametric₄ ((M.lipschitz_norm_hondaLog_sub_le (sharp_lt hx _) (hu k) (h k).2).trans ((h k).2.trans M.lt.le))
    (IsUltrametricDist.norm_tsum_le_of_forall_le fun n => (h2 n).trans (pow_le_one₀ M.pos.le M.lt.le)))
end ArtinSoluble.P.Honda
