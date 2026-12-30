import Mathlib
noncomputable section
namespace ArtinSoluble.X.A1.Herm
open Polynomial Filter Topology Asymptotics

structure Sys (ι R : Type) where
  deg : ι → ℕ
  bar : ι → ι
  x : ι → R
  pos : ∀ p, deg p ≠ 0
  bar_bar : ∀ p, bar (bar p) = p
  deg_bar : ∀ p, deg (bar p) = deg p
  fin : ∀ N, {p | deg p ≤ N}.Finite

variable {ι R : Type} [NormedCommRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

def ev (z : ℂ) : R[X] →ₐ[ℂ] R := (aeval (algebraMap ℂ R z)).restrictScalars ℂ

@[simp] theorem ev_monomial (z : ℂ) (d) (r : R) : ev z (monomial d r) = z ^ d • r := by simp [ev, Algebra.smul_def, mul_comm]

theorem ev_isBigO {P : R[X]} {m : ℕ} (h : ∀ j < m, P.coeff j = 0) : (ev · P) =O[𝓝 0] (· ^ m) := by
  obtain ⟨Q, rfl⟩ := X_pow_dvd_iff.2 h
  simpa [ev, Algebra.smul_def] using (isBigO_refl (fun z : ℂ => z ^ m) (𝓝 0)).smul
    (((Q.continuous.comp (continuous_algebraMap ℂ R)).tendsto 0).isBigO_one ℂ)

def te {A : Type} [CommRing A] [Algebra ℂ A] (n : ℕ) (P : A) : A := ∑ r ∈ .range n, (r.factorial : ℂ)⁻¹ • P ^ r

theorem apply_mul_te_eq_zero {A : Type} [CommRing A] [Algebra ℂ A] (l : A →ₗ[ℂ] ℂ) {n} {P Q U : A}
    (h : ∀ u : ℂ, l (te (n + 1) (P + u • Q + u ^ 2 • U)) = 0) : l (Q * te n P) = 0 := by
  have key (f : A[X]) : HasDerivAt (fun u : ℂ => l (f.eval (algebraMap ℂ A u))) (l (f.derivative.eval 0)) 0 := by
    induction f using Polynomial.induction_on' with
    | add f g a b => simp only [eval_add, map_add]; exact a.add b
    | monomial d r =>
      simp only [eval_monomial, ← map_pow, mul_comm r, ← Algebra.smul_def, map_smul, smul_eq_mul]
      refine ((hasDerivAt_pow d (0 : ℂ)).mul_const (l r)).congr_deriv ?_
      rcases d with _ | _ | d <;> simp
  refine Eq.trans (congrArg l ?_) ((key (te (n + 1) (C P + .X * C Q + .X ^ 2 * C U))).unique
    ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (.of_forall fun u => Eq.trans ?_ (h u))))
  · rw [te, te, Finset.sum_range_succ', Finset.mul_sum]
    simp only [map_add, map_sum, derivative_smul, pow_zero, derivative_one, smul_zero, add_zero, eval_finset_sum, eval_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show (r.factorial : ℂ)⁻¹ = ((r + 1).factorial : ℂ)⁻¹ * (r + 1) by
      simp [Nat.factorial_succ, Nat.cast_add_one_ne_zero], mul_smul]
    congr 1; simp [derivative_pow, Algebra.smul_def]; ring
  · simp only [te, eval_finset_sum, eval_smul, eval_pow, eval_add, eval_mul, eval_C, eval_X, ← map_pow, ← Algebra.smul_def]

namespace Sys
variable (S : Sys ι R) (N n : ℕ) (a b : ι → ℂ)

def T : Finset ι := (S.fin N).toFinset

theorem mem_T {N p} : p ∈ S.T N ↔ S.deg p ≤ N := Set.Finite.mem_toFinset _

theorem sum_bar {M : Type} [AddCommMonoid M] (f : ι → M) : ∑ p ∈ S.T N, f (S.bar p) = ∑ p ∈ S.T N, f p :=
  Finset.sum_bijective S.bar (Function.Involutive.bijective S.bar_bar) (by simp [mem_T, S.deg_bar]) fun _ _ => rfl

def zs (z : ℂ) (p : ι) : ℂ := a p * z ^ S.deg p

def term (p : ι) : R := a p • S.x p - (a p * a (S.bar p) / 2) • 1

def V : R := NormedSpace.exp (∑ p ∈ S.T N, S.term a p)

def pol : R[X] := ∑ p ∈ S.T N, (a p • monomial (S.deg p) (S.x p) - (a p * a (S.bar p) / 2) • monomial (2 * S.deg p) (1 : R))

def H (j : ℕ) : R := (te (n + 2) (S.pol N a)).coeff j

def F (d : ℕ) : Submodule ℂ R := .span ℂ ((fun l : List ι => (l.map S.x).prod) '' {l | (l.map S.deg).sum ≤ d})

theorem F_mono : Monotone S.F := fun _ _ h => Submodule.span_mono (Set.image_mono fun _ k => le_trans k h)

theorem one_mem (d) : 1 ∈ S.F d := Submodule.subset_span ⟨[], by simp⟩

theorem x_mem (p) : S.x p ∈ S.F (S.deg p) := Submodule.subset_span ⟨[p], by simp⟩

instance : SetLike.GradedMonoid S.F where
  one_mem := S.one_mem 0
  mul_mem i j f g a b := by
    refine Submodule.span_mono ?_ ((Submodule.span_mul_span ℂ _ _).le (Submodule.mul_mem_mul a b))
    rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨l ++ m, by simpa using Nat.add_le_add hl hm⟩

instance (d) : FiniteDimensional ℂ (S.F d) := by
  suffices ∀ d, {l : List ι | (l.map S.deg).sum < d}.Finite from .span_of_finite _ (((this (d + 1)).subset fun _ => Nat.lt_succ_of_le).image _)
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    refine (((S.fin d).image2 List.cons ih).insert []).subset ?_
    rintro (_ | ⟨p, l⟩) h
    · simp
    have := S.pos p
    replace h : S.deg p + (l.map S.deg).sum < d + 1 := h
    exact .inr ⟨p, show S.deg p ≤ d by omega, l, show (l.map S.deg).sum < d by omega, rfl⟩

theorem H_mem : ∀ j, S.H N n a j ∈ S.F j := by
  have mon {d r} (h : r ∈ S.F d) (j) : (monomial d r).coeff j ∈ S.F j := by
    rw [coeff_monomial]; split_ifs with e
    exacts [e ▸ h, zero_mem _]
  let A : Subalgebra ℂ R[X] :=
    { carrier := {P | ∀ j, P.coeff j ∈ S.F j}
      add_mem' a b j := by rw [coeff_add]; exact add_mem (a j) (b j)
      mul_mem' a b j := by
        rw [coeff_mul]; exact sum_mem fun k h => Finset.HasAntidiagonal.mem_antidiagonal.1 h ▸ SetLike.mul_mem_graded (a _) (b _)
      algebraMap_mem' z := mon (SetLike.algebraMap_mem_graded S.F z) }
  exact A.sum_mem fun _ _ => A.smul_mem (A.pow_mem (A.sum_mem fun p _ =>
    A.sub_mem (A.smul_mem (mon (S.x_mem p)) _) (A.smul_mem (mon (S.one_mem _)) _)) _) _

theorem pol_zero : (S.pol N a).coeff 0 = 0 := by simp [pol, coeff_monomial, S.pos]

theorem V_eq_exp_eval (z) : S.V N (S.zs a z) = NormedSpace.exp (ev z (S.pol N a)) := by
  simp only [V, pol, map_sum, map_sub, map_smul, ev_monomial, term, zs, S.deg_bar]
  exact congrArg _ (Finset.sum_congr rfl fun p _ => by module)

theorem V_zero : S.V N (S.zs a 0) = 1 := by simp [V, term, zs, S.pos]

theorem V_diff : Differentiable ℂ fun z => S.V N (S.zs a z) :=
  Differentiable.comp (g := NormedSpace.exp) (fun r : R => (NormedSpace.exp_analytic (𝕂 := ℂ) r).differentiableAt) (by unfold term zs; fun_prop)

theorem taylor {m} (le : m ≤ n + 1) : (fun z => S.V N (S.zs a z) - ∑ j ∈ .range m, z ^ j • S.H N n a j) =O[𝓝 0] (· ^ m) := by
  have h1 : (ev · (S.pol N a)) =O[𝓝 0] fun z => z := by simpa using ev_isBigO (P := S.pol N a) (m := 1) (by simp [pol_zero])
  have h2 := (((NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℂ) (𝔸 := R)).isBigO_sub_partialSum_pow (n + 2)).comp_tendsto
    (h1.trans_tendsto tendsto_id)).trans ((h1.norm_left.pow (n + 2)).trans (isLittleO_pow_pow (m := m) (by omega)).isBigO)
  refine (h2.add (ev_isBigO (P := te (n + 2) (S.pol N a) - ∑ j ∈ .range m, monomial j (S.H N n a j))
    fun j h => by simp [coeff_monomial, h, H])).congr_left fun z => ?_
  simp [V_eq_exp_eval, te, FormalMultilinearSeries.partialSum, NormedSpace.expSeries_apply_eq]

def Gauss (E : R →L[ℂ] ℂ) : Prop := ∀ N a, (fun z => E (S.V N (S.zs a z)) - 1) =O[𝓝 0] (· ^ (n + 1))

variable {S n} {E : R →L[ℂ] ℂ}

theorem Gauss.mean (h : S.Gauss n E) (j) (le : j ≤ n) : E (S.H N n a j) = if j = 0 then 1 else 0 := by
  induction j using Nat.strong_induction_on with | _ j ih
  have pw : (fun z : ℂ => z ^ (n + 1)) =O[𝓝 0] (· ^ (j + 1)) := by
    rcases le.eq_or_lt with rfl | lt
    exacts [isBigO_refl _ _, (isLittleO_pow_pow (by omega)).isBigO]
  have : (fun z : ℂ => (E (S.H N n a j) - if j = 0 then 1 else 0) * z ^ j) =O[𝓝 0] (· ^ (j + 1)) := by
    refine (((h N a).trans pw).sub ((E.isBigO_comp _ _).trans (S.taylor N n a (m := j + 1) (by omega)))).congr_left fun z => ?_
    rw [map_sub, map_sum, Finset.sum_range_succ, Finset.sum_congr rfl fun i hi => by
      rw [map_smul, ih i (Finset.mem_range.1 hi) ((Finset.mem_range.1 hi).le.trans le)]]
    cases j <;> simp <;> ring
  by_contra ne
  refine isLittleO_irrefl ?_ (((isBigO_const_mul_left_iff (sub_ne_zero.2 ne)).1 this).trans_isLittleO (isLittleO_pow_pow j.lt_succ_self))
  exact ((eventually_mem_nhdsWithin (s := {0}ᶜ) (a := (0 : ℂ))).frequently.filter_mono nhdsWithin_le_nhds).mono fun _ => pow_ne_zero _

theorem pol_add : ∃ U, ∀ u : ℂ, S.pol N (a + u • b) = S.pol N a +
    u • ∑ p ∈ S.T N, b p • (monomial (S.deg p) (S.x p) - a (S.bar p) • monomial (2 * S.deg p) (1 : R)) + u ^ 2 • U := by
  refine ⟨∑ p ∈ S.T N, (-b p * b (S.bar p) / 2) • monomial (2 * S.deg p) (1 : R), fun u => ?_⟩
  rw [← add_left_inj (∑ p ∈ S.T N, (u * a p * b (S.bar p) / 2) • monomial (2 * S.deg p) (1 : R))]
  conv_rhs => rhs; rw [← S.sum_bar]
  simp only [pol, Finset.smul_sum, ← Finset.sum_add_distrib, S.bar_bar, S.deg_bar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun p _ => by module

theorem Gauss.orth (h : S.Gauss n E) (hN : n ≤ N) {s j f} (hf : f ∈ S.F s) (lt : s < j) (le : s + j ≤ n) : E (f * S.H N n a j) = 0 := by
  classical
  refine (Submodule.span_le (p := LinearMap.ker (E.toLinearMap ∘ₗ .mulRight ℂ (S.H N n a j)))).2 ?_ hf
  rintro _ ⟨l, (hl : (l.map S.deg).sum ≤ s), rfl⟩
  change E ((l.map S.x).prod * S.H N n a j) = 0
  clear hf
  induction l generalizing s j a with
  | nil => simpa [show j ≠ 0 by omega] using h.mean N a j (by omega)
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons] at hl ⊢
    obtain ⟨U, e⟩ := S.pol_add N a fun q => if q = p then 1 else 0
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', if_pos (S.mem_T.2 (show S.deg p ≤ N by omega))] at e
    have := apply_mul_te_eq_zero (n := n + 1) (E.toLinearMap ∘ₗ .mulLeft ℂ (l.map S.x).prod ∘ₗ (lcoeff R (j + S.deg p)).restrictScalars ℂ)
      fun u => (congrArg (fun P => E ((l.map S.x).prod * (te (n + 2) P).coeff (j + S.deg p))) (e u)).symm.trans
        (ih _ (s := (l.map S.deg).sum) (by omega) (by omega) le_rfl)
    have c (i) (hi : i ≤ n) : (te (n + 1) (S.pol N a)).coeff i = S.H N n a i := by
      rw [H, te, te, Finset.sum_range_succ _ (n + 1), coeff_add, coeff_smul,
        X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 (S.pol_zero N a)) (n + 1)) i (by omega), smul_zero, add_zero]
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, lcoeff_apply, LinearMap.mulLeft_apply, E.coe_coe] at this
    rwa [sub_mul, coeff_sub, coeff_monomial_mul, smul_mul_assoc, coeff_smul, show j + S.deg p = j - S.deg p + 2 * S.deg p by omega,
      coeff_monomial_mul, one_mul, c _ (by omega), c _ (by omega), mul_sub, map_sub, mul_smul_comm, map_smul,
      ih a (s := (l.map S.deg).sum) (by omega) (by omega) le_rfl, smul_zero, sub_zero, mul_left_comm, ← mul_assoc] at this

theorem schwarz {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] (L L' : R →L[ℂ] M) (hL : ∀ f, ‖L f‖ ≤ ‖f‖) (hL' : ∀ f, ‖L' f‖ ≤ ‖f‖)
    {t : ℂ} (ht : ‖t‖ ≤ 1) {m} (le : m ≤ n) (e : ∀ j ≤ m, L' (S.H N n a j) = t ^ j • L (S.H N n a j)) {r C : ℝ} (hr : 1 < r)
    (hC : ∀ z, ‖z‖ ≤ r → ‖S.V N (S.zs a z)‖ ≤ C) : ‖L' (S.V N a) - L (S.V N (S.zs a t))‖ ≤ 2 * C / r ^ (m + 1) := by
  let g (z : ℂ) := L' (S.V N (S.zs a z)) - L (S.V N (S.zs a (z * t)))
  have T := S.taylor N n a (m := m + 1) (by omega)
  have O : g =O[𝓝 0] (· ^ (m + 1)) := by
    refine (((L'.isBigO_comp _ _).trans T).sub ((((L.isBigO_comp _ _).trans T).comp_tendsto (k := (· * t))
      ((continuous_id.mul continuous_const).tendsto' _ _ (zero_mul t))).trans ?_)).congr_left fun z => ?_
    · exact (isBigO_const_mul_self (t ^ (m + 1)) _ _).congr_left fun z => by simp [mul_pow, mul_comm]
    · simp only [Function.comp_apply, map_sub, map_sum, map_smul, mul_pow, mul_smul]
      rw [Finset.sum_congr rfl fun j h => by rw [e j (Finset.mem_range_succ_iff.1 h)], sub_sub_sub_cancel_right]
  have z : g 0 = 0 := O.eq_zero_imp.self_of_nhds (by simp)
  have d : Differentiable ℂ g := (L'.differentiable.comp (S.V_diff N a)).sub
    ((L.differentiable.comp (S.V_diff N a)).comp (differentiable_id.mul_const t))
  have := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := g) (c := 0) (z := 1) (R₁ := r) (R₂ := 2 * C) (n := m) d.differentiableOn
    (fun w hw => by
      have hw := (mem_ball_zero_iff.1 hw).le
      rw [z, mem_closedBall_zero_iff, two_mul]
      exact norm_sub_le_of_le ((hL' _).trans (hC _ hw)) ((hL _).trans (hC _ (by simpa using norm_mul_le_of_le hw ht))))
    (by simpa [z] using (O.trans_isLittleO (isLittleO_pow_pow m.lt_succ_self)).norm_right) (by simpa)
  rw [z] at this
  simpa [g, show S.zs a 1 = a by ext; simp [zs], div_eq_mul_inv] using this

end Sys
end ArtinSoluble.X.A1.Herm
