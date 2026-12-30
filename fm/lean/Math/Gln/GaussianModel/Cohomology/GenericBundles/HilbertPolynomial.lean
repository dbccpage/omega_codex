import Gln.GaussianModel.Cohomology.GenericBundles.RationalBundles

noncomputable section

namespace GaussianCohomology.Angles

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Hall.Angles.Free Real Finset
open GaussianFoundations.Laurent (OpField)

variable {r L : ℕ} {R : Type} [OpField R] {s : Scale r}

theorem card_monomials (a b : Fin r → ℤ) :
    Fintype.card (FormsAsCovers.Hall.Angles.Free.Mon (fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) a b) = ∏ i, (b i - a i + 1).toNat := by
  have has (d) : (Signs.poly (fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) a).Has b d ↔ ∀ i, 0 ≤ d (i, 0) ∧ 0 ≤ d (i, 1) ∧ d (i, 0) + d (i, 1) + a i = b i := by
    simp [Signs.Has, Signs.Mem, wt, Fintype.sum_prod_type_right, Pi.single_apply, funext_iff, forall_and, and_assoc]
  refine (Fintype.card_congr (β := ∀ i, Icc 0 (b i - a i)) ⟨fun d i => ⟨d.1 (i, 0), by have := (has _).1 d.2 i; grind⟩,
    fun d => ⟨fun p => ![(d p.1).1, b p.1 - a p.1 - d p.1] p.2, (has _).2 fun i => by have := mem_Icc.1 (d i).2; simp; omega⟩, fun d => ?_, fun _ => rfl⟩).trans (by simp)
  ext ⟨i, j⟩
  have := (has _).1 d.2 i
  fin_cases j <;> simp; omega

theorem rk_bundle (start : s.b₀ = 0) {n : ℤ} (pos : 0 ≤ n) {θ : ℝ} (l : -(π / 3) ≤ θ) (u : θ ≤ π / 3) : (s.lines R).rk θ ((O (lines r) R (-fun _ => n)).obj (unit R)) =
    cos θ * (((s.point : ℂ) + n + 1) ^ r).re + sin θ * (((s.point : ℂ) + n + 1) ^ r).im := by
  have le {c b} (p : 0 ≤ c) (m : b ∈ Lines.box r c) : (-fun _ => n) ≤ b + Cells.ρ (lines r) := fun i => by have := Lines.mem_box.1 m i; simp; omega
  have := s.le; have := two_le_pi
  rw [(s.lines R).rk_eq_proj ⟨Slicing.upper_obj.1 (s.upper_of_box (j := 0) fun _ m _ k => cohomologyLength_O_of_ne_zero _ (le (start.ge.trans s.le_far) m) k.ne),
    s.below_of_box (j := 0) fun _ m _ k => cohomologyLength_O_of_ne_zero _ (le start.ge m) k.ne'⟩]
  suffices (s.lines R).Z ((O (lines r) R (-fun _ => n)).obj (unit R)) = ((s.point : ℂ) + n + 1) ^ r by rw [← this]; rfl
  trans ∏ _ : Fin r, ∑ b ∈ ({0, 0 + 1} : Finset ℤ), (if b = 0 then 1 - (s.point : ℂ) else s.point) * (b + n + 1)
  swap; rw [prod_const, card_fin]; congr 1; simp; ring
  rw [prod_univ_sum]
  refine (Lines.stab_Z ..).trans (sum_congr rfl fun b m => ?_)
  rw [prod_mul_distrib, chi, finsum_eq_single _ 0 fun j k => by rw [cohomologyLength_O_of_ne_zero _ (le le_rfl m) k]; simp, cohomologyLength_O_eq_ite _ (le le_rfl m), card_monomials]
  have one : (elen (unit R).obj).toReal = 1 := realDim_self
  simp only [ite_true, ENNReal.toReal_mul, one, ENNReal.toReal_natCast, zpow_zero, one_mul, mul_one]
  push_cast
  refine congrArg _ (prod_congr rfl fun i _ => ?_)
  have := Lines.mem_box.1 m i
  exact_mod_cast show (((b i - -n + 1).toNat : ℕ) : ℤ) = b i + n + 1 by omega

variable (s) in
def hilbert : Polynomial ℝ := ∑ i ∈ range (r + 1), .monomial i ((((s.point : ℂ) + r) ^ (r - i)).re * r.choose i)

theorem natDegree_hilbert : (hilbert s).natDegree ≤ r :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ m => (Polynomial.natDegree_monomial_le _).trans (mem_range_succ_iff.1 m)

theorem coeff_hilbert : (hilbert s).coeff r = 1 := by simp [hilbert, Polynomial.coeff_monomial]

theorem eval_hilbert (x : ℝ) : (hilbert s).eval x = ((x + ((s.point : ℂ) + r)) ^ r).re := by
  rw [add_pow, Complex.re_sum, hilbert, Polynomial.eval_finsetSum]
  exact sum_congr rfl fun i _ => by rw [← Complex.ofReal_pow, mul_assoc, Complex.re_ofReal_mul]; simp; ring

theorem Model.norm_vertex [NeZero r] (K : Model L R s) (start : s.b₀ = 0) (n) {t a : ℕ} (l : t ≤ L) (m : a ≤ L) :
    K.c * ‖K.arrows (vertex r L _ t) * K.homs n (vertex r L _ a)‖ =
      cos (angle n) * (hilbert s).eval (t + a : ℝ) + sin (angle n) * (((t + a : ℝ) + ((s.point : ℂ) + r)) ^ r).im := by
  lift t to Fin (L + 1) using by omega
  lift a to Fin (L + 1) using by omega
  have e : (Ord.inr (vertex r L r t) * Ord.inl (vertex r L (-1) a) : BigEnds r L).1 = .single (a, t) (a, t) 1 := by
    refine (congrArg Subtype.val (Ord.tensor_mul ..)).trans ?_
    simp [Ord.tensor, vertex_eq, Matrix.single_kronecker_single]
  have h := (K.realises n).norm (.of (.inr (Ord.inr (vertex r L r t) * Ord.inl (vertex r L (-1) a))))
  rw [FreeRing.lift_of, Sum.elim_inr, map_mul K.κ, mul_assoc, Frame.words, Operates.free_of, Sum.elim_inr, Twists.act_app, e, Twists.rank_single,
    FormsAsCovers.Hall.Angles.dim_rankFn] at h
  refine h.symm.trans ((rk_bundle start (n := (a : ℕ) + -1 + ((t : ℕ) + r)) (by have := NeZero.pos r; omega) (angle_mem n).1 (angle_mem n).2).trans ?_)
  rw [eval_hilbert]
  congr 4 <;> push_cast <;> ring

end GaussianCohomology.Angles
