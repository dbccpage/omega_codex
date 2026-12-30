import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.LefschetzNumber
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.WreathProduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.OrthogonalWeightZero

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology Module Polynomial ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [hp : Fact p.Prime]
theorem norm_sub_one_eq_norm_log (h2 : p ≠ 2) {a c : ℂ_[p]} (h : ‖a - 1‖ ≤ (p : ℝ)⁻¹) (t : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ * (a ^ p ^ i - 1)) atTop (𝓝 c)) : ‖a - 1‖ = ‖c‖ :=
  tendsto_nhds_unique (tendsto_const_nhds.congr fun i => by
    rw [norm_mul, norm_inv, lifting_the_exponent_norm_pow_sub_one h2 h, Nat.cast_pow, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero)))]) t.norm
theorem norm_eq_one_of_norm_sub_one_le {a : ℂ_[p]} (h : ‖a - 1‖ ≤ (p : ℝ)⁻¹) : ‖a‖ = 1 := by
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - 1) (y := 1) (by rw [norm_one]; exact (h.trans_lt p1).ne)
  rw [sub_add_cancel, norm_one, max_eq_right (h.trans p1.le)] at this
  exact this
theorem log_injective_near_one (h2 : p ≠ 2) {a b c : ℂ_[p]} (h : ‖a - 1‖ ≤ (p : ℝ)⁻¹) (h' : ‖b - 1‖ ≤ (p : ℝ)⁻¹) (t : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ * (a ^ p ^ i - 1)) atTop (𝓝 c))
    (t' : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ * (b ^ p ^ i - 1)) atTop (𝓝 c)) : a = b := by
  have nb := norm_eq_one_of_norm_sub_one_le h'
  have b0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [nb]; exact one_ne_zero)
  have e : ‖a * b⁻¹ - 1‖ ≤ (p : ℝ)⁻¹ := by
    rw [show a * b⁻¹ - 1 = ((a - 1) - (b - 1)) * b⁻¹ by field_simp; ring, norm_mul, norm_inv, nb, inv_one, mul_one, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (by rwa [norm_neg]))
  have z := norm_sub_one_eq_norm_log h2 e (c := 0) (tendsto_zero_iff_norm_tendsto_zero.2 ((tendsto_zero_iff_norm_tendsto_zero.1 (by simpa using t.sub t')).congr fun i => by
    rw [show ((p : ℂ_[p]) ^ i)⁻¹ * ((a * b⁻¹) ^ p ^ i - 1) = (((p : ℂ_[p]) ^ i)⁻¹ * (a ^ p ^ i - 1) - ((p : ℂ_[p]) ^ i)⁻¹ * (b ^ p ^ i - 1)) * (b ^ p ^ i)⁻¹ by
      rw [mul_pow, inv_pow]; field_simp; ring, norm_mul _ (_⁻¹), norm_inv, norm_pow, nb, one_pow, inv_one, mul_one]))
  rw [norm_zero, norm_eq_zero, sub_eq_zero, mul_inv_eq_one₀ b0] at z
  exact z
section
variable {V : Type} [AddCommGroup V] [Module ℂ_[p] V] [FiniteDimensional ℂ_[p] V] (A : End ℂ_[p] V)
theorem trace_aeval_eq_zero_of_eigenvalue {R : ℂ_[p][X]} (h : ∀ z, A.HasEigenvalue z → R.eval z = 0) : LinearMap.trace ℂ_[p] V (aeval A R) = 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ_[p] (finBasis ℂ_[p] V), Matrix.trace_eq_sum_roots_charpoly, LinearMap.charpoly_toMatrix]
  refine Multiset.sum_eq_zero fun μ o => ?_
  have ev := (End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (isRoot_of_mem_roots o)
  obtain ⟨v, hv⟩ := ev.exists_hasEigenvector
  have : Nontrivial V := ⟨v, 0, hv.2⟩
  have m := End.hasEigenvalue_iff_mem_spectrum.1 ev
  rw [spectrum.map_polynomial_aeval_of_nonempty A R (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ_[p] A)] at m
  obtain ⟨z, a, rfl⟩ := m
  exact h z (End.hasEigenvalue_iff_mem_spectrum.2 a)
def ctI (P : ℂ_[p][X]) : Prop := ∀ k, ‖P.coeff k‖ ≤ 1
omit [FiniteDimensional ℂ_[p] V] in
theorem norm_eval_sub_trace_aeval_le {w : ℂ_[p]} {ε : ℝ} (e0 : 0 ≤ ε) (H : ∀ k : ℕ, ‖1 + w ^ k - LinearMap.trace ℂ_[p] V (A ^ k)‖ ≤ ε) {P : ℂ_[p][X]} (i : ctI P) : ‖P.eval 1 + P.eval w - LinearMap.trace ℂ_[p] V (aeval A P)‖ ≤ ε := by
  rw [eval_eq_sum_range, eval_eq_sum_range, aeval_eq_sum_range, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg e0 fun k _ => ?_
  rw [map_smul, one_pow, smul_eq_mul, ← mul_add, ← mul_sub, norm_mul]
  exact (mul_le_mul (i k) (H k) (norm_nonneg _) zero_le_one).trans (one_mul ε).le
end
theorem ctI.mul {P Q : ℂ_[p][X]} (a : ctI P) (b : ctI Q) : ctI (P * Q) := fun k => by
  rw [coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => by rw [norm_mul]; exact mul_le_one₀ (a _) (norm_nonneg _) (b _)
theorem integral_X_sub_C_of_norm_le_one {z : ℂ_[p]} (h : ‖z‖ ≤ 1) : ctI (X - C z) := fun k => by
  rw [coeff_sub, coeff_X, coeff_C, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp [h]
theorem exists_pos_le_norm_of_zero_notMem : ∀ L : List ℂ_[p], 0 ∉ L → ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ L, δ ≤ ‖a‖
  | [], _ => ⟨1, one_pos, by simp⟩
  | a :: L, n => by
    obtain ⟨δ, d, h⟩ := exists_pos_le_norm_of_zero_notMem L fun m => n (List.mem_cons_of_mem _ m)
    exact ⟨min δ ‖a‖, lt_min d (norm_pos_iff.2 fun z => n (z ▸ List.mem_cons_self ..)), fun b m => (List.mem_cons.1 m).elim (fun e => e ▸ min_le_right _ _) fun m => (min_le_left _ _).trans (h b m)⟩
variable {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {s : MulAut Y.Q}
theorem trace_eq_trace_of_comp {k : MulAut Y.Q} {A : End ℂ_[p] (Submodule.span ℂ_[p] {l : Y.Q → ℂ_[p] | IsZeroExtendedHom O l})} (h : ∀ l, (A l).1 = l.1 ∘ k) : tr p k O = LinearMap.trace _ _ A := by
  have w := Classical.epsilon_spec (p := fun A : End ℂ_[p] (Submodule.span ℂ_[p] {l : Y.Q → ℂ_[p] | IsZeroExtendedHom O l}) => ∀ l, (A l).1 = l.1 ∘ k) ⟨A, h⟩
  exact congrArg _ (LinearMap.ext fun l => Subtype.ext ((w l).trans (h l).symm))
theorem log_eigenvalue_pow_mem_weights (h : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (o : IsOpenCharacteristicSubgroup O) {S : List ℂ_[p]} (H : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → S.foldr (fun β f => lg s f - β • f) l = 0) {N : ℕ} (N0 : N ≠ 0) {l : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom O l) (l0 : l ≠ 0) {z : ℂ_[p]}
    (e : l ∘ ⇑(s ^ N) = z • l) : ∃ β ∈ S, Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ * (z ^ p ^ i - 1)) atTop (𝓝 (N * β)) := by
  obtain ⟨j, hj⟩ := tendsto_lg_pow_and_comp_pow_eq_of_lg_eq_zero h o 2
  have t := (hj l (VirtuallySolubleAction.matrixLog_ho a)).2.1 N
  have w (n : ℕ) : l ∘ ⇑((s ^ N) ^ n) = z ^ n • l := n.rec (by simp) fun n i => by rw [pow_succ, pow_succ, mul_smul, ← e]; exact congrArg (· ∘ ⇑(s ^ N)) i
  obtain ⟨y0, hy⟩ : ∃ y, l y ≠ 0 := by_contra fun c => l0 (funext fun y => not_not.1 fun d => c ⟨y, d⟩)
  have w' (n : ℕ) y : l (((s ^ N) ^ n) y) = z ^ n * l y := congrFun (w n) y
  have t0 : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ * (z ^ p ^ i - 1)) atTop (𝓝 (N * (lg s l y0 / l y0))) := by
    rw [← mul_div_assoc]
    exact ((t y0).div_const (l y0)).congr fun i => by rw [w']; field_simp
  have N1 : (N : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 N0
  have el : lg s l = (lg s l y0 / l y0) • l := funext fun y => mul_left_cancel₀ N1 (tendsto_nhds_unique (t y) ((t0.mul_const (l y)).congr fun i => by rw [w']; ring) |>.trans (mul_assoc _ _ _))
  generalize lg s l y0 / l y0 = ν at t0 el
  have sc (c : ℂ_[p]) : lg s (c • l) = c • lg s l := by simpa [log_zero_form] using lg_add_smul_of_form h o.1 (Ho_of_mem_span (zero_mem _)) a c
  have fo : ∀ S : List ℂ_[p], S.foldr (fun β f => lg s f - β • f) l = (S.map (ν - ·)).prod • l := fun S => by
    induction S with
    | nil => simp
    | cons β S ih => rw [List.foldr_cons, ih, sc, el, List.map_cons, List.prod_cons, smul_smul, smul_smul, ← sub_smul]; congr 1; ring
  have := H l a
  rw [fo] at this
  obtain ⟨β, m, q⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 ((smul_eq_zero.1 this).resolve_right l0))
  exact ⟨β, m, by rwa [← sub_eq_zero.1 q]⟩
end ProPGrothendieck.SO.A
