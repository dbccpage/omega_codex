import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.SupersingularCoverCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.HondaModule.WeilPairing
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Loc.Curve
open C.Rec C.Rec.Tower₄ Std ArtinHasse₂
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
variable {p : ℕ} [hp : Fact p.Prime] (𝔈 : Curve p) (x y : 𝔈.X)

theorem E_mem_int : 𝔈.E x ∈ 𝔈.D.int := Disc.mem_int.2
  ⟨(Disc.IsMor.prod (E := 𝔈.D) (φ := fun _ => x) (fun _ _ => Disc.const_mem (Subring.mem_top _)) Disc.isMor_id).comp_mem (Disc.mem_hol 𝔈.E_mem),
    fun y => (Disc.mem_int.1 (Disc.holIn_mono IsRingOfIntegersOfClosed.le 𝔈.E_mem)).2 (x, y)⟩

theorem E_unit : ‖𝔈.E x y - 1‖ < 1 := by
  simpa [𝔈.E_comm x 0, 𝔈.E_zero] using Ser.sub_lt' (Ser.sub_const_lt (𝔈.E_mem_int x) y) (Ser.sub_const_lt (𝔈.E_mem_int x) 0)

theorem isMor_toPt : 𝔈.D.IsMor (Std.disc p) (W2 p) 𝔈.toPt := isMor_iff_forall_holomorphic_coordinate.2 fun _ => by simp only [co_disc, c_toPt]; exact .coord _

theorem E_eq_weil : 𝔈.E x y = sharp (weil (𝔈.toPt x) (𝔈.toPt y)) :=
  congrFun (eq_of_plog_eq_of_apply_eq (Disc.mem_hol (𝔈.E_mem_int x)) ((𝔈.isMor_toPt.mono le_top).comp_mem (weil_mem (𝔈.toPt x))) (𝔈.E_unit x)
    (fun _ => weil_unit _ _) (fun y => by simp only [comp, padicLog_sharp_weilPairing_eq_sum, quasiLog_toPt, 𝔈.log_E]) 0 (by simp [𝔈.E_comm x 0, 𝔈.E_zero])) y

theorem sharp_cross (r : ℤ) : 𝔈.D.T x () (ppow p r) * 𝔈.D.T y () (ppow p (-r)) = sharp (cross (𝔈.toPt x) (𝔈.toPt y) r) := by
  simp only [cross, map_mul, T_eq, c_toPt]

theorem norm_E_sub_sum (S : Finset ℤ) {B ε : ℝ} (h : ∀ r ∈ S, ‖𝔈.D.T x () (ppow p r) * 𝔈.D.T y () (ppow p (-r))‖ ≤ B)
    (k : ∀ r ∉ S, ‖𝔈.D.T x () (ppow p r) * 𝔈.D.T y () (ppow p (-r))‖ ≤ ε) (h1 : (p : ℝ)⁻¹ ≤ ε) (h2 : B ^ 2 ≤ ε) :
    ‖𝔈.E x y - 1 - ∑ r ∈ S, 𝔈.D.T x () (ppow p r) * 𝔈.D.T y () (ppow p (-r))‖ ≤ ε := by
  simp only [sharp_cross, norm_sharp, E_eq_weil] at h k ⊢
  generalize 𝔈.toPt x = x, 𝔈.toPt y = y at *
  have c : CongruentModP (∑ r ∈ S, cross x y r) (∑ r ∈ S, sharp (cross x y r)) :=
    Finset.sum_hom_rel .zero fun r _ _ => (CongruentModP.self (cross_lt x y r).le).add
  rw [← (((CongruentModP.self (unit_norm (weil_spec x y).1).le).sub .one).sub c).le_iff (np.trans_le h1), sub_sub]
  refine norm_sub_le_trans_ultrametric₂ ((weil_spec x y).2.2 S ε k) (le_trans ?_ h2)
  clear k c
  induction S using Finset.induction_on with
  | empty => simp [sq_nonneg]
  | insert r S hr ih =>
    obtain ⟨a, b⟩ := (Finset.forall_mem_insert _ _ _).1 h
    have l := cross_lt x y
    rw [Finset.prod_insert hr, Finset.sum_insert hr]
    refine norm_sub_le_trans_ultrametric₂ (norm_mul_sub_mul_le (nle ((artinHasse_hasSum_and_norm_sub_le (l r)).1.trans (l r).le) norm_one.le) (norm_add_le_of_le_ultrametric₄ norm_one.le (norm_sum_le_of_le_ultrametric zero_le_one fun r _ => (l r).le))
      ((norm_artinHasse_sub_one_add_le (l r)).trans (by gcongr)) (ih b)) ?_
    exact le_of_eq_of_le (congrArg _ (by ring)) ((norm_mul_le_of_le a (norm_sum_le_of_le_ultrametric ((norm_nonneg _).trans a) b)).trans (sq B).ge)

theorem norm_E_sub_tsum {B : ℝ} (h : ∀ r : ℤ, ‖𝔈.D.T x () (ppow p r) * 𝔈.D.T y () (ppow p (-r))‖ ≤ B) :
    ‖𝔈.E x y - 1 - ∑' r : ℤ, 𝔈.D.T x () (ppow p r) * 𝔈.D.T y () (ppow p (-r))‖ ≤ max (p : ℝ)⁻¹ (B ^ 2) := by
  have S : Summable fun r : ℤ => 𝔈.D.T x () (ppow p r) * 𝔈.D.T y () (ppow p (-r)) := by
    simp only [sharp_cross]
    have r1 : max ‖𝔈.toPt x‖ ‖𝔈.toPt y‖ < 1 := max_lt (𝔈.toPt x).lt (𝔈.toPt y).lt
    apply Summable.of_nat_of_neg <;> exact (summable_geometric_of_lt_one (by positivity) r1).of_norm_bounded fun n =>
      (norm_sharp _).trans_le (cross_le _ _ (le_max_left _ _) (le_max_right _ _) r1 _ (by omega))
  have e0 : 0 < max (p : ℝ)⁻¹ (B ^ 2) := lt_max_of_lt_left (inv_pos.2 pR0)
  have F := eventually_cofinite.1 ((tendsto_zero_iff_norm_tendsto_zero.1 S.tendsto_cofinite_zero).eventually_le_const e0)
  have k r (hr : r ∉ F.toFinset) := not_not.1 (mt F.mem_toFinset.2 hr)
  rw [← S.sum_add_tsum_subtype_compl F.toFinset, ← sub_sub]
  exact norm_sub_le_of_le_ultrametric₂ (𝔈.norm_E_sub_sum x y _ (fun r _ => h r) k (le_max_left _ _) (le_max_right _ _))
    (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg e0.le fun r => k r r.2)

theorem T_teich_ppow {k : Q2 p} (h : k ^ p ^ 2 = k) (s : Bool) (i : ℤ) :
    𝔈.D.T (k • x) () (ppow p (rot s + 2 * i)) = e2 s k * 𝔈.D.T x () (ppow p (rot s + 2 * i)) := by
  obtain ⟨a, rfl⟩ := exists_zq_eq_of_norm_le_one (digit_le h)
  have ha : a ^ p ^ 2 = a := zq_injective (by rwa [map_pow])
  rw [T_eq, T_eq, ← c_toPt, ← c_toPt, map_smul, cast_smul_compat, P.Honda.IntegralType.Pt.c_teich _ _ ha, map_mul, map_mul]
  exact congrArg (· * _) ((red_spec a s i).2.2 ha)

theorem rad_ξ_eq (s) : 𝔈.D.rad (𝔈.ξ s) = r₁ p ^ p ^ (2 - rot s) :=
  (pow_left_inj₀ (norm_nonneg _) (pow_pos r₁_pos _).le q1_pos.ne').1 ((𝔈.rad_ξ s).trans (by rw [pow_right_comm, r₁_pow, np]))

theorem _root_.ArtinSoluble.L.Loc.Std.norm_hondaQuasiLog_le {x y : TiltCp p} (hy : ‖y‖ = r₁ p ^ (p : ℝ)) (h : ‖x‖ ≤ ‖y‖) : ‖HondaQuasiLog x‖ ≤ ‖HondaQuasiLog y‖ := by
  have p1 := p1 (p := p)
  have W := window hy p1.le (by nlinarith)
  have y1 : ‖y‖ < 1 := hy ▸ Real.rpow_lt_one r₁_pos.le r₁_lt pR0
  rw [neq (a := HondaQuasiLog y) (b := sharp y), norm_sharp]
  · exact Ser.hasSum_norm_le (hasSum_hondaQuasiLog (h.trans_lt y1)) (norm_nonneg _) fun i =>
      le_trans (by rw [norm_mul, norm_mul, norm_sharp, norm_sharp, norm_frobeniusIterate, norm_frobeniusIterate]; gcongr) (W i).1
  refine Ser.hasSum_norm_lt ((hasSum_hondaQuasiLog y1).sub (hasSum_ite_eq 0 (sharp y))) fun i => ?_
  by_cases a : i = 0
  · simpa [a, hy] using pow_pos (r₁_pos (p := p)) p
  rw [if_neg a, sub_zero, norm_sharp]
  rcases ne_or_eq i 1 with b | rfl
  · exact (W i).2 a b
  rw [norm_mul, norm_sharp, norm_frobenius_two_mul hy, norm_zpow, ← r₁_rpow, ← Real.rpow_mul_intCast r₁_pos.le, ← Real.rpow_add r₁_pos, hy, r₁_lt_iff]
  simp; nlinarith [four (p := p)]

theorem norm_coord_not (s) {k : Q2 p} (k0 : k ≠ 0) :
    (𝔈.D.rad x ≤ 𝔈.D.rad (k • 𝔈.ξ s) → ‖𝔈.coord s (!s) x‖ ≤ ‖k‖) ∧ (𝔈.D.rad x = 𝔈.D.rad (k • 𝔈.ξ s) → ‖𝔈.coord s (!s) x‖ = ‖k‖) := by
  have key x y (hy : 𝔈.D.rad y = 𝔈.D.rad (k • 𝔈.ξ s)) (h : 𝔈.D.rad x ≤ 𝔈.D.rad y) : ‖𝔈.coord s (!s) x‖ ≤ ‖𝔈.coord s (!s) y‖ := by
    have e x : 𝔈.coord s (!s) x = 𝔈.per s (!s) * e2 (!s) k * p ^ (rot (!s) : ℤ) * HondaQuasiLog (frobeniusZPow p (-rot (!s)) (co 𝔈.D (k⁻¹ • x) ())) := by
      rw [mul_assoc, ← Lg_frobenius_even, frobenius_frobenius, two_mul, add_neg_cancel_right, ← quasiLog_eq_hondaQuasiLog, mul_assoc, ← 𝔈.q_smul, smul_inv_smul₀ k0, coord]
    have R := 𝔈.rad_smul_rpow (inv_ne_zero k0)
    rw [e, e, norm_mul _ (HondaQuasiLog _), norm_mul _ (HondaQuasiLog _)]
    refine mul_le_mul_of_nonneg_left (norm_hondaQuasiLog_le ?_ ?_) (norm_nonneg _) <;> simp only [norm_frobeniusIterate, ← rad_unit]
    · rw [R, hy, ← R, inv_smul_smul₀ k0, rad_ξ_eq, ← Real.rpow_natCast_mul r₁_pos.le]
      congr 1; cases s <;> simp [sq]
    · have : 0 ≤ 𝔈.D.rad x := norm_nonneg _
      rw [R, R]; gcongr
  rw [show ‖k‖ = ‖𝔈.coord s (!s) (k • 𝔈.ξ s)‖ by rw [coord_smul_ξ, if_neg (by simp), LF.norm_emb]]
  exact ⟨key _ _ rfl, fun h => (key _ _ rfl h.le).antisymm (key _ _ h h.ge)⟩

theorem _root_.ArtinSoluble.L.Loc.Std.norm_root_sub_one {ζ : PadicAlgCl p} {n : ℕ} (h : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    ‖ζ - 1‖ ^ (p ^ n * (p - 1)) = (p : ℝ)⁻¹ := by
  have le {a b : PadicAlgCl p} (h : IsPrimitiveRoot a (p ^ (n + 1))) (k : IsPrimitiveRoot b (p ^ (n + 1))) : ‖b - 1‖ ≤ ‖a - 1‖ := by
    obtain ⟨i, -, rfl⟩ := h.eq_pow_of_pow_eq_one k.pow_eq_one
    simpa using norm_pow_sub_pow_le₂ (h.isOfFinOrder (NeZero.ne _)).norm_eq_one.le norm_one.le i
  rw [← LF.norm_p p (PadicAlgCl p), ← Polynomial.eval_one_cyclotomic_prime_pow (p := p) n, Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots h,
    Polynomial.eval_prod, norm_prod, ← Nat.totient_prime_pow_succ hp.1, ← h.card_primitiveRoots, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun b hb => ?_
  have k := isPrimitiveRoot_of_mem_primitiveRoots hb
  simpa [norm_sub_rev 1 b] using (le k h).antisymm (le h k)

end ArtinSoluble.L.Loc.Curve
