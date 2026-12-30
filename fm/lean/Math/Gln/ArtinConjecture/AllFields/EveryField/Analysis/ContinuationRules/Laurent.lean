import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Statement
noncomputable section
namespace ArtinAllFields.EF.An.ContinuationRules
open Filter Topology IsUltrametricDist
open scoped BoundedContinuousFunction
variable (A : Type) [NormedCommRing A]

def boundedLaurentSubmodule : Submodule A (ℤ →ᵇ A) where
  carrier := {c | Tendsto c atBot (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := ZeroAtFilter.add
  smul_mem' a _ := ZeroAtFilter.smul a
def BoundedLaurentSeries : Type := boundedLaurentSubmodule A

namespace BoundedLaurentSeries
variable {A} {C C' : Type} [NormedField C] [NormedAlgebra C A] [NormedField C'] [NormedAlgebra C' A]
instance : NormedAddCommGroup (BoundedLaurentSeries A) := inferInstanceAs (NormedAddCommGroup (boundedLaurentSubmodule A))
instance instNormedSpace : NormedSpace C (BoundedLaurentSeries A) := inferInstanceAs (NormedSpace C (boundedLaurentSubmodule A))
variable (x y : BoundedLaurentSeries A) (k : ℤ)
def co : A := x.1 k
@[ext] theorem ext (h : ∀ k, x.co k = y.co k) : x = y := Subtype.ext (BoundedContinuousFunction.ext h)
@[simp] theorem co_add : (x + y).co k = x.co k + y.co k := rfl
@[simp] theorem co_zero : (0 : BoundedLaurentSeries A).co k = 0 := rfl
@[simp] theorem co_smul (c : C) : (c • x).co k = c • x.co k := rfl
theorem norm_le {M} : ‖x‖ ≤ M ↔ ∀ k, ‖x.co k‖ ≤ M := BoundedContinuousFunction.norm_le_of_nonempty (f := x.1)
theorem le_norm : ‖x.co k‖ ≤ ‖x‖ := x.norm_le.1 le_rfl k
def mk (c : ℤ → A) (M) (b : ∀ k, ‖c k‖ ≤ M) (h : Tendsto c atBot (𝓝 0)) : BoundedLaurentSeries A := ⟨.ofNormedAddCommGroupDiscrete c M b, h⟩
def const (a : A) : BoundedLaurentSeries A := mk (fun k => if k = 0 then a else 0) ‖a‖ (fun k => by split_ifs <;> simp)
  (tendsto_nhds_of_eventually_eq ((eventually_ne_atBot 0).mono fun _ h => if_neg h))
@[simp] theorem co_const (a : A) : (const a).co k = if k = 0 then a else 0 := rfl
instance instIsScalarTower [SMul C' C] [IsScalarTower C' C A] : IsScalarTower C' C (BoundedLaurentSeries A) := ⟨fun _ _ _ => by ext; simp⟩

theorem small (M : ℝ) {ε : ℝ} (h : 0 < ε) : ∀ᶠ k in atBot, ‖x.co k‖ * M < ε :=
  ((Tendsto.norm (x.2 : Tendsto x.co _ _)).mul_const M).eventually_lt_const (by simpa)
theorem small₂ {ε : ℝ} (h : 0 < ε) : ∃ L, ∀ i j, i < L ∨ j < L → ‖x.co i * y.co j‖ < ε := by
  obtain ⟨L, H⟩ := eventually_atBot.1 ((x.small ‖y‖ h).and (y.small ‖x‖ h))
  refine ⟨L, fun i j l => l.elim (fun l => (norm_mul_le_of_le le_rfl (y.le_norm j)).trans_lt (H i l.le).1) fun l => ?_⟩
  rw [mul_comm]; exact (norm_mul_le_of_le le_rfl (x.le_norm i)).trans_lt (H j l.le).2

variable [IsUltrametricDist A]
instance : IsUltrametricDist (BoundedLaurentSeries A) := isUltrametricDist_of_forall_norm_add_le_max_norm fun x y =>
  (norm_le _).2 fun k => (norm_add_le_max (x.co k) _).trans (max_le_max (x.le_norm k) (y.le_norm k))

theorem norm_tsum_lt {f : ℤ → A} {ε} (h : ∀ i, ‖f i‖ < ε) : ‖∑' i, f i‖ < ε := mem_ball_zero_iff.1 <|
  tsum_mem (s := ball_openAddSubgroup A ((norm_nonneg _).trans_lt (h 0))) (OpenAddSubgroup.isClosed _) fun i => mem_ball_zero_iff.2 (h i)
theorem conv_le (k : ℤ) : ‖∑' i, x.co i * y.co (k - i)‖ ≤ ‖x‖ * ‖y‖ := norm_tsum_le_of_forall_le fun _ => norm_mul_le_of_le (x.le_norm _) (y.le_norm _)

instance instMul : Mul (BoundedLaurentSeries A) := ⟨fun x y => mk _ _ (conv_le x y) <| NormedAddGroup.tendsto_nhds_zero.2 fun _ h =>
  (small₂ x y h).elim fun L H => (eventually_lt_atBot (2 * L)).mono fun k l => norm_tsum_lt fun i => H _ _ (by omega)⟩
theorem co_mul : (x * y).co k = ∑' i, x.co i * y.co (k - i) := rfl
theorem comm : x * y = y * x := by ext k; rw [co_mul, ← (Equiv.subLeft k).tsum_eq]; simp [co_mul, mul_comm]
theorem const_mul (a : A) : (const a * x).co k = a * x.co k := by simp [co_mul]

variable [CompleteSpace A]
instance instCompleteSpace : CompleteSpace (BoundedLaurentSeries A) := IsClosed.completeSpace_coe (s := (boundedLaurentSubmodule A : Set (ℤ →ᵇ A))) (hs := IsSeqClosed.isClosed fun _ _ m h =>
  (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 h).tendsto_of_eventually_tendsto (.of_forall m) tendsto_const_nhds)

theorem summable_of_norm_lt_cofinite {ι : Type} {f : ι → A} (h : ∀ ε > 0, ∃ s : Finset ι, ∀ i ∉ s, ‖f i‖ < ε) : Summable f :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| NormedAddGroup.tendsto_nhds_zero.2 fun ε e => (h ε e).elim fun s => s.eventually_cofinite_notMem.mono
theorem summable : Summable fun i => x.co i * y.co (k - i) := summable_of_norm_lt_cofinite fun _ h =>
  (small₂ x y h).elim fun L H => ⟨.Icc L (k - L), fun i n => H _ _ (by rw [Finset.mem_Icc] at n; omega)⟩
theorem distrib (z) : x * (y + z) = x * y + x * z := by ext; simp only [co_mul, co_add, mul_add]; exact (summable ..).tsum_add (summable ..)

theorem left_comm (z) : x * (y * z) = y * (x * z) := by
  ext k
  simp only [co_mul, ← (summable _ z _).tsum_mul_left]
  refine (Summable.tsum_comm (f := fun i j => x.co i * (y.co j * z.co (k - i - j))) (summable_of_norm_lt_cofinite fun ε h => ?_)).symm.trans
    (tsum_congr fun j => tsum_congr fun i => by rw [mul_left_comm, sub_right_comm])
  obtain ⟨L, H⟩ := eventually_atBot.1 ((x.small (‖y‖ * ‖z‖) h).and ((y.small (‖x‖ * ‖z‖) h).and (z.small (‖x‖ * ‖y‖) h)))
  have le (a : A) (y z : BoundedLaurentSeries A) (j l) := norm_mul_le_of_le (le_refl ‖a‖) (norm_mul_le_of_le (y.le_norm j) (z.le_norm l))
  refine ⟨.Icc L (k - 2 * L) ×ˢ .Icc L (k - 2 * L), fun ⟨i, j⟩ n => ?_⟩
  simp only [Finset.mem_product, Finset.mem_Icc, Function.uncurry] at n ⊢
  obtain l | l | l : i ≤ L ∨ j ≤ L ∨ k - i - j ≤ L := by omega
  · exact (le ..).trans_lt (H _ l).1
  · rw [mul_left_comm]; exact (le ..).trans_lt (H _ l).2.1
  · rw [← mul_rotate']; exact (le ..).trans_lt (H _ l).2.2

instance instNormedCommRing : NormedCommRing (BoundedLaurentSeries A) where
  __ : NormedAddCommGroup (BoundedLaurentSeries A) := inferInstance
  one := const 1
  mul_comm x y := comm x y
  mul_assoc x y z := by rw [comm, left_comm, comm z]
  one_mul x := ext _ _ fun k => (const_mul x k 1).trans (one_mul _)
  mul_one x := (comm ..).trans (ext _ _ fun k => (const_mul x k 1).trans (one_mul _))
  left_distrib x y := distrib x y
  right_distrib x y z := by rw [comm, distrib, comm z, comm z]
  zero_mul _ := by ext; simp [co_mul]
  mul_zero _ := by ext; simp [co_mul]
  norm_mul_le x y := (norm_le _).2 (conv_le x y)

theorem smul_mul (c : C) (x y : BoundedLaurentSeries A) : c • x * y = c • (x * y) := by ext; simp [co_mul, tsum_const_smul'']
instance instNormedAlgebra : NormedAlgebra C (BoundedLaurentSeries A) where
  __ := Algebra.ofModule (smul_mul (C := C) (A := A)) fun c x y => by rw [comm, smul_mul, comm]
  norm_smul_le := norm_smul_le

instance [NormMulClass A] : NormMulClass (BoundedLaurentSeries A) := by
  refine ⟨fun x y => (norm_mul_le x y).antisymm (le_of_forall_gt_imp_ge_of_dense fun δ h => ?_)⟩
  have δ0 := (norm_nonneg _).trans_lt h
  have sup (x : BoundedLaurentSeries A) : ‖x‖ = ⨆ k, ‖x.co k‖ := x.1.norm_eq_iSup_norm
  rw [sup x, Real.iSup_mul_of_nonneg (norm_nonneg _)]
  refine ciSup_le fun i₀ => ?_
  rw [sup y, Real.mul_iSup_of_nonneg (norm_nonneg _)]
  refine ciSup_le fun j₀ => not_lt.1 fun big => ?_
  obtain ⟨L, H⟩ := small₂ x y δ0
  have nat {i j} (h : δ < ‖x.co i‖ * ‖y.co j‖) : (∃ a : ℕ, L + a = i) ∧ ∃ b : ℕ, L + b = j := by
    have := mt (H i j) (by rw [norm_mul]; exact h.not_gt)
    exact ⟨Int.le.dest (by omega), Int.le.dest (by omega)⟩
  obtain ⟨⟨i₀, rfl⟩, j₀, rfl⟩ := nat big
  obtain ⟨r, r1, r0, big⟩ := ((lt_mem_nhds zero_lt_one).and (((by fun_prop : Continuous fun r : ℝ =>
    ‖x.co (L + i₀)‖ * r ^ i₀ * (‖y.co (L + j₀)‖ * r ^ j₀)).tendsto 1).eventually_const_lt (u := δ) (by simpa))).exists_lt
  let F (x : BoundedLaurentSeries A) (i : ℕ) := ‖x.co (L + i)‖ * r ^ i
  have F0 (x i) : 0 ≤ F x i := by positivity
  have top {x i₀} (h : 0 < F x i₀) : ∃ i, (∀ a, F x a ≤ F x i) ∧ ∀ a < i, F x a < F x i := by
    classical
    have t : Tendsto (F x) atTop (𝓝 0) := squeeze_zero (F0 x) (fun i => mul_le_mul_of_nonneg_right (x.le_norm _) (pow_pos r0 i).le)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).const_mul ‖x‖)
    have ex := (continuous_of_discreteTopology (f := F x)).exists_forall_ge' i₀ (by rw [cocompact_eq_atTop]; exact t.eventually_le_const h)
    exact ⟨_, Nat.find_spec ex, fun a l => not_le.1 fun c => Nat.find_min ex l fun b => (Nat.find_spec ex b).trans c⟩
  obtain ⟨i, xi, xs⟩ := top (pos_of_mul_pos_left (δ0.trans big) (F0 ..))
  obtain ⟨j, yj, ys⟩ := top (pos_of_mul_pos_right (δ0.trans big) (F0 ..))
  have big := big.trans_le (mul_le_mul (xi _) (yj _) (F0 ..) (F0 ..))
  have e (a b : ℕ) : F x a * F y b = ‖x.co (L + a)‖ * ‖y.co (L + b)‖ * r ^ (a + b) := by simp only [F]; ring
  have big' := (big.trans_eq (e i j)).trans_le (mul_le_of_le_one_right (by positivity) (pow_le_one₀ r0.le r1.le))
  have s := (summable x y (L + i + (L + j))).tsum_eq_add_tsum_ite (L + i)
  rw [← co_mul, add_sub_cancel_left, ← add_neg_eq_iff_eq_add] at s
  refine ((norm_add_le_max _ _).trans_lt (max_lt (((le_norm _ _).trans_lt h).trans big') ?_)).ne ((congrArg norm s).trans (norm_mul ..))
  rw [norm_neg]
  refine norm_tsum_lt fun a => ?_
  split_ifs with n
  · simpa using δ0.trans big'
  rw [norm_mul]
  refine not_le.1 fun c => ?_
  obtain ⟨⟨a, rfl⟩, b, hb⟩ := nat (big'.trans_le c)
  have : F x i * F y j ≤ F x a * F y b := by rw [e, e, hb, show a + b = i + j by omega]; exact mul_le_mul_of_nonneg_right c (pow_pos r0 _).le
  obtain l | l : a < i ∨ b < j := by omega
  · exact this.not_gt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (xs a l) (yj b) (F0 ..) (pos_of_mul_pos_right (δ0.trans big) (F0 ..)))
  · exact this.not_gt (mul_lt_mul' (xi a) (ys b l) (F0 ..) (pos_of_mul_pos_left (δ0.trans big) (F0 ..)))

variable (C A) in
def incl : A →A[C] BoundedLaurentSeries A :=
  let f : A →ₗ[C] BoundedLaurentSeries A := ⟨⟨const, fun _ _ => by ext; simp [ite_add_ite]⟩, fun _ _ => by ext; simp⟩
  ⟨.ofLinearMap f rfl fun _ _ => by ext; simp [f, const_mul], AddMonoidHomClass.continuous_of_bound f 1 fun a => (norm_le _).2 fun k => by
    by_cases e : k = 0 <;> simp [f, e]⟩
variable (C A) in
def coL : BoundedLaurentSeries A →L[C] A := LinearMap.mkContinuous ⟨⟨(co · k), fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun x => (x.le_norm k).trans (one_mul _).ge

open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing in
open MC (𝕆) in
theorem exists_hom {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [IsCNL R] [Algebra (ArtinSoluble.L.Loc.Z2 p) R] [NormedAlgebra ℂ_[p] A] {ι : R →+* A} (h : IsPt p ι) :
    ∃ f : 𝕆 R →+* BoundedLaurentSeries A, IsPt p f ∧ (∀ a, f (algebraMap R _ a) = const (ι a)) ∧ ∀ k a, (f a).co k = ι (MC.𝕆.coeff k a) := by
  obtain ⟨M, ρ, ρ0, ρ1, H⟩ := h.point
  have sm {ε : ℝ} (h : 0 < ε) : ∃ e : ℕ, ∀ a ∈ maximalIdeal R ^ e, ‖ι a‖ < ε :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one ρ0 ρ1).const_mul M).eventually_lt_const (u := ε) (by simpa)).exists.imp fun e l a m => (H e a m).trans_lt l
  have ev (a : 𝕆 R) := MC.𝕆.exists_iff.1 ⟨a, fun _ => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : 𝕆 R → BoundedLaurentSeries A, ∀ k a, (f a).co k = ι (MC.𝕆.coeff k a) := ⟨fun a => mk (fun k => ι (MC.𝕆.coeff k a)) _ (fun _ => H 0 _ (by simp))
    (NormedAddGroup.tendsto_nhds_zero.2 fun _ h => (sm h).elim fun e s => (ev a e).mono fun _ => s _), fun _ _ => rfl⟩
  have alg (a) : f (algebraMap R _ a) = const (ι a) := by
    ext k; rw [hf, ← MC.𝕆.of_C, MC.𝕆.coeff_of, PowerSeries.coeff_C, co_const]; split_ifs <;> first | omega | simp
  refine ⟨.mk' ⟨⟨f, by have := alg 1; rwa [map_one, map_one] at this⟩, fun a b => ?_⟩ fun a b => by ext k; simp [hf, (MC.𝕆.isLinear_coeff k).1],
    ⟨⟨M, ρ, ρ0, ρ1, fun e a m => (f a).norm_le.2 fun k => ?_⟩, fun z => (alg _).trans ((congrArg const (h.z2 z)).trans ((incl A ℂ_[p]).commutes _))⟩, alg, hf⟩
  · refine ext (f (a * b)) (f a * f b) fun k => (HasSum.tsum_eq (Metric.tendsto_nhds.2 fun ε h => ?_)).symm
    obtain ⟨e, s⟩ := sm h
    obtain ⟨L, hL⟩ := eventually_atBot.1 ((ev a e).and (ev b e))
    refine (eventually_ge_atTop (Finset.Icc L (k - L))).mono fun t le => ?_
    simp only [hf, ← map_mul, ← map_sum, dist_eq_norm', ← map_sub]
    rw [← Finset.sum_sdiff le, sub_add_eq_sub_sub_swap]
    refine s _ (sub_mem (MC.𝕆.coeff_mul (fun i l => (hL i l.le).1) (fun i l => (hL i l.le).2) k) (sum_mem fun i m => ?_))
    rw [Finset.mem_sdiff, Finset.mem_Icc] at m
    obtain l | l : i ≤ L ∨ k - i ≤ L := by have := m.2; omega
    exacts [Ideal.mul_mem_right _ _ (hL _ l).1, Ideal.mul_mem_left _ _ (hL _ l).2]
  · rw [MC.𝕆.maximalIdeal_eq, ← Ideal.map_pow] at m
    rw [hf]; exact H e _ (MC.𝕆.mem_map_iff.1 m k)

end ArtinAllFields.EF.An.ContinuationRules.BoundedLaurentSeries
