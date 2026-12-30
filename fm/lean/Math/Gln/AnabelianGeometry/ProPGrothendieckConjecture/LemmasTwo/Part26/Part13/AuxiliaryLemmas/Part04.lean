import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.CharacterRootsTransfer

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup KillingClassForms)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [Field F] {v : AbsoluteValue F ℝ} {K K' : ℝ} {x y z x' y' : F}
def HasBoundedLeadingTerm (v : AbsoluteValue F ℝ) (K : ℝ) (x y : F) : Prop := v (x - y) < K ∧ v y ≤ K
theorem hasBoundedLeadingTerm_refl (h : v y ≤ K) (k : 0 < K) : HasBoundedLeadingTerm v K y y := ⟨by simpa using k, h⟩
theorem finset_prod_mem_submodule_pow_mul_card {I : Type} {M : Submodule ℤ F} {E : ℕ} {f : I → F} (s : Finset I) (h : ∀ i, f i ∈ M ^ E) : ∏ i ∈ s, f i ∈ M ^ (E * s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Submodule.one_le.1 (le_refl (1 : Submodule ℤ F))
  | insert a s o ih => rw [Finset.prod_insert o, Finset.card_insert_of_notMem o, mul_add, mul_one, pow_add, mul_comm (f a)]; exact Submodule.mul_mem_mul ih (h a)
theorem u1_det {M : Submodule ℤ F} {E j : ℕ} {A : Matrix (Fin j) (Fin j) F} (h : ∀ i k, A i k ∈ M ^ E) : A.det ∈ M ^ (E * j) := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by
    rw [Units.smul_def]
    exact Submodule.smul_mem _ _ (by simpa using finset_prod_mem_submodule_pow_mul_card Finset.univ fun i => h (σ i) i)
theorem u1_up {M : Submodule ℤ F} {a b : ℕ} (o : 1 ∈ M) (l : a ≤ b) (h : x ∈ M ^ a) : x ∈ M ^ b := pow_le_pow_right' (Submodule.one_le.2 o) l h
theorem u1_sum {M : Submodule ℤ F} {a : ℕ} (a0 : a ≠ 0) (h : x ∈ M ^ a) : ∃ (n : ℕ) (ξ : Fin n → Fin a → F), (∀ i k, ξ i k ∈ M) ∧ x = ∑ i, ∏ k, ξ i k := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero a0
  rw [Submodule.pow_eq_span_pow_set] at h
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 h
  choose f hf using fun i => Set.mem_pow.1 (g i).2
  refine ⟨n, fun i => Fin.cons (c i • (f i 0).1) fun k => f i k.succ, fun i k => ?_, Finset.sum_congr rfl fun i _ => ?_⟩
  · exact k.cases (M.smul_mem _ (f i 0).2) fun k => (f i k.succ).2
  · rw [← hf, List.prod_ofFn, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [mul_assoc]
variable (n : IsNonarchimedean v)
include n
theorem u1_le (h : HasBoundedLeadingTerm v K x y) : v x ≤ K := by
  have := n (x - y) y
  rw [sub_add_cancel] at this
  exact this.trans (max_le h.1.le h.2)
theorem u1_tr (h : HasBoundedLeadingTerm v K x y) (h' : HasBoundedLeadingTerm v K y z) : HasBoundedLeadingTerm v K x z := ⟨by rw [← sub_add_sub_cancel _ y]; exact (n _ _).trans_lt (max_lt h.1 h'.1), h'.2⟩
theorem u1_mul (h : HasBoundedLeadingTerm v K x y) (h' : HasBoundedLeadingTerm v K' x' y') : HasBoundedLeadingTerm v (K * K') (x * x') (y * y') := by
  have k : 0 < K := (v.nonneg _).trans_lt h.1
  have k' : 0 < K' := (v.nonneg _).trans_lt h'.1
  refine ⟨?_, by rw [map_mul]; exact mul_le_mul h.2 h'.2 (v.nonneg _) k.le⟩
  rw [show x * x' - y * y' = (x - y) * x' + y * (x' - y') by ring]
  refine (n _ _).trans_lt (max_lt ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_mul_of_nonneg_left (u1_le n h') (v.nonneg _)).trans_lt (mul_lt_mul_of_pos_right h.1 k')
  · exact (mul_le_mul_of_nonneg_right h.2 (v.nonneg _)).trans_lt (mul_lt_mul_of_pos_left h'.1 k)
theorem u1_prod {I : Type} {K : I → ℝ} {x y : I → F} (s : Finset I) (h : ∀ i ∈ s, HasBoundedLeadingTerm v (K i) (x i) (y i)) : HasBoundedLeadingTerm v (∏ i ∈ s, K i) (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasBoundedLeadingTerm_refl (v := v) (y := 1) (by simp) one_pos
  | insert a s o ih => simp only [Finset.prod_insert o]; exact u1_mul n (h a (by simp)) (ih fun i m => h i (by simp [m]))
theorem u1_pow (h : HasBoundedLeadingTerm v K x y) (a : ℕ) : HasBoundedLeadingTerm v (K ^ a) (x ^ a) (y ^ a) := by simpa using u1_prod n (Finset.range a) fun _ _ => h
theorem u1_inv (h : v (x - y) < 1) (o : v y = 1) : v x = 1 ∧ HasBoundedLeadingTerm v 1 x⁻¹ y⁻¹ := by
  have e : v x = 1 := le_antisymm (u1_le n ⟨h, o.le⟩) (by
    have := n x (-(x - y))
    rw [v.map_neg, show x + -(x - y) = y by ring, o] at this
    exact (le_max_iff.1 this).resolve_right h.not_ge)
  have x0 : x ≠ 0 := fun a => by simp [a] at e
  have y0 : y ≠ 0 := fun a => by simp [a] at o
  refine ⟨e, ?_, by simp [o]⟩
  rw [inv_sub_inv x0 y0, map_div₀, map_mul, e, o, v.map_sub]
  simpa using h
theorem hasBoundedLeadingTerm_pow_of_approx_roots {p : ℕ} (p0 : p ≠ 0) {g : ℕ → F} (g0 : v (g 0) ≤ 1) (h : ∀ i, v (g i) ≤ 1 → v (g (i + 1) ^ p - g i) < 1) (i : ℕ) : v (g i) ≤ 1 ∧ HasBoundedLeadingTerm v 1 (g i ^ p ^ i) (g 0) := by
  induction i with
  | zero => exact ⟨g0, by simpa using hasBoundedLeadingTerm_refl g0 one_pos⟩
  | succ i ih =>
    have a : HasBoundedLeadingTerm v 1 (g (i + 1) ^ p) (g i) := ⟨h i ih.1, ih.1⟩
    exact ⟨(pow_le_one_iff_of_nonneg (v.nonneg _) p0).1 (by simpa using u1_le n a), u1_tr n (by simpa [pow_succ', pow_mul] using u1_pow n a (p ^ i)) ih.2⟩
end
variable {p : ℕ} [hp : Fact p.Prime]
theorem u1_ev {c K : ℝ} (c0 : 0 ≤ c) (c1 : c < 1) (k : 0 < K) : ∀ᶠ n in atTop, c ^ p ^ n < K :=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one c0 c1).comp (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt)).eventually (gt_mem_nhds k)
open Polynomial in
theorem u1_n {s : ℕ} {ζ : Qb p} (h : IsPrimitiveRoot ζ (p ^ (s + 1))) : ‖1 - ζ‖ ^ (p ^ (s + 1)).totient = ‖(p : Qb p)‖ := by
  have n0 := pow_pos hp.1.pos (s + 1)
  have : NeZero (p ^ (s + 1)) := ⟨n0.ne'⟩
  have le : ∀ {a b : Qb p}, IsPrimitiveRoot a (p ^ (s + 1)) → IsPrimitiveRoot b (p ^ (s + 1)) → ‖1 - b‖ ≤ ‖1 - a‖ := fun {a b} u v => by
    obtain ⟨i, -, rfl⟩ := u.eq_pow_of_pow_eq_one v.pow_eq_one
    exact i.rec (by simp) fun i ih => (congrArg norm (by rw [pow_succ]; ring)).trans_le ((IsUltrametricDist.norm_add_le_max (1 - a) (a * (1 - a ^ i))).trans (max_le le_rfl (by rwa [norm_mul, (u.isOfFinOrder n0.ne').norm_eq_one, one_mul])))
  rw [← eval_one_cyclotomic_prime_pow (R := Qb p) s, cyclotomic_eq_prod_X_sub_primitiveRoots h, eval_prod, norm_prod, ← h.card_primitiveRoots, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun a m => by simpa using (le ((mem_primitiveRoots n0).1 m) h).antisymm (le h ((mem_primitiveRoots n0).1 m))
section
variable {θ : Qb p} (t : IsPrimitiveRoot θ (p ^ 1))
include t
theorem u1_t0 : 0 < ‖θ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 (t.ne_one (by simpa using hp.out.one_lt)))
theorem u1_z {s : ℕ} {ζ : Qb p} (h : IsPrimitiveRoot ζ (p ^ (s + 1))) : ‖ζ - 1‖ ^ p ^ (s + 1) = ‖θ - 1‖ ^ p := by
  have := (u1_n h).trans (u1_n (s := 0) t).symm
  rw [Nat.totient_prime_pow_succ hp.out, Nat.totient_prime_pow_succ hp.out, pow_mul, pow_zero, one_mul, pow_left_inj₀ (by positivity) (norm_nonneg _) (Nat.sub_ne_zero_of_lt hp.out.one_lt)] at this
  rw [pow_succ, pow_mul, norm_sub_rev, this, norm_sub_rev]
theorem u1_nz {k : ℕ} (k0 : k ≠ 0) : ∃ B ≥ 1, ∀ᶠ n in atTop, ∀ z : Qb p, IsPrimitiveRoot z (p ^ n) → ‖z ^ k - 1‖ ^ p ^ n = ‖θ - 1‖ ^ (p * B) := by
  obtain ⟨s, k, o, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd k0 p hp.out.ne_one
  refine ⟨p ^ s, pow_pos hp.out.pos s, (eventually_ge_atTop (s + 1)).mono fun n l z h => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 + s := ⟨n - (s + 1), by omega⟩
  have := (h.pow (pow_pos hp.out.pos _) (a := p ^ s) (b := p ^ (i + 1)) (by ring)).pow_of_coprime k ((hp.out.coprime_iff_not_dvd.2 o).symm.pow_right _)
  rw [pow_add, pow_mul ‖_‖, pow_mul z, u1_z t this, pow_mul]
theorem eventually_norm_vandermonde_det_primitiveRoot_pow {N : ℕ} (N0 : N ≠ 0) (j : ℕ) : ∃ B ≥ (j + 1).choose 2, ∀ᶠ n in atTop, ∀ z : Qb p, IsPrimitiveRoot z (p ^ n) →
    ‖(Matrix.vandermonde fun i : Fin (j + 1) => (z ^ N) ^ i.1).det‖ ^ p ^ n = ‖θ - 1‖ ^ (p * B) := by
  choose B b1 b2 using fun i k : Fin (j + 1) => u1_nz t (mul_ne_zero N0 (Nat.succ_ne_zero (k - i - 1)))
  refine ⟨∑ i, ∑ k ∈ Finset.Ioi i, B i k, le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => b1 i k),
    (eventually_all.2 fun i => eventually_all.2 (b2 i)).mono fun n o z h => ?_⟩
  · simp only [Finset.sum_const, Fin.card_Ioi, smul_eq_mul, mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun i => j + 1 - 1 - i), Finset.sum_range_reflect (fun i => i), Finset.sum_range_id, Nat.choose_two_right]
  simp only [Matrix.det_vandermonde, norm_prod, ← Finset.prod_pow, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k m => ?_
  have l : i.1 < k.1 := (Finset.mem_Ioi (a := i)).1 m
  rw [← o i k z h, show (z ^ N) ^ k.1 - (z ^ N) ^ i.1 = (z ^ N) ^ i.1 * (z ^ (N * (k.1 - i.1 - 1).succ) - 1) by
    rw [mul_sub, mul_one, pow_mul, ← pow_add]; congr 2; omega, norm_mul, norm_pow, norm_pow, (h.isOfFinOrder (pow_pos hp.out.pos n).ne').norm_eq_one, one_pow, one_pow, one_mul]
end
theorem mem_frame_set_mono {X : Fr p} {J : Type} {v : J → AbsoluteValue X.T.KK ℝ} {ζ} {r r' : J → ℝ} {N U : Subgroup X.P} {c c' : ℝ} {ξ} (h : ξ ∈ KillingClassForms X.T v X.D ζ r N N U c)
    (l : ∀ j, v j ξ ≤ r j → v j ξ ≤ r' j ∧ c * r j ≤ c' * r' j) : ξ ∈ KillingClassForms X.T v X.D ζ r' N N U c' :=
  let ⟨O, e, a, b, k, o⟩ := h; ⟨O, e, a, b, k, fun j => ⟨(l j (o j).1).1, leafData_mono_radius (o j).2 (l j (o j).1).2⟩⟩
theorem u1_gm (xa : GoodReductionTowerFrames.FrameAuxiliaryStatement) (gm : GoodReductionTowerFrames.SectionAuxiliaryStatement) (q l : ℕ) {c₀ : ℝ} (c0 : 0 < c₀) (c1 : c₀ < 1) : ∃ c, 0 ≤ c ∧ c < 1 ∧ GoodReductionTowerFrames.ForallFrameAtFinitelyManyValues fun p _ X _ v ζ r N U => p = q → ∀ m, ∃ M : Submodule ℤ X.T.KK,
    (∀ ξ, ξ ∈ M ↔ m * ξ ∈ KillingClassForms X.T v X.D ζ r N N U c₀) ∧ ∀ R ∈ M ^ p ^ l, ∀ (k : ℝ) n y, (∀ j, c * r j < k ∧ HasBoundedLeadingTerm (v j) (k ^ p ^ (l + n)) ((m ^ p ^ l * R) ^ p ^ n) y) →
      ∃ μ ∈ KillingClassForms X.T v X.D ζ (fun _ => k) N N U 1, ∀ j, v j (μ ^ p ^ (l + n) - y) < k ^ p ^ (l + n) := by
  obtain ⟨c, c2, G⟩ := gm q l c₀ c1
  refine ⟨max c 0, le_max_right _ _, max_lt c2 one_pos, fun p hp X J _ v ζ r N U z a1 a2 a3 a4 a5 e m => ?_⟩
  obtain ⟨x0, x1⟩ := xa p X J v ζ r N U z a1 a2 a3 a4 a5 c₀ c0 _ rfl
  obtain ⟨g1, g2⟩ := G p X J v ζ r N U z a1 a2 a3 a4 a5 e
  have p0 : ∀ i, p ^ i ≠ 0 := fun i => (pow_pos hp.out.pos i).ne'
  refine ⟨(AddSubgroup.ofSub {ξ | m * ξ ∈ KillingClassForms X.T v X.D ζ r N N U c₀} ⟨0, by simpa using x0⟩ fun a u b w => by
    simpa [mul_sub, ← sub_eq_add_neg] using (x1 _ u).2.1 _ w).toIntSubmodule, fun ξ => .rfl, fun R o k n y h => ?_⟩
  obtain ⟨s, ξ, a, rfl⟩ := u1_sum (p0 l) o
  obtain ⟨μ, b, d⟩ := g2 s (fun i k => m * ξ i k) a
  have A : ∀ j, 0 < k ∧ c * r j < k ∧ HasBoundedLeadingTerm (v j) (k ^ p ^ l) (μ ^ p ^ l) (m ^ p ^ l * ∑ i, ∏ k, ξ i k) := fun j => by
    have c3 : 0 ≤ c := ((v j).nonneg _).trans (g1 j)
    have c4 := mul_nonneg c3 (a5 j).2.1.le
    have c5 : c * r j < k := by simpa [c3] using (h j).1
    have k0 := c4.trans_lt c5
    refine ⟨k0, c5, lt_of_le_of_lt ?_ ((d j).trans_lt (pow_lt_pow_left₀ c5 c4 (p0 l))), ?_⟩
    · simp [Finset.mul_sum, Finset.prod_mul_distrib]
    · have := u1_le (a5 j).1.1 (h j).2
      rwa [map_pow, pow_add, pow_mul, pow_le_pow_iff_left₀ ((v j).nonneg _) (by positivity) (p0 n)] at this
  refine ⟨μ, mem_frame_set_mono b fun j _ => ⟨?_, by simpa using (A j).2.1.le⟩, fun j => (u1_tr (a5 j).1.1 ?_ (h j).2).1⟩
  · have := u1_le (a5 j).1.1 (A j).2.2
    rwa [map_pow, pow_le_pow_iff_left₀ ((v j).nonneg _) (A j).1.le (p0 l)] at this
  · simpa only [pow_add, pow_mul] using u1_pow (a5 j).1.1 (A j).2.2 (p ^ n)
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
