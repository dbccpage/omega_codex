import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part22

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup KillingClassForms)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition RotatesByRootOfOrder IsFixedClass ClassHasFormWithBound IsTameInertialTrivialOnProP E0)
open ProPGrothendieck.MotivicMarkedExtensions.T1.G (HasOrderPrimeToP StabilisesSubgroupJointly IsTameStep IsInjectiveModPOn IsInertiaFrame)
open ProPGrothendieck.MotivicMarkedExtensions.T1.H (NormalizedValueCondition LiesOverDiscBoundary comapRingAut)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {w : AbsoluteValue F ℝ} (n : NormalizedValueCondition p w) {I : Type} (S : Finset I) {x y : I → F}
include n
theorem valuation_prod_sub_prod_lt_one₂ (h : ∀ i, w (x i) ≤ 1 ∧ w (x i - y i) < 1) : w (∏ i ∈ S, x i) ≤ 1 ∧ w (∏ i ∈ S, x i - ∏ i ∈ S, y i) < 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S o i =>
    have e : w (y a) ≤ 1 := by simpa using (H.val_sub_le_max n (x a) (x a - y a)).trans (max_le (h a).1 (h a).2.le)
    rw [Finset.prod_insert o, Finset.prod_insert o, ← sub_add_sub_cancel _ (y a * ∏ i ∈ S, x i), ← sub_mul, ← mul_sub]
    exact ⟨(map_mul w _ _).trans_le (mul_le_one₀ (h a).1 (w.nonneg _) i.1), (n.1 _ _).trans_lt (max_lt ((map_mul w _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (w.nonneg _) (h a).2 i.1))
      ((map_mul w _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right e (w.nonneg _) i.2)))⟩
theorem valuation_sum_pow_sub_sum_lt_one (k : ℕ) (h : ∀ i, w (x i) ≤ 1 ∧ w (x i ^ p ^ k - y i) < 1) : w (∑ i ∈ S, x i) ≤ 1 ∧ w ((∑ i ∈ S, x i) ^ p ^ k - ∑ i ∈ S, y i) < 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp.out.ne_zero]
  | insert a S o i =>
    rw [Finset.sum_insert o, Finset.sum_insert o]
    refine ⟨(n.1 _ _).trans (max_le (h a).1 i.1), lt_of_eq_of_lt (congrArg w (by ring)) ((n.1 _ _).trans_lt (max_lt ((T.L.abv_add_pow_prime_pow_sub_le (p := p) n.1 (h a).1 i.1 k).trans_lt (H.val_prime_pos_and_lt_one n).2) ((n.1 _ _).trans_lt (max_lt (h a).2 i.2))))⟩
end
theorem u2_of (xa : GoodReductionTowerFrames.FrameAuxiliaryStatement) (gm : GoodReductionTowerFrames.SectionAuxiliaryStatement) : U2 := by
  intro q
  obtain ⟨c, c1, gm⟩ := gm q 1 (1 / 2) (by norm_num)
  refine ⟨max c 0, max_lt c1 one_pos, ?_⟩
  rintro p hp X ζ hζ rfl J _ s N U κ κ' κ₂ a n h b fv k1 k2 k3 k4 H
  obtain ⟨k3, k0⟩ := max_lt_iff.1 k3
  have nv : ∀ j, NormalizedValueCondition p (cv X (s j)) := fun j => (exists_element_for_conjugate_value (s j)).elim fun _ y => y.1
  have an : ∀ {R}, GoodReductionTowerFrames.ForallFrameAtFinitelyManyValues R → ∀ r > (0 : ℝ), R p X J (cv X ∘ s) ζ (fun _ => r) N U.toSubgroup := fun o r r0 => o p X J _ ζ _ N U hζ fv.1 fv.2.1 fv.2.2.1 fv.2.2.2.1 fun j => ⟨nv j, r0, (fv.2.2.2.2 j).2, (fv.2.2.2.2 j).1⟩
  have p1 := Nat.sub_add_cancel hp.out.pos
  obtain ⟨z1, z2⟩ := mul_ne_zero_iff.1 (k4 ▸ pow_ne_zero p (norm_pos_iff.1 k0))
  replace z2 := ne_zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt) z2
  have st : ∀ {κ : Qb p} {h}, κ ≠ 0 → ‖κ‖ ≤ 1 → ScaledRootIsLeadingTerm X ζ s N U.toSubgroup κ a h → ∃ x, κ • x ∈ KillingClassForms X.T (cv X ∘ s) X.D ζ (fun _ => 1) N N U.toSubgroup (1 / 2) ∧ ∀ j, cv X (s j) (x ^ p ^ a) ≤ 1 ∧ cv X (s j) (x ^ p ^ a - h) < 1 := by
    rintro κ h z o ⟨μ, m, e⟩
    have z' := norm_pos_iff.2 z
    obtain ⟨μ', ⟨O, f, a1, a2, a3, a4⟩, a5⟩ := ((an xa _ z' 1 one_pos _ rfl).2 μ m).2.2.2 le_rfl (1 / 2) (by norm_num)
    obtain ⟨x, rfl⟩ : ∃ x, κ • x = μ' := ⟨_, smul_inv_smul₀ z μ'⟩
    refine ⟨x, ⟨O, f, a1, a2, a3, fun j => ⟨(a4 j).1.trans o, leafData_mono_radius (a4 j).2 (mul_le_mul_of_nonneg_left o (by norm_num))⟩⟩, fun j => ?_⟩
    obtain ⟨u, v⟩ := nonarch_le_and_pow_sub_pow_lt (nv j).1 (m.choose_spec.choose_spec.2.2.2 j).1 (one_mul ‖κ‖ ▸ a5 j) (p ^ a)
    have := ((nv j).1 _ _).trans_lt (max_lt v (e j))
    rw [sub_add_sub_cancel, _root_.smul_pow, ← smul_sub, abv_smul_eq_norm_mul_of_Nv (nv j), norm_pow, mul_lt_iff_lt_one_right (pow_pos z' _)] at this
    rw [abv_smul_eq_norm_mul_of_Nv (nv j), mul_le_iff_le_one_right z'] at u
    exact ⟨map_pow (cv X (s j)) x _ ▸ pow_le_one₀ ((cv X (s j)).nonneg _) u, this⟩
  choose x x1 x2 using fun i => st z1 k1 (H i).1
  choose y y1 y2 using fun i j => st z2 k2 ((H i).2 j)
  let e : Fin (p ^ 1) ≃ Fin (p - 1 + 1) := finCongr (by rw [p1, pow_one])
  obtain ⟨μ, ⟨O, f, a1, a2, a3, a4⟩, a5⟩ := (an gm 1 one_pos rfl).2 n (fun i k => Fin.cons (α := fun _ => X.T.KK) (κ • x i) (κ' • y i ·) (e k)) fun i k => Fin.cases (motive := fun k => Fin.cons (α := fun _ => X.T.KK) (κ • x i) (κ' • y i ·) k ∈ _) (x1 i) (y1 i) (e k)
  have key := fun j => valuation_sum_pow_sub_sum_lt_one (nv j) Finset.univ a (x := fun i => x i * ∏ k, y i k) (y := fun i => h i * ∏ k, b i k) fun i => by
    have := valuation_prod_sub_prod_lt_one₂ (nv j) Finset.univ (x := Fin.cons (α := fun _ => X.T.KK) (x i ^ p ^ a) (y i · ^ p ^ a)) (y := Fin.cons (α := fun _ => X.T.KK) (h i) (b i)) (Fin.cases (x2 i j) (y2 i · j))
    rw [Fin.prod_cons, Fin.prod_cons, Finset.prod_pow, ← mul_pow] at this
    exact ⟨(pow_le_one_iff_of_nonneg ((cv X (s j)).nonneg _) (NeZero.ne _)).1 (map_pow (cv X (s j)) _ _ ▸ this.1), this.2⟩
  have R0 := pow_pos k0 p
  have fin := fun j => nonarch_le_and_pow_sub_pow_lt (nv j).1 (x := μ ^ p) (y := κ₂ ^ p • ∑ i, x i * ∏ k, y i k) (r := ‖κ₂‖ ^ p) (by rw [abv_smul_eq_norm_mul_of_Nv (nv j), norm_pow]; exact mul_le_of_le_one_right R0.le (key j).1) (by
    have := a5 j
    simp only [e.prod_comp (Fin.cons (α := fun _ => X.T.KK) _ _), Fin.prod_cons, Finset.prod_smul, Finset.prod_const, Finset.card_fin, smul_mul_smul_comm, ← k4, ← Finset.smul_sum, mul_one] at this
    rw [pow_one] at this
    exact this.trans_lt (pow_lt_pow_left₀ k3 (((cv X (s j)).nonneg _).trans ((an gm 1 one_pos rfl).1 j)) hp.out.ne_zero)) (p ^ a)
  refine ⟨μ, ⟨O, f, a1, a2, a3, fun j => ⟨le_of_pow_le_pow_left₀ hp.out.ne_zero k0.le (map_pow (cv X (s j)) μ p ▸ (fin j).1), leafData_mono_radius (a4 j).2 (by simpa using k3.le)⟩⟩, fun j => ?_⟩
  rw [pow_succ', pow_mul, pow_mul, pow_mul, ← sub_add_sub_cancel _ ((κ₂ ^ p • ∑ i, x i * ∏ k, y i k) ^ p ^ a)]
  refine ((nv j).1 _ _).trans_lt (max_lt (fin j).2 ?_)
  rw [_root_.smul_pow, ← smul_sub, abv_smul_eq_norm_mul_of_Nv (nv j), norm_pow, norm_pow]
  exact mul_lt_of_lt_one_right (pow_pos R0 _) (key j).2
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
