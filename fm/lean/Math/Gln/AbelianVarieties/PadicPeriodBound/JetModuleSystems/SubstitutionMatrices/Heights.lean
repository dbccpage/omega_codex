import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.Units
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.Scales

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm FZ)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}
open MumfordTateTateForms.AW MvPolynomial
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {R σ τ : Type} [CommRing R] [Fintype σ] {q w : ℕ} [hq : Fact q.Prime] (N : RingSeminorm R)
theorem le_n1 (p : MvPolynomial τ R) (e) : N (p.coeff e) ≤ n1 N p := by
  rw [n1_eq N p (Finset.subset_insert e _)]
  exact Finset.single_le_sum (f := fun m => N (p.coeff m)) (fun _ _ => apply_nonneg _ _) (Finset.mem_insert_self _ _)
theorem aff_norm (g : ℕ → Matrix σ σ R) (a : ℕ → σ → R) {H : ℝ} (h1 : N 1 ≤ 1) (hH : 1 ≤ H) (h : ∀ r < w, ∀ y, N (a r y) ≤ H ∧ ∀ z, N (g r y z) ≤ H) (e) :
    n1 N (aff w g a (monomial e 1)) ≤ ((card σ + 1) * H) ^ Finsupp.weight (wt q w) e := by
  rw [aff, aeval_monomial, map_one, one_mul]
  refine sn_mono (coeffL1Seminorm _ N) (by rwa [coeffL1Seminorm_one]) _ (wt q w) _ (fun y => le_trans ?_ (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by simp) hH)
    (pow_ne_zero _ hq.out.ne_zero))) e
  refine (map_add_le_add _ _ _).trans ((add_le_add ((coeffNorm_sum_le₂ _ _ _).trans (Finset.sum_le_sum (g := fun _ => H * 1) fun z _ =>
    coeffNorm_mul_le₂ _ (by rw [coeffL1Seminorm_C]; exact (h _ y.2.2 _).2 _) (by rwa [coeffL1Seminorm_X]))) ((coeffL1Seminorm_C _ _).trans_le (h _ y.2.2 _).1)).trans_eq ?_)
  simp [add_mul]
end
namespace Cx
variable {c : Cx A T x} {v : Win c.F}
theorem IsContextWindow.ht (h : c.IsContextWindow v) : ∃ C : ℝ, ∀ᶠ j in c.UU, ∀ e e', (|jet v j ℤ e e'| : ℤ) ≤ Real.exp (C * (c.wt (pw v 1) j * c.τ j)) ∧
    (|gamM v j ℤ e e'| : ℤ) ≤ Real.exp (C * (c.wt (pw v 1) j * c.τ j)) ∧ ∀ (R : Type) [CommRing R] (N : RingSeminorm R) (g : ℕ → BlockAffineMaps n (c.J j) R), N 1 ≤ 1 →
      (∀ r < 2 * k, ∀ y, (∀ z, N ((g r).a y z) ≤ c.Q j ^ (4 * k)) ∧ ∀ z, N ((g r).b y z) ≤ c.Q j ^ (4 * k)) →
      N (affM v j g e e') ≤ Real.exp (C * (c.wt (pw v 1) j * c.τ j)) := by
  refine ⟨2 * (8 * k + 6 : ℕ), ?_⟩
  filter_upwards [h.eventually_windowPower_bounds 1, h.eventually_windowPower_bounds (2 * k), h.wt, c.eventually_logScale_le, (c.J_τ' 2).trans (c.τ_Q 1 |>.mono (.of_forall fun _ => (pow_one _).ge) (.of_forall fun _ => le_rfl)) (4 * (n + 1)),
    c.Q_top.eventually_gt_atTop (2 * k)] with j a a' b d f g e e'
  have Q1 : 1 ≤ c.Q j := by omega
  have Q1' : (1 : ℝ) ≤ c.Q j := Nat.one_le_cast.2 Q1
  have key : ∀ K : ℕ, K ≤ c.Q j ^ (8 * k + 6) → (K : ℝ) ^ Finsupp.weight (MumfordTateTateForms.AW.wt (v j).p.1 (2 * k)) e'.mo ≤
      Real.exp (2 * (8 * k + 6 : ℕ) * (c.wt (pw v 1) j * c.τ j)) := fun K l => by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 l) _).trans ((pow_le_pow_right₀ (Nat.one_le_cast.2 (Nat.one_le_pow _ _ Q1))
      (e'.wt_le.trans_eq (b.2.trans b.1.symm))).trans ?_)
    rw [Nat.cast_pow, ← pow_mul, ← Real.exp_log (zero_lt_one.trans_le Q1'), ← Real.exp_nat_mul, Nat.cast_mul]
    exact Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left d (by positivity)).trans_eq (by ring))
  have cd : card (c.SecondLevelIndexType j) + 1 ≤ c.Q j ^ 1 := by
    simp only [card_prod, card_option, Fintype.card_fin, pow_one]; nlinarith
  have q2 : (v j).p.1 ≤ c.Q j ^ 2 := by simpa using a.2.2
  have N1 : normRingSeminorm ℤ 1 ≤ 1 := (norm_one (α := ℤ)).le
  have ab : ∀ i : ℤ, ((|i| : ℤ) : ℝ) = normRingSeminorm ℤ i := fun i => by rw [Int.cast_abs]; rfl
  have up : ∀ i i', i ≤ i' → c.Q j ^ i ≤ c.Q j ^ i' := fun _ _ => Nat.pow_le_pow_right Q1
  refine ⟨?_, ?_, fun R _ N g N1 u => ?_⟩
  · rw [ab]
    refine (le_n1 _ _ _).trans ((tau_norm _ _ _ (c.Q j ^ (4 * k + 4) : ℕ) N1 (fun y => by rw [← ab, ← ab, abs_mul]; simp)
      (Nat.one_le_cast.2 (Nat.one_le_pow _ _ Q1)) (fun r _ y => ?_) _).trans (by
        exact_mod_cast key _ ((Nat.mul_le_mul (Nat.mul_le_mul cd q2) le_rfl).trans (by rw [← pow_add, ← pow_add]; exact up _ _ (by have := c.pos; omega)))))
    have o : (1 : ℝ) ≤ (c.Q j ^ (4 * k + 4) : ℕ) := Nat.one_le_cast.2 (Nat.one_le_pow _ _ Q1)
    refine ⟨le_trans ?_ (le_self_pow₀ o (pow_ne_zero _ (v j).p.2.ne_zero)), fun z => le_trans ?_ (one_le_pow₀ o)⟩
    · rw [map_intCast, ← ab, Int.cast_id, node, MumfordTateTateForms.AW.node, abs_of_nonneg (by positivity)]
      norm_cast
      refine (Finset.sum_le_card_nsmul _ _ (c.Q j ^ (2 * k + 1) * c.Q j * c.Q j ^ (2 * k + 1)) fun i _ => Nat.mul_le_mul ((Nat.div_le_self _ _).trans
        ((Nat.le_of_lt_succ (e.1 _).2).trans (b.2.trans_le (Nat.mul_le_mul ((Nat.pow_le_pow_right (v j).p.2.pos (by omega)).trans a'.2.2) (Nat.div_le_self _ _)))))
        ((Nat.pow_le_pow_right (v j).p.2.pos i.2.le).trans a'.2.2)).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ g.le).trans_eq (by ring)
    · rw [one_apply]; split_ifs <;> simp [N1]
  · obtain ⟨_, -, -, u⟩ := (ghostStatement_holds (q := (v j).p.1) (w := 2 * k) (c.SecondLevelIndexType j) ℤ).2.2.2 e'.mo
    rw [ab]
    exact (le_n1 _ _ _).trans ((u _ N1).2.trans (key _ (q2.trans (up _ _ (by omega)))))
  · refine (le_n1 _ _ _).trans ((aff_norm (q := (v j).p.1) N _ _ N1 (one_le_pow₀ Q1') (fun r l y => ⟨(u r l _).2 _, fun z => ?_⟩) _).trans (by
      exact_mod_cast key _ ((Nat.mul_le_mul cd le_rfl).trans (by rw [← pow_add]; exact up _ _ (by omega)))))
    rw [big, kronecker_apply, one_apply]; split_ifs; exacts [by simpa using (u r l _).1 _, by simp]
end Cx

end JetModuleSystems.S
