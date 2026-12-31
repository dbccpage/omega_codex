import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConesExist

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical PeriodBoundGradedLattices.Gr PeriodBoundConeSystems.GB
namespace Ct
variable {A : Arith} {dg : Degree A} {C : ℝ} {ι κ κ' ν : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype ν]
def bq {R : Type} [_root_.Zero R] (t : ν → Matrix κ ι R) : Matrix (κ × ν) (ι × ν) R := fun a b => if a.2 = b.2 then t a.2 a.1 b.1 else 0
theorem map_block_pi {R : Type} [CommRing R] {M : PP.{0} R} (t : ν → Matrix κ ι R) (S : ν → M.Sub ι) :
    (Sub.pi S).map (bq t) = Sub.pi fun q => (S q).map (t q) := Sub.ext fun x => by
  have k : ∀ (y : ι × ν → M.W) i, (fun a => act M.W (bq t) y (a, i)) = act M.W (t i) fun a => y (a, i) := fun y i => funext fun a => by
    simp [act_apply, bq, Fintype.sum_prod_type, ite_smul]
  simp only [Sub.mem_map, Sub.mem_pi]
  refine ⟨?_, fun a => ?_⟩
  · rintro ⟨y, a, rfl⟩ i
    exact ⟨_, a i, (k y i).symm⟩
  · choose y a f using a
    exact ⟨fun b => y b.2 b.1, a, funext fun b => congrFun ((k (fun b => y b.2 b.1) b.2).trans (f b.2)) b.1⟩
theorem height_block_pi_eq_sum (T : TauLaws dg) (g : ν → Matrix ι ι ℚ) {S : ν → A.M.Sub ι} (h : ∀ q, A.Word (S q)) :
    hv dg (bq g) (Sub.pi S : A.M.Sub _) = ∑ q, hv dg (g q) (S q) := by
  have w : A.Word (Sub.pi S : A.M.Sub _) := Arith.word_pi h
  let t : ν → Matrix ι ι ℤ := fun q a b => (bq g).num (a, q) (b, q)
  have n : ((bq g).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (bq g).den_ne_zero
  have c : intCastMatrix₂ ℚ (bq t) = bq fun q => intCastMatrix₂ ℚ (t q) := by
    ext a b; simp only [intCastMatrix₂, bq, map_apply]; split_ifs <;> simp
  have e' : ∀ q, intCastMatrix₂ ℚ (t q) = ((bq g).den : ℚ) • g q := fun q => by
    ext a b; simpa [bq] using congrFun (congrFun (castMatrix_num_eq_den_smul (bq g)) (a, q)) (b, q)
  have e : intCastMatrix₂ ℚ (bq t) = ((bq g).den : ℚ) • bq g := by
    rw [c, funext e']; ext a b; simp [bq]
  have s := T.smul _ (bq g) _ w n
  have s' := fun q => T.smul _ (g q) _ (h q) n
  rw [← e, (T.int _ _ w).1, map_block_pi, length_pi₂] at s
  simp only [← e', fun q => (T.int (t q) _ (h q)).1] at s'
  have k : A.tau (bq t) (Sub.pi S : A.M.Sub _) = ∑ q, A.tau (t q) (S q) := by
    rw [Arith.tau_eq (dg.summable _ _ w), Finset.sum_congr rfl fun q _ => Arith.tau_eq (dg.summable _ _ (h q)),
      ← ENNReal.toReal_sum fun q _ => dg.summable _ _ (h q)]
    congr 1
    simp only [Arith.eTotalTorsion]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine tsum_congr fun ℓ => ?_
    rw [← Finset.mul_sum, Arith.tauAtE, c, map_block_pi, Arith.bar_pi, Arith.bar_pi, map_block_pi, PreLen.rel_pi]
    rfl
  simp only [k, s', Finset.sum_add_distrib, ← Finset.sum_mul] at s
  simp only [hv, map_block_pi, T.deg_pi _ fun q => Arith.word_map (g q) (h q), Finset.sum_sub_distrib]
  linarith
theorem height_pi_block_form (T : TauLaws dg) (H : HtLaws dg C) (S : ν → A.M.Sub ι) (Q : ν → Form ι) (Q' : Form (ι × ν)) (h : ∀ q, A.Word (S q))
    (p : ∀ q, (Q q).PosDef) (e : ∀ x, Q' x = ∑ q, Q q fun i => x (i, q)) : Q'.PosDef ∧
    |HeightForForm dg (Sub.pi S : A.M.Sub (ι × ν)) Q' - ∑ q, HeightForForm dg (S q) (Q q)| ≤ 8 * C * mu (card (ι × ν)) := by
  have C0 : 0 ≤ C := zero_le_one.trans H.one_le
  have p' : Q'.PosDef := fun x n => by
    obtain ⟨⟨a, q⟩, n⟩ := Function.ne_iff.1 n
    rw [e]
    exact Finset.sum_pos' (fun _ _ => (p _).nonneg _) ⟨q, Finset.mem_univ _, p _ _ (Function.ne_iff.2 ⟨a, n⟩)⟩
  choose g _ hg using fun q => formLaws.approx (Q q) (p q)
  have a := abs_height_sub_exactHeight_le H (g := bq g) p' (Arith.word_pi h) fun x => by
    have : ∀ q, (fun i => (re (bq g) *ᵥ x) (i, q)) = re (g q) *ᵥ fun i => x (i, q) := fun q => funext fun i => by
      simp [bq, re, mulVec, dotProduct, Fintype.sum_prod_type, apply_ite (Rat.cast : ℚ → ℝ)]
    simp only [e, euclidean_prod_eq_sum, this, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun _ _ => (hg _ _).1, Finset.sum_le_sum fun _ _ => (hg _ _).2⟩
  have b := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => abs_height_sub_exactHeight_le H (p q) (h q) (hg q))
  rw [Finset.sum_sub_distrib, ← height_block_pi_eq_sum T g h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at b
  have m : card ν * mu (card ι) ≤ mu (card (ι × ν)) := by
    rcases Nat.eq_zero_or_pos (card ν) with z | z
    · rw [z, Nat.cast_zero, zero_mul]; exact mu_nonneg _
    have : (1 : ℝ) ≤ card ν := by exact_mod_cast z
    rw [card_prod, mu, mu, ← mul_assoc]
    push_cast
    have := Nat.cast_nonneg (α := ℝ) (card ι)
    exact mul_le_mul (le_of_eq (by ring)) (Real.log_le_log (by positivity) (by nlinarith)) (Real.log_nonneg (by linarith)) (by positivity)
  have := mul_le_mul_of_nonneg_left m C0
  refine ⟨p', ?_⟩
  rw [abs_le] at *
  constructor <;> linarith [a.1, a.2, b.1, b.2]

variable (r : ℝ) (K : ℕ) (d : κ → ℕ) (X : Obj A κ)
def cQ (q : ℕ) : Form X.ι := X.Q + Real.exp (2 * r) • normSqForm fun k i => if d k < q then X.a k i else 0
def truncatedObject : Obj A κ :=
  { ι := X.ι × Fin K, S := Sub.pi fun _ => X.S, Q := ∑ q : Fin K, (cQ r d X q).comp (LinearMap.funLeft ℝ ℝ fun i => (i, q))
    a := fun k p => if d k = p.2 then X.a k p.1 else 0 }
variable {r K d X} {Y : Obj A κ}
theorem augmentedForm_apply (q x) : cQ r d X q x = X.Q x + Real.exp (2 * r) * euc κ (pv (d · < q) (X.a *ᵥ x)) :=
  congrArg (fun v => X.Q x + Real.exp (2 * r) * euc κ v) (funext fun k => by
    change ∑ i, (if d k < q then X.a k i else 0) * x i = _
    by_cases h : d k < q <;> simp [pv, mulVec, dotProduct, h])
theorem cut_Q (x : X.ι × Fin K → ℝ) : (truncatedObject r K d X).Q x = ∑ q : Fin K, cQ r d X q fun i => x (i, q) :=
  QuadraticMap.sum_apply _ (fun q : Fin K => (cQ r d X q).comp (LinearMap.funLeft ℝ ℝ fun i => (i, q))) x
theorem cut_a (x : X.ι × Fin K → ℝ) : (truncatedObject r K d X).a *ᵥ x = ∑ q : Fin K, pv (d · = q) (X.a *ᵥ fun i => x (i, q)) := funext fun k => by
  rw [Finset.sum_apply]
  change ∑ p : X.ι × Fin K, (if d k = p.2 then X.a k p.1 else 0) * x p = _
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : d k = q <;> simp [pv, mulVec, dotProduct, h]
theorem euclidean_sum_coordRestrict_blocks (v : Fin K → κ → ℝ) : euc κ (∑ q : Fin K, pv (d · = q) (v q)) = ∑ q : Fin K, euc κ (pv (d · = q) (v q)) := by
  simp only [euclideanForm_apply, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : d k < K
  · rw [Finset.sum_eq_single ⟨_, h⟩, Finset.sum_eq_single ⟨_, h⟩] <;> simp +contextual [pv, Fin.ext_iff, eq_comm]
  · have : ∀ q : Fin K, d k ≠ q := fun q e => h (e ▸ q.2)
    simp [pv, this]
theorem augmentedForm_posDef (h : X.IsAdmissibleObject) (q) : (cQ r d X q).PosDef := posDef_add h.pos (exp_smul_normSqForm_nonneg _ _)
theorem form_le_triangular_form (q x) : X.Q x ≤ cQ r d X q x := le_add_of_nonneg_right (exp_smul_normSqForm_nonneg _ _ x)
theorem cut_len (T : TauLaws dg) (H : HtLaws dg C) (h : X.IsAdmissibleObject) : (truncatedObject r K d X).IsAdmissibleObject ∧ ((∀ k, d k < K) →
    |(truncatedObject r K d X).len dg r - X.len dg r| ≤ 16 * C * mu (truncatedObject r K d X).n) := by
  obtain ⟨p, a⟩ := height_pi_block_form T H (fun _ => X.S) _ _ (fun _ => h.word) (fun q : Fin K => augmentedForm_posDef (r := r) (d := d) h q) cut_Q
  refine ⟨⟨Arith.word_pi fun _ => h.word, p, fun x => ?_⟩, fun l => ?_⟩
  · erw [cut_a, euclidean_sum_coordRestrict_blocks, cut_Q]
    exact Finset.sum_le_sum fun q _ => ((euclideanForm_coordProj_le _ _).trans (h.le _)).trans (form_le_triangular_form _ _)
  obtain ⟨-, c⟩ := height_pi_block_form T H (fun _ => X.S) _ ((truncatedObject r K d X).Q + Real.exp (2 * r) • normSqForm (truncatedObject r K d X).a) (fun _ => h.word)
    (fun q : Fin K => augmentedForm_posDef (r := r) (d := d) h (q + 1)) fun x => by
      change (truncatedObject r K d X).Q x + _ * euc _ ((truncatedObject r K d X).a *ᵥ x) = _
      erw [cut_Q, cut_a]
      rw [euclidean_sum_coordRestrict_blocks, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [augmentedForm_apply, augmentedForm_apply, add_assoc, ← mul_add, euclideanForm_apply, euclideanForm_apply, euclideanForm_apply, ← Finset.sum_add_distrib]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold pv; split_ifs <;> first | omega | simp
  have t := Finset.sum_range_sub (fun q => HeightForForm dg X.S (cQ r d X q)) K
  rw [Finset.sum_sub_distrib, Finset.sum_range, Finset.sum_range, show cQ r d X K = X.Q + Real.exp (2 * r) • normSqForm X.a by simp [cQ, l],
    show cQ r d X 0 = X.Q from QuadraticMap.ext fun x => by simp [augmentedForm_apply, euclideanForm_apply, pv]] at t
  have k : ∀ {x y u v l m : ℝ}, |x - u| ≤ 8 * C * m → |y - v| ≤ 8 * C * m → v - u = l → |y - x - l| ≤ 16 * C * m := fun a c t => by
    rw [abs_le] at *
    constructor <;> linarith [a.1, a.2, c.1, c.2]
  exact k a c t
omit [Fintype κ] in
theorem coordRestrict_sub (E : κ → Prop) (u v : κ → ℝ) : pv E u - pv E v = pv E (u - v) := funext fun k => by by_cases h : E k <;> simp [pv, h]
theorem cut_mor (o : X.IsAdmissibleObject) : Obj.Mor r 1 X Y → Obj.Mor r 2 (truncatedObject r K d X) (truncatedObject r K d Y)
  | ⟨φ, a, k⟩ => mor_of (GB.bd _ φ) ((bd_pi _ _).trans_le (Sub.pi_mono fun _ => a)) (fun x p => (re φ *ᵥ fun i => x (i, p.2)) p.1)
    (fun x => funext fun p => by erw [re_bd]; exact bd_mulVec _ x p.1 p.2) fun x => by
    have e := exp_succ 1
    have e' := one_le_exp₂ zero_le_one
    rw [one_add_one_eq_two] at e
    erw [cut_Q, cut_Q, cut_a, cut_a]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [coordRestrict_sub]
    rw [euclidean_sum_coordRestrict_blocks, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun q _ => ?_, Finset.sum_le_sum fun q _ => ?_⟩ <;>
    · obtain ⟨k₁, k₂⟩ := k fun i => x (i, q)
      have n := o.pos.nonneg fun i => x (i, q)
      have s := sub_le_two euclideanForm_nonneg (pv (d · < q) (X.a *ᵥ fun i => x (i, q))) (pv (d · < q) ((X.a *ᵥ fun i => x (i, q)) - Y.a *ᵥ (re φ *ᵥ fun i => x (i, q))))
      rw [coordRestrict_sub, sub_sub_cancel] at s
      have z := (Real.exp_pos (2 * r)).le
      have s₁ := mul_le_mul_of_nonneg_left s z
      have s₂ := fun E => (mul_le_mul_of_nonneg_left (euclideanForm_coordProj_le E _) z).trans k₂
      have s₃ := mul_nonneg z (euclideanForm_nonneg (pv (d · < q) (X.a *ᵥ fun i => x (i, q))))
      simp only [augmentedForm_apply]
      nlinarith [s₂ (d · < q), s₂ (d · = q), mul_le_mul_of_nonneg_right e n, mul_le_mul_of_nonneg_right e s₃, mul_le_mul_of_nonneg_right e' s₃,
        mul_nonneg (zero_le_one.trans e') n]
theorem tri_mor {e : X.ι → ℕ} {Q : Form X.ι} {a : Matrix κ X.ι ℝ} (t : Tri d e X.a a) (l : ∀ k, d k < K) (s : ∀ q, X.S.map (prj (e · = q)) ≤ X.S)
    (h : ∀ x, 0 ≤ Q x ∧ ∑ q : Fin K, X.Q (pv (e · = q) x) ≤ Q x) : Obj.Mor r 0 ⟨X.ι, X.S, Q, a⟩ (truncatedObject r K d X) := by
  refine mor_of (fun p i => prj (e · = p.2) p.1 i) ?_ (fun x p => pv (e · = p.2) x p.1) (fun x => funext fun p => congrFun (re_prj _ x) p.1) fun x => ?_
  · rintro _ ⟨x, m, rfl⟩
    exact Sub.mem_pi.2 fun q => s q ⟨x, m, rfl⟩
  erw [cut_Q, cut_a]
  rw [mul_zero, Real.exp_zero, one_mul]
  refine ⟨le_trans (Finset.sum_le_sum fun q _ => le_of_eq ?_) (h x).2, le_trans (le_of_eq ?_) (h x).1⟩
  · rw [augmentedForm_apply, show pv (d · < q) (X.a *ᵥ _) = 0 from funext fun k => ?_, map_zero, mul_zero, add_zero]
    unfold pv; split_ifs with c
    · exact Finset.sum_eq_zero fun i _ => by
        by_cases g : e i = q
        · simp [(t k i).1 (g ▸ c)]
        · simp [g]
    · rfl
  · rw [sub_eq_zero.2 (funext fun k => ?_), map_zero, mul_zero]
    rw [Finset.sum_apply, Finset.sum_eq_single ⟨_, l k⟩ (fun q _ n => by exact if_neg fun c => n (Fin.ext c.symm)) (by simp)]
    rw [pv, if_pos rfl]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [(t k i).2, pv, eq_comm]
end Ct

end JetModuleSystems
