import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.FullContainment
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.SmallerModulus

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep FunOf pair finsetBoxSum)
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
open JetTheory.FiniteVariables
variable {v : Win c.F} {σ τ : Type} [Fintype σ] [Fintype τ] {Γ : ℕ → Type} {Y : Vr Γ} {N M R R' s μ : ℕ → ℕ}
  {ν : σ → ℕ → ℕ} {ρ : ∀ j, σ → c.LevelRowIndex j} {B : σ → Prop} {h h' : c.IntegralMapPair} {i a x x' : ℕ} {e : BoxSides c.b c.V} {w : c.S.X (P v)}
def Clz (C : ℕ) (N : ℕ → ℕ) (ν : σ → ℕ → ℕ) (ρ : ∀ j, σ → c.LevelRowIndex j) (B : σ → Prop) (n : ∀ j, Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) ℤ) : Prop := IsPowerInCellRange (c := c) N ∧ ∀ᶠ j in c.UU,
  n j * n j = 0 ∧ (∀ x y, |n j x y| < c.LP 1 j) ∧ ∀ α, ν α j ∣ N j ∧ ∀ y, n j (ρ j α) y ≠ 0 → ∃ γ, ρ j γ = y ∧ |n j (ρ j α) y| * ν γ j ≤ C * ν α j ∧ (B α → B γ)
theorem Clz.sl {n C} (q : Clz C N ν ρ B n) : IsSmallMatrixFamily (c := c) fun _ j => 1 + n j := sl_nil ((q.2.and (bd_one (c := c))).mono fun _ ⟨q, o⟩ t => ⟨q.1, fun x y => (q.2.1 x y).trans_le (o t).1⟩)
theorem dt_cz {L : Type} [Fintype L] [DecidableEq L] {N : ℕ} [NeZero N] (Z : NameSampleSpace → L → ZMod N) {r : σ → L} (i : Injective r) {n : Matrix L L ℤ} {ν : σ → ℕ} {C : ℕ}
    (q : ∀ α, ν α ∣ N ∧ ∀ y, n (r α) y ≠ 0 → ∃ γ, r γ = y ∧ |n (r α) y| * ν γ ≤ C * ν α) : Dt ((2 * (card σ * C + 1) + 1) ^ card σ) (fun ω α => (Z ω (r α)).val / ν α)
      fun ω => (fun α => (∑ y, (1 + n) (r α) y • Z ω y).val / ν α, fun α => ∑ γ, (1 + n) (r α) (r γ) * (Z ω (r γ)).val - (∑ y, (1 + n) (r α) y • Z ω y).val) := by
  have s : ∀ α y, (1 + n) (r α) y ≠ 0 → y ∈ Set.range r := fun α y o => by
    by_cases e : r α = y
    exacts [⟨_, e⟩, let ⟨γ, a, _⟩ := (q α).2 y (by simpa [one_apply, e] using o); ⟨γ, a⟩]
  have := dt_lin (fun ω α => Z ω (r α)) ((1 + n).submatrix r r) (c := card σ * C + 1) (fun α => (q α).1) (fun α => (Finset.sum_le_sum (g := fun γ => C * ν α + if α = γ then (ν α : ℤ) else 0)
    fun γ _ => (mul_le_mul_of_nonneg_right (abs_one_add _ _ _) (Nat.cast_nonneg _)).trans (by
      rw [add_mul]
      refine add_le_add ?_ (by simp only [i.eq_iff]; split_ifs with e <;> simp [*])
      by_cases o : n (r α) (r γ) = 0
      exacts [by rw [o, abs_zero, zero_mul]; positivity, let ⟨_, a, b⟩ := (q α).2 _ o; i a ▸ b])).trans (by simp [Finset.sum_add_distrib, add_mul, mul_assoc]))
    fun α => Nat.pos_of_dvd_of_pos (q α).1 (NeZero.pos N)
  have e : ∀ ω α, ∑ y, (1 + n) (r α) y • Z ω y = (((1 + n).submatrix r r).map (↑) *ᵥ fun α => Z ω (r α)) α := fun ω α =>
    (sum_supp i (s α) _).symm.trans (Finset.sum_congr rfl fun _ _ => zsmul_eq_mul _ _)
  simp only [e]; exact this
theorem indep_z {L : Type} [Fintype L] {N : ℕ} [NeZero N] {Z : NameSampleSpace → L → ZMod N} (u : JetTheory.Unif Z) {ρ : τ → L} (i : Injective ρ) {M : ℕ} (h : M ∣ N) (a : Out ρ)
    {φ lam : τ → ℤ} (e : ∑ t, φ t * lam t = 1) : Indep (fun ω => (fun t => (Z ω (ρ t)).val / M, (Z ω a + ∑ t, φ t • Z ω (ρ t)).val % M)) fun ω (x : Out ρ) => Z ω x := by
  refine (indep_of_inj u (fun z t => (hi h (z (ρ t)), lo h (z (ρ t) + lam t * z a))) (fun z (x : Out ρ) => z x) (fun z z' p o => ext_out (fun t => ?_) o) ?_).mono
    (fun ω ω' p => Prod.ext (funext fun t => congrArg (fun p => (p.1 : ℕ)) (congrFun p t)) ?_) (funOf_refl _)
  · obtain ⟨k, q⟩ := (mod_iff h).1 (congrArg (fun p => (p.2 : ℕ)) (congrFun p t))
    rw [show z a = z' a from congrFun o _] at q
    exact eq_of_hi_lo (congrArg (fun p => (p.1 : ℕ)) (congrFun p t)) ((mod_iff h).2 ⟨k, by linear_combination q⟩)
  · simp only [card_pi, Finset.prod_const, ZMod.card, card_prod, Fintype.card_fin, Finset.card_univ]
    rw [card_out i, Nat.div_mul_cancel h, pow_add]
  · choose k q using fun t => (mod_iff h).1 (congrArg (fun p => (p.2 : ℕ)) (congrFun p t))
    have r : ∀ ω, Z ω a + ∑ t, φ t • Z ω (ρ t) = ∑ t, φ t * (Z ω (ρ t) + lam t * Z ω a) := fun ω => by
      have := congrArg (Int.cast : ℤ → ZMod N) e
      push_cast at this
      simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, this, zsmul_eq_mul, one_mul, add_comm]
    refine (mod_iff h).2 ⟨∑ t, φ t * k t, ?_⟩
    rw [r, r, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by rw [q t]; ring
abbrev aZ (J : ℕ) [NeZero J] (i a x x' : ℕ) : RowCopyMatrix g δ J := arr ⟨i, a, x⟩ ⟨i, a, x'⟩ fun r' r => if r' = r then 1 else 0
theorem columnShift_row_eq_single {J} [NeZero J] (α : ShapedRows g δ i a) : aZ J i a x x' (at' J (α.1, x')) = Pi.single (at' J (α.1, x)) 1 :=
  arrowMatrix_row_eq_single α α fun _ => if_congr (eq_comm.trans Subtype.ext_iff.symm) rfl rfl
theorem contraction_symmetry_of_powerInCellRange (d : IsPowerInCellRange (c := c) N) (q : ∀ᶠ j in c.UU, μ j ∣ N j) (o : x ≠ x') : IsSmallAgainstCells N (Sum.elim (fun _ => μ) fun _ => μ) (ra c (Sum.elim (p1 g δ i a x') (p1 g δ i a x)))
    (Sum.elim (fun _ => True) fun _ => True) fun j => aZ (c.J j) i a x x' := ⟨d, by
  filter_upwards [q, c.J_top.eventually_gt_atTop x, c.J_top.eventually_gt_atTop x', bd_one (c := c)] with j q p p' b
  have t : ∀ r r', |(aZ (c.J j) i a x x' : RowCopyMatrix g δ _) r r'| ≤ 1 := fun r r' => by simp only [aZ, arr]; split_ifs <;> simp
  refine ⟨arrowMatrix_mul_arrowMatrix_eq_zero p p' o.symm, fun r r' => (t r r').trans_lt (b true).2, fun α => ⟨by cases α <;> exact q, fun y u =>
    ⟨.inr ⟨y.1, (arrowMatrix_support u).2.1⟩, Prod.ext rfl (arrowMatrix_support u).2.2.2.symm, ?_, fun _ => trivial⟩⟩⟩
  cases α <;> exact mul_le_of_le_one_left (Nat.cast_nonneg _) (t _ _)⟩
variable (H : c.Regs) (I : c.WindowInRange v)
include H I
theorem contraction_value_symmetry {n C} (q : Clz C N ν ρ B n) (i : Inj ρ) (p : NonzeroVariableCondition c Y) : pp v (pr2 (ce N ν ρ fun _ j => 1 + n j) Y) ⊞₂ xm v N ρ B (fun _ j => 1 + n j) =
    pp v (pr2 (ce N ν ρ 1) Y) ⊞₂ xm v N ρ B 1 := by
  have s : ∀ᶠ j in c.UU, ∀ (α : {α // B α}) y, (1 + n j) (ρ j α) y ≠ 0 → y ∈ Set.range fun γ : {α // B α} => ρ j γ := q.2.mono fun j q α y o => by
    by_cases e : ρ j α = y
    exacts [⟨_, e⟩, let ⟨γ, a, b⟩ := (q.2.2 α).2 y (by simpa [one_apply, e] using o); ⟨⟨γ, b.2 α.2⟩, a⟩]
  refine w_eqv H I (small_rows_atomShift sl_one i) (small_rows_atomShift q.sl i) (fun j α γ => (1 + n j) (ρ j α) (ρ j γ)) (f'' := fun j α => ∑ γ : {α // B α}, (1 + n j) (ρ j α) (ρ j γ) • ng N ρ B 1 j γ)
    (small_of_bounded_function q.sl i ?_) ((s.and i).mono fun j ⟨s, i⟩ α => ⟨((sum_supp (i.comp Subtype.val_injective) (s α) (1 : Matrix _ _ ℤ)).trans (funext fun y => by
      simp [one_apply, -Matrix.add_apply])).symm, rfl⟩)
    (U := pr2 (pr2 (ce N ν ρ 1) Y) (pr2 (ce N ν ρ fun _ j => 1 + n j) fun j ω α => ∑ γ, (1 + n j) (ρ j α) (ρ j γ) * tf N ρ 1 j γ ω - tf N ρ (fun _ j => 1 + n j) j α ω))
    ((NonzeroVariableCondition.pr (NonzeroVariableCondition.pr cell_through_coordinateVector p) <| NonzeroVariableCondition.pr cell_through_coordinateVector (((rowForm_through_coordinateVector (N := N) (ρ := ρ) (h := 1)).pr (rowForm_through_coordinateVector (N := N) (ρ := ρ) (h := fun _ j => 1 + n j))).fn fun j ω ω' e => funext fun α => by
      have a : ∀ γ, tf N ρ 1 j γ ω = tf N ρ 1 j γ ω' := congrFun (congrArg Prod.fst e :)
      have b : tf N ρ (fun _ j => 1 + n j) j α ω = tf N ρ (fun _ j => 1 + n j) j α ω' := congrFun (congrArg Prod.snd e :) α
      simp only [a, b]))).pv
    (m := (2 * (card σ * C + 1) + 1) ^ card σ * 1 * (1 * (2 * (card σ * C + 1) + 1) ^ card σ)) ?_
  · filter_upwards [q.sl.2, N_bd (c := c), c.Q_top.eventually_ge_atTop (card {α // B α})] with j b o t α
    refine ⟨fun _ _ e => by simp only [Finset.sum_apply, Pi.smul_apply, ng, tf, e], fun ω => ?_⟩
    rw [Finset.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (c.LP 1 j * c.LP 4 j : ℤ) fun γ _ => ?_).trans ?_)
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg, Nat.abs_cast]
      exact mul_le_mul (b _ _) (Nat.cast_le.2 ((transformedResidue_le_pow j _ ω).trans o.2.2)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have : card {α // B α} * (c.LP 1 j * c.LP 4 j) ≤ c.LP 8 j := (Nat.mul_le_mul_right _ (t.trans (Nat.le_self_pow (n := 3 * c.lam) (by have := c.lam_ge; omega) _))).trans_eq (by
        simp only [Rc.LP]; ring)
      rw [nsmul_eq_mul]; exact_mod_cast this
  · filter_upwards [lev q.1, q.2, s, i] with j ⟨_, Z, u, _, e⟩ q s i
    have a : Dt ((2 * (card σ * C + 1) + 1) ^ card σ) (ce N ν ρ 1 j) (pair (ce N ν ρ (fun _ j => 1 + n j) j) fun ω α => ∑ γ, (1 + n j) (ρ j α) (ρ j γ) * tf N ρ 1 j γ ω - tf N ρ (fun _ j => 1 + n j) j α ω) := by
      unfold ce pair
      simp only [(e _ ρ 1 _ _).2, (e _ ρ (fun _ j => 1 + n j) _ _).1]
      exact dt_cz Z i fun α => ⟨(q.2.2 α).1, fun y o => let ⟨γ, a, b⟩ := (q.2.2 α).2 y o; ⟨γ, a, b.1⟩⟩
    have b : Dt ((2 * (card σ * C + 1) + 1) ^ card σ) (ce N ν ρ (fun _ j => 1 + n j) j) (ce N ν ρ 1 j) := by
      unfold ce
      simp only [(e _ ρ 1 _ _).2, (e _ ρ (fun _ j => 1 + n j) _ _).1]
      refine (dt_cz (fun ω x => ∑ y, (1 + n j) x y • Z ω y) i (n := -n j) fun α => ⟨(q.2.2 α).1, fun y o =>
        let ⟨γ, a, b⟩ := (q.2.2 α).2 y (by simpa using o); ⟨γ, a, by simpa using b.1⟩⟩).mono_right (ker_le_ker fun ω ω' e => ?_)
      have t : ∀ ω x, ∑ y, (1 + -n j) x y • ∑ z, (1 + n j) y z • Z ω z = Z ω x := fun ω x => by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_smul, ← mul_apply, show (1 + -n j) * (1 + n j) = 1 by simp [mul_add, add_mul, q.1]]
        simp [one_apply]
      simpa only [t] using congrArg Prod.fst e
    have a' := (Det.of_le le_rfl).pair (a.mono_left (ker_le_ker (funOf_fst _ (Y j))))
    refine ⟨⟨funOf_fst _ _, a'.mono (Nat.le_mul_of_pos_left _ (by positivity))⟩, ⟨fun _ _ e => Prod.ext (congrArg (·.2.1) e) (congrArg (·.1.2) e),
      ((b.mono_left (ker_le_ker (funOf_fst _ (Y j)))).pair (Det.of_le (ker_le_ker (funOf_snd _ _)))).trans a'⟩, fun α ω ω' t => ?_⟩
    have r : ∀ ω, ∑ γ : {α // B α}, (1 + n j) (ρ j α) (ρ j γ) * tf N ρ 1 j γ ω = ∑ γ, (1 + n j) (ρ j α) (ρ j γ) * tf N ρ 1 j γ ω := fun ω => by
      simp only [(e _ ρ 1 _ _).2]
      exact (sum_supp (i.comp Subtype.val_injective) (s α) fun y => ((Z ω y).val : ℤ)).trans
        (sum_supp i (fun y o => let ⟨γ, a⟩ := s α y o; ⟨γ, a⟩) fun y => ((Z ω y).val : ℤ)).symm
    have t := congrFun (congrArg (·.2.2) t) α.1
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, ng, smul_eq_mul, mul_neg, Finset.sum_neg_distrib, r, pair] at t ⊢
    linarith
variable (Mo : More v) (d : IsPowerInCellRange (c := c) N) (q : ∀ᶠ j in c.UU, μ j ∣ N j) (o : x ≠ x')
include Mo d q o
theorem arrow_one_add_columnShift : Arr (matrixMovePoint v fun _ j => 1 + aZ (c.J j) i a x x') (k1 v N μ i a x' True) (k1 v N μ i a x True) := by
  have k := contraction_symmetry_of_powerInCellRange (i := i) (a := a) d q o
  have u := sum_elim_injective_of_ne (p1_inj (g := g) (δ := δ) (i := i) (a := a) (x := x')) (p1_inj (i := i) (a := a) (x := x)) fun _ _ => o.symm
  have t := rowCarrier_sum_elim_and_inner_eq_zero (N := N) (ν := fun _ => μ) (ν' := fun _ => μ) (B := fun _ => True) (B' := fun _ => True) H I u
  refine ⟨carrierMove_isometry k.sl.1, t.2, (carrierMove_carrier_one H I Mo k.sl (inj p1_inj)).trans (carrier_congr_of_rows_eq H I k.sl sl_one (inj p1_inj) ?_),
    t.1 ▸ (carrierMove_carrier_one H I Mo k.sl (inj u)).trans (cellPoint_one_add_eq H I k (inj u))⟩
  filter_upwards [c.J_top.eventually_gt_atTop x, c.J_top.eventually_gt_atTop x'] with j p p' t α
  exact add_eq_left.2 (arrow_row_eq_zero_of_ne (y := ⟨i, a, x⟩) (y' := ⟨i, a, x'⟩) (q := p1 g δ i a x α) p p' o)
theorem move_one_add_columnShift_symm : matrixMovePoint v (fun _ j => 1 + aZ (c.J j) i a x x') (k1 v N μ i a x' True) = matrixMovePoint v (fun _ j => 1 + aZ (c.J j) i a x' x) (k1 v N μ i a x True) := by
  have k := (contraction_symmetry_of_powerInCellRange (i := i) (a := a) d q o).sl
  have k' := (contraction_symmetry_of_powerInCellRange (i := i) (a := a) d q o.symm).sl
  have r : ∀ j (α : ShapedRows g δ i a), (1 + aZ (c.J j) i a x x') (at' _ (α.1, x')) = (1 + aZ (c.J j) i a x' x) (at' _ (α.1, x)) := fun j α => by
    change (1 : RowCopyMatrix g δ _) _ + aZ _ i a x x' _ = (1 : RowCopyMatrix g δ _) _ + aZ _ i a x' x _
    rw [columnShift_row_eq_single, columnShift_row_eq_single, one_row, one_row]; exact add_comm _ _
  exact (carrierMove_carrier_one H I Mo k (inj p1_inj)).trans ((cellPoint_congr H I k (inj p1_inj) k' (inj p1_inj) (.of_forall fun j α => ⟨fun _ => r j α, rowForm_eq_of_row_eq (r j α), rfl⟩)).trans
    (carrierMove_carrier_one H I Mo k' (inj p1_inj)).symm)

end TranscendenceDegreeOne.E.Ca
