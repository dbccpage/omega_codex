import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.CellsAndAtoms
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.JoinsAndMeans

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep FunOf pair finsetBoxSum)
open JetModuleSystems MumfordTateTateForms.LG Classical Cx
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
open JetTheory.FiniteVariables Function
variable {v : Win c.F} {σ σ' σ₁ σ₂ : Type} [Fintype σ] [Fintype σ'] [Fintype σ₁] [Fintype σ₂] {Γ Δ : ℕ → Type} {Y : Vr Γ} {Y' : Vr Δ} {N : ℕ → ℕ}
  {ν ν' : σ → ℕ → ℕ} {ρ : ∀ j, σ → c.LevelRowIndex j} {B : σ → Prop} {h h' : c.IntegralMapPair}
theorem sum_supp {L τ G : Type} [Fintype L] [Fintype τ] [AddCommGroup G] {r : τ → L} (i : Injective r) {w : L → ℤ} (s : ∀ y, w y ≠ 0 → y ∈ Set.range r) (F : L → G) :
    ∑ t, w (r t) • F (r t) = ∑ y, w y • F y :=
  Fintype.sum_of_injective r i _ _ (fun y n => by rw [not_not.1 (mt (s y) n), zero_smul]) fun _ => rfl
theorem lev (d : IsPowerInCellRange (c := c) N) : ∀ᶠ j in c.UU, ∃ (_ : NeZero (N j)) (Z : NameSampleSpace → c.LevelRowIndex j → ZMod (N j)), JetTheory.Unif Z ∧ (∀ ω y, (Z ω y).val = (zv c j ω y).val % N j) ∧
    ∀ (σ : Type) [Fintype σ] (ρ : ∀ j, σ → c.LevelRowIndex j) h α ω, tf N ρ h j α ω = (∑ y, h true j (ρ j α) y • Z ω y).val ∧ tf N ρ 1 j α ω = (Z ω (ρ j α)).val :=
  (d.and (coordinateVector_eventually_uniform (c := c))).mono fun j ⟨d, u⟩ => haveI : NeZero (N j) := ⟨(Nat.pos_of_dvd_of_pos d (NeZero.pos _)).ne'⟩
    ⟨this, _, unif_inst' (unif_cast d (unif_inst' u)), fun _ _ => val_cast d _, fun _ _ ρ h α ω => ⟨by
      rw [tf, ← val_cast d, mulVec, dotProduct, map_sum]; simp only [map_mul, map_apply, map_intCast, zsmul_eq_mul], by rw [transformedResidue_one, val_cast]⟩⟩
theorem cell_limit_of_powerInCellRange (d : IsPowerInCellRange (c := c) N) (i : Inj ρ) (q : ∀ᶠ j in c.UU, ∀ α, ν α j ∣ N j) :
    Tendsto (fun j => (∑ α, Real.log (N j / ν α j)) / c.lg j) c.UU (𝓝 (nrm (pp v (ce N ν ρ 1)) ^ 2)) := (pt_nrm small_cell₂).congr' (by
  filter_upwards [lev d, i, q] with j ⟨_, Z, u, _, e⟩ i q
  rw [← H_cell (unif_inst' u) i q, show ce N ν ρ 1 j = _ from funext₂ fun ω α => by rw [ce, (e _ ρ 1 α ω).2]]; rfl)
theorem norm_sq_transformedResidue_le : nrm (pp v fun j ω α => tf N ρ h j α ω) ^ 2 ≤ card σ * (4 * c.lam : ℕ) := le_of_tendsto (pt_nrm (rowForm_through_coordinateVector (N := N) (ρ := ρ) (h := h)).2) (by
  filter_upwards [log_N (c := c), (ut c.toRc).pos] with j a p
  have t : Loc fun ω α => (zc (h true j) *ᵥ zv c j ω) (ρ j α) := (coordinateVector_isLocal (c := c) j).funOf fun _ _ e => by simp only [e]
  refine (div_le_iff₀ p).2 ((JetTheory.H_mono t fun _ _ e => funext fun α => by simp only [tf, congrFun e α]).trans
    ((H_le_log t (Set.ncard_le_card _)).trans ?_))
  rw [Nat.card_eq_fintype_card, card_fun, ZMod.card, Nat.cast_pow (l ^ _), Real.log_pow, mul_assoc]; gcongr; exact a)
theorem fn_lim (f : ∀ j, FunOf (Y j) fun ω α => tf N ρ h j α ω) : nrm (pp v Y) ^ 2 ≤ card σ * (4 * c.lam : ℕ) :=
  (pow_le_pow_left₀ (nrm_nonneg _) (nrm_le (parts_lemma124 (rowForm_through_coordinateVector (N := N) (ρ := ρ) (h := h)).2 (.of_forall f)).ge) 2).trans norm_sq_transformedResidue_le
theorem ind_out {ρ' : ∀ j, σ' → c.LevelRowIndex j} (i : Inj fun j => Sum.elim (ρ j) (ρ' j)) {ν'} : ∀ᶠ j in c.UU, Indep (ce N ν ρ 1 j) (ce N ν' ρ' 1 j) :=
  (i.and (coordinateVector_eventually_uniform (c := c))).mono fun j ⟨i, u⟩ => (indep_out (unif_inst' u) (i.comp Sum.inl_injective)).mono
    (fun _ _ e => funext fun α => by simp only [ce, transformedResidue_one]; exact congrArg (·.val % _ / _) (congrFun e α))
    fun _ _ e => funext fun α => by simp only [ce, transformedResidue_one]; exact congrArg (·.val % _ / _) (congrFun e ⟨ρ' j α, fun ⟨_, q⟩ => Sum.inl_ne_inr (i (a₂ := .inr α) q)⟩)
def IsSmallAgainstCells (N : ℕ → ℕ) (ν : σ → ℕ → ℕ) (ρ : ∀ j, σ → c.LevelRowIndex j) (B : σ → Prop) (n : ∀ j, Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) ℤ) : Prop := IsPowerInCellRange (c := c) N ∧ ∀ᶠ j in c.UU,
  n j * n j = 0 ∧ (∀ x y, |n j x y| < c.LP 1 j) ∧ ∀ α, ν α j ∣ N j ∧ ∀ y, n j (ρ j α) y ≠ 0 → ∃ γ, ρ j γ = y ∧ |n j (ρ j α) y| * ν γ j ≤ ν α j ∧ (B α → B γ)
theorem abs_one_add {L : Type} [DecidableEq L] (n : Matrix L L ℤ) (x y) : |(1 + n) x y| ≤ |n x y| + if x = y then 1 else 0 := by
  rw [Matrix.add_apply, add_comm, one_apply]; refine (abs_add_le _ _).trans ?_; split_ifs <;> simp
theorem sl_nil {n : c.IntegralMapPair} (q : ∀ᶠ j in c.UU, ∀ t, n t j * n t j = 0 ∧ ∀ x y, |n t j x y| < cond t (l ^ c.ν j) (c.LP 1 j)) : IsSmallMatrixFamily (c := c) fun t j => 1 + n t j :=
  sl_of (q.mono fun j q t => ⟨(IsNilpotent.isUnit_one_add ⟨2, by rw [sq, (q t).1]⟩), fun x y => (abs_one_add _ x y).trans (by
    have := (q t).2 x y; split_ifs <;> omega)⟩)
theorem IsSmallAgainstCells.sl {n} (q : IsSmallAgainstCells N ν ρ B n) : IsSmallMatrixFamily (c := c) fun _ j => 1 + n j := sl_nil ((q.2.and (bd_one (c := c))).mono fun _ ⟨q, o⟩ t => ⟨q.1, fun x y => (q.2.1 x y).trans_le (o t).1⟩)
theorem small_shift_close_estimate {L : Type} [Fintype L] [DecidableEq L] {N : ℕ} [NeZero N] (Z : NameSampleSpace → L → ZMod N) {r : σ → L} (i : Injective r) {n : Matrix L L ℤ} {ν : σ → ℕ}
    (q : ∀ α, ν α ∣ N ∧ ∀ y, n (r α) y ≠ 0 → ∃ γ, r γ = y ∧ |n (r α) y| * ν γ ≤ ν α) : Dt ((2 * (card σ + 1) + 1) ^ card σ) (fun ω α => (Z ω (r α)).val / ν α)
      fun ω => (fun α => (∑ y, (1 + n) (r α) y • Z ω y).val / ν α, fun α => ∑ γ, (1 + n) (r α) (r γ) * (Z ω (r γ)).val - (∑ y, (1 + n) (r α) y • Z ω y).val) := by
  have s : ∀ α y, (1 + n) (r α) y ≠ 0 → y ∈ Set.range r := fun α y o => by
    by_cases e : r α = y
    exacts [⟨_, e⟩, let ⟨γ, a, _⟩ := (q α).2 y (by simpa [one_apply, e] using o); ⟨γ, a⟩]
  have := dt_lin (fun ω α => Z ω (r α)) ((1 + n).submatrix r r) (c := card σ + 1) (fun α => (q α).1) (fun α => (Finset.sum_le_sum (g := fun γ => ν α + if α = γ then (ν α : ℤ) else 0)
    fun γ _ => (mul_le_mul_of_nonneg_right (abs_one_add _ _ _) (Nat.cast_nonneg _)).trans (by
      rw [add_mul]
      refine add_le_add ?_ (by simp only [i.eq_iff]; split_ifs with e <;> simp [*])
      by_cases o : n (r α) (r γ) = 0
      exacts [by simp [o], let ⟨_, a, b⟩ := (q α).2 _ o; i a ▸ b])).trans (by simp [Finset.sum_add_distrib, add_mul]))
    fun α => Nat.pos_of_dvd_of_pos (q α).1 (NeZero.pos N)
  have e : ∀ ω α, ∑ y, (1 + n) (r α) y • Z ω y = (((1 + n).submatrix r r).map (↑) *ᵥ fun α => Z ω (r α)) α := fun ω α =>
    (sum_supp i (s α) _).symm.trans (Finset.sum_congr rfl fun _ _ => zsmul_eq_mul _ _)
  simp only [e]; exact this
variable (H : c.Regs) (I : c.WindowInRange v)
include H I
theorem norm_sq_carrier_eq (s : IsSmallMatrixFamily h) (i : Inj ρ) : nrm (km v N ν ρ B h) ^ 2 = nrm (pp v (ce N ν ρ h)) ^ 2 + card {α // B α} * al c.toRc := (w_nrm H I (small_rows_atomShift s i) (point_mem_convexHull cell_variable_property)).2
theorem carrier_eq_zero_of_isEmpty [IsEmpty σ] : km v N ν ρ B h = 0 := by
  rw [km, xm, xa_nil H I, box_zero]
  exact (pt_congr small_cell₂ (.of_forall fun _ => ⟨fun _ _ _ => funext isEmptyElim, fun _ _ _ => rfl⟩)).trans pt_unit
theorem carrier_sum_of_bijective_of_indep {i₁ : σ₁ → σ} {i₂ : σ₂ → σ} (b : (Sum.elim i₁ i₂).Bijective) (s : IsSmallMatrixFamily h) (i : Inj ρ) {w₁ w₂} (e₁ : w₁ = km v N (ν ∘ i₁) (fun j => ρ j ∘ i₁) (B ∘ i₁) h)
    (e₂ : w₂ = km v N (ν ∘ i₂) (fun j => ρ j ∘ i₂) (B ∘ i₂) h)
    (d : ∀ᶠ j in c.UU, Indep (ce N (ν ∘ i₁) (fun j => ρ j ∘ i₁) h j) (ce N (ν ∘ i₂) (fun j => ρ j ∘ i₂) h j)) : km v N ν ρ B h = w₁ ⊞₂ w₂ ∧ ip w₁ w₂ = 0 := by
  have := w_join H I (small_rows_atomShift (N := N) (B := B) (h' := h) s i) (i₁ := fun α : {α // (B ∘ i₁) α} => ⟨_, α.2⟩) (i₂ := fun α : {α // (B ∘ i₂) α} => ⟨_, α.2⟩) ⟨by
      rintro (x | x) (y | y) e <;> have e := congrArg Subtype.val e
      exacts [congrArg _ (Subtype.ext (Sum.inl_injective (b.1 e))), (Sum.inl_ne_inr (b.1 e)).elim, (Sum.inr_ne_inl (b.1 e)).elim,
        congrArg _ (Subtype.ext (Sum.inr_injective (b.1 e)))], fun ⟨α, m⟩ => by
      obtain ⟨x | x, rfl⟩ := b.2 α
      exacts [⟨.inl ⟨x, m⟩, rfl⟩, ⟨.inr ⟨x, m⟩, rfl⟩]⟩ rfl rfl cell_variable_property cell_variable_property d
  subst e₁ e₂
  refine ⟨Eq.trans (congrArg (· ⊞₂ _) (pt_congr small_cell₂ (.of_forall fun j => ⟨fun _ _ e => funext fun α => ?_,
    fun _ _ e => Prod.ext (funext fun α => congrFun e (i₁ α)) (funext fun α => congrFun e (i₂ α))⟩))) this.1, this.2⟩
  obtain ⟨x | x, rfl⟩ := b.2 α
  exacts [congrFun (congrArg Prod.fst e) x, congrFun (congrArg Prod.snd e) x]
theorem carrier_sum_of_bijective {i₁ : σ₁ → σ} {i₂ : σ₂ → σ} (b : (Sum.elim i₁ i₂).Bijective) (i : Inj ρ) {w₁ w₂} (e₁ : w₁ = km v N (ν ∘ i₁) (fun j => ρ j ∘ i₁) (B ∘ i₁) 1)
    (e₂ : w₂ = km v N (ν ∘ i₂) (fun j => ρ j ∘ i₂) (B ∘ i₂) 1) : km v N ν ρ B 1 = w₁ ⊞₂ w₂ ∧ ip w₁ w₂ = 0 :=
  carrier_sum_of_bijective_of_indep H I b sl_one i e₁ e₂ (ind_out (i.mono fun j i => (Sum.comp_elim (ρ j) i₁ i₂).subst (i.comp b.1)))
theorem carrier_comp_bijective {i₁ : σ₁ → σ} (b : i₁.Bijective) (i : Inj ρ) : km v N ν ρ B 1 = km v N (ν ∘ i₁) (fun j => ρ j ∘ i₁) (B ∘ i₁) 1 :=
  (carrier_sum_of_bijective H I (i₂ := Empty.elim) ⟨by rintro (x | ⟨⟨⟩⟩) (y | ⟨⟨⟩⟩) e; rw [b.1 e], fun α => let ⟨x, e⟩ := b.2 α; ⟨.inl x, e⟩⟩ i rfl (carrier_eq_zero_of_isEmpty H I).symm).1.trans (box_zero _)
theorem carrier_cell_pair_of_close {n} (q : IsSmallAgainstCells N ν ρ B n) (i : Inj ρ) (p : NonzeroVariableCondition c Y) : pp v (pr2 (ce N ν ρ fun _ j => 1 + n j) Y) ⊞₂ xm v N ρ B (fun _ j => 1 + n j) =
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
    (m := (2 * (card σ + 1) + 1) ^ card σ * 1 * (1 * (2 * (card σ + 1) + 1) ^ card σ)) ?_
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
    have a : Dt ((2 * (card σ + 1) + 1) ^ card σ) (ce N ν ρ 1 j) (pair (ce N ν ρ (fun _ j => 1 + n j) j) fun ω α => ∑ γ, (1 + n j) (ρ j α) (ρ j γ) * tf N ρ 1 j γ ω - tf N ρ (fun _ j => 1 + n j) j α ω) := by
      unfold ce pair
      simp only [(e _ ρ 1 _ _).2, (e _ ρ (fun _ j => 1 + n j) _ _).1]
      exact small_shift_close_estimate Z i fun α => ⟨(q.2.2 α).1, fun y o => let ⟨γ, a, b⟩ := (q.2.2 α).2 y o; ⟨γ, a, b.1⟩⟩
    have b : Dt ((2 * (card σ + 1) + 1) ^ card σ) (ce N ν ρ (fun _ j => 1 + n j) j) (ce N ν ρ 1 j) := by
      unfold ce
      simp only [(e _ ρ 1 _ _).2, (e _ ρ (fun _ j => 1 + n j) _ _).1]
      refine (small_shift_close_estimate (fun ω x => ∑ y, (1 + n j) x y • Z ω y) i (n := -n j) fun α => ⟨(q.2.2 α).1, fun y o =>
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
theorem cellPoint_one_add_eq {n} (q : IsSmallAgainstCells N ν ρ B n) (i : Inj ρ) : km v N ν ρ B (fun _ j => 1 + n j) = km v N ν ρ B 1 := by
  have t : ∀ h, pp v (ce N ν ρ h) = pp v (pr2 (ce N ν ρ h) fun _ _ => ()) := fun h =>
    pt_congr small_cell₂ (.of_forall fun _ => ⟨funOf_fst _ _, fun _ _ e => Prod.ext e rfl⟩)
  rw [km, km, t, t]; exact carrier_cell_pair_of_close H I q i ⟨fun _ _ _ _ => rfl, sm_unit⟩

end TranscendenceDegreeOne.E.Ca
