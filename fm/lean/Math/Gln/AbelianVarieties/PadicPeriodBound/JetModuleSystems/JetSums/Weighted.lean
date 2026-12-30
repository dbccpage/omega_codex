import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.Laws
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Truncation.Cones

open Filter Matrix Fintype Topology
open scoped NNReal
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open FiniteVariables Finset Function
variable {p w : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} (𝒥 : Jets W w (1 / 8) (AbuttingWindows p)) {σ Γ : Type} [Fintype σ]
  {E E' : σ → NameSampleSpace → ZMod (p ^ w)} {ϱ : ℝ≥0} {Z : NameSampleSpace → Γ} {y y' : W.M.F}
abbrev JetWeights₂ (σ : Type) (p w : ℕ) := σ × AbuttingWindows p × Fin w → ℝ≥0
def Wt (ϱ : ℝ≥0) {σ : Type} {p w : ℕ} (a : JetWeights₂ σ p w) : Prop := ∀ α l, ∑ j, a (α, l, j) ≤ ϱ
def onR {σ : Type} {p w : ℕ} (α : σ) (a : JetWeights₂ Unit p w) : JetWeights₂ σ p w := fun x => if x.1 = α then a ((), x.2) else 0
abbrev alR (σ : Type) {p w : ℕ} (a : JetWeights₂ Unit p w) : JetWeights₂ σ p w := fun x => a ((), x.2)
abbrev JointlyUniform {σ R : Type} [Fintype σ] [Fintype R] (E : σ → NameSampleSpace → R) : Prop := JetTheory.Unif fun ω α => E α ω
theorem jointlyUniform_single {R : Type} [Fintype R] {E : NameSampleSpace → R} (h : JetTheory.Unif E) : JointlyUniform fun _ : Unit => E := unif_inst (unif_unit h)
theorem JointlyUniform.sub {R σ' : Type} [Fintype R] [AddCommGroup R] [Fintype σ'] {E : σ → NameSampleSpace → R} (u : JointlyUniform E) {e : σ' → σ} (i : Injective e) : JointlyUniform fun α => E (e α) :=
  unif_inst (u.reindex i)
theorem JointlyUniform.row {R : Type} [Fintype R] {E : σ → NameSampleSpace → R} (u : JointlyUniform E) (α) : JetTheory.Unif (E α) := u.one α
omit [NeZero p] in
theorem fix_cone (Z : NameSampleSpace → Γ) : IsClosedUnderAddSmul {y | FixX W Z y} := have a := (wordClosure_isCone_isClosed_invariant (W := W)).1; have b := (cone_fix (X := W.M.F) Z).1
  ⟨⟨a.zero, b.zero⟩, fun c x h => ⟨a.smul c x h.1, b.smul c x h.2⟩, fun x h y k => ⟨a.box x h.1 y k.1, b.box x h.2 y k.2⟩⟩
omit [NeZero p] in
theorem fix_FZ (h : Loc Z) : FixX W Z (FZ W Z) := have := (variableFil_laws _ W).nrm Z h; ⟨this.2.2.2.1, this.2.2.1⟩
omit [NeZero p] in
theorem fix_mono {Δ : Type} {Z' : NameSampleSpace → Δ} (h : FixX W Z y) (f : FunOf Z Z') : FixX W Z' y := ⟨h.1, h.2.mono f⟩
theorem bS_eq {X : Type} [MetricSpace X] [HCone X] [Hadamard X] (u : ℕ → X) (N : ℕ) : JetTheory.boxSum u N = HCone.boxSum u N := by
  induction N with
  | zero => rfl
  | succ n ih => exact congrArg (· ⊞₂ u n) ih
variable (u : JointlyUniform E) {a a' : JetWeights₂ σ p w}
include u
theorem boxSum_comb (c : ℕ → JetWeights₂ σ p w) (N) : HCone.boxSum (fun i => 𝒥.comb E (c i)) N = 𝒥.comb E (∑ i ∈ range N, c i) := by
  induction N with
  | zero => exact (comb_zero 𝒥 u).symm
  | succ n ih => rw [sum_range_succ, 𝒥.comb_add _ _ _ u, ← ih]; rfl
theorem jetComb_single (α) (a) : 𝒥.comb (fun _ : Unit => E α) a = 𝒥.comb E (onR α a) := by
  rw [𝒥.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ (onR α a) u fun q n => if_neg fun e => n ⟨(), e.symm⟩]
  exact congrArg₂ _ rfl (funext fun _ => (if_pos rfl).symm)
theorem jetComb_eq_box_sum (a) : 𝒥.comb E a = finsetBoxSum univ fun α => 𝒥.comb (fun _ : Unit => E α) fun x => a (α, x.2) := by
  simp only [jetComb_single 𝒥 u, comb_sum 𝒥 u]
  congr 1; ext x; simp [onR, Finset.sum_apply]
theorem comb_fixed (a) : FixX W (fun ω α => E α ω) (𝒥.comb E a) :=
  ⟨𝒥.inX E _ u, fun g e => (𝒥.equi E _ g u).trans (congrArg₂ _ (funext fun α => funext fun ω => congrFun (congrFun e ω) α) rfl)⟩
theorem dist_comb_le_sum_sqrt_entropy (u' : JointlyUniform E') (h : Wt ϱ a) : dist (𝒥.comb E a) (𝒥.comb E' a) ≤ ∑ α, 4 * ϱ * √(H fun ω => E α ω - E' α ω) := by
  rw [jetComb_eq_box_sum 𝒥 u, jetComb_eq_box_sum 𝒥 u']
  exact (lipschitz_dist_finsetBoxSum_le _ _ _).trans (sum_le_sum fun α _ => 𝒥.modulusOfContinuity _ _ _ ϱ (u.one α) (u'.one α) (h α))
theorem inner_comb_eq_of_uniform (u' : JointlyUniform E') (a a') : ip (𝒥.comb E a) (𝒥.comb E a') = ip (𝒥.comb E' a) (𝒥.comb E' a') := by rw [𝒥.gram E _ _ u, 𝒥.gram E' _ _ u']
theorem inner_comb_eq_sum {F : NameSampleSpace → ZMod (p ^ w)} (f : JetTheory.Unif F) (a a') : ip (𝒥.comb E a) (𝒥.comb E a') =
    ∑ α, ip (𝒥.comb (fun _ : Unit => F) fun x => a (α, x.2)) (𝒥.comb (fun _ : Unit => F) fun x => a' (α, x.2)) := by
  simp only [𝒥.gram E _ _ u, 𝒥.gram (fun _ : Unit => F) _ _ (unif_unit f), univ_unique, sum_singleton]
theorem norm_comb_sq_le (h : Wt ϱ a) : nrm (𝒥.comb E a) ^ 2 ≤ card σ * ϱ ^ 2 * w * Real.log p := by
  have L := log_r.1
  rw [← coneInner_self, 𝒥.gram E _ _ u, show wd (1 / 8) = Real.log (34 / 31) by unfold JetTheory.wd; norm_num]
  refine (sum_le_card_nsmul _ _ _ fun α _ => sum_le_card_nsmul _ _ (ϱ ^ 2 * (w * Real.log (34 / 31))) fun l _ => ?_).trans ?_
  · refine le_trans (b := ∑ j, ∑ j', (a (α, l, j) * a (α, l, j') : ℝ) * (w * Real.log (34 / 31))) (sum_le_sum fun j _ => sum_le_sum fun j' _ => ?_) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (h α l)) 2) (by positivity)))
    · have : ((min (j : ℕ) j' : ℕ) : ℝ) + 1 ≤ w := by exact_mod_cast (min_le_left _ _).trans_lt j.2
      rw [mul_assoc]; gcongr
    · rw [sq, NNReal.coe_sum, Finset.sum_mul_sum, sum_mul]; simp only [sum_mul]
  · have := mul_le_mul_of_nonneg_left (wd_le (p := p)) (show (0 : ℝ) ≤ card σ * ϱ ^ 2 * w by positivity)
    simp only [card_univ, nsmul_eq_mul, Fintype.card_coe]
    linarith
theorem inner_comb_eq_zero_of_indep (i : Indep (fun ω α => E α ω) Z) (h : FixX W Z y) : ip (𝒥.comb E a) y = 0 := by
  have := 𝒥.prod E Z a 0 y 0 u i h (fix_cone Z).zero
  rw [comb_zero 𝒥 u, zero_box] at this
  linarith [nrm_box_sq (𝒥.comb E a) y, show nrm (𝒥.comb E a ⊞₂ y) ^ 2 = nrm (𝒥.comb E a) ^ 2 + nrm y ^ 2 from this]
theorem inner_jetComb_nonneg (l : Loc Z) (h : FixX W Z y) : 0 ≤ ip y (𝒥.comb E a) := by
  rw [jetComb_eq_box_sum 𝒥 u]
  exact le_trans (sum_nonneg fun α _ => coneInner_comm _ y ▸ 𝒥.pos _ Z _ y (u.one α) l h) (inner_finsetBoxSum _ _ _)
theorem inner_jetComb_add_independent (i : Indep (fun ω α => E α ω) Z) (h : FixX W Z y) (h' : FixX W Z y') :
    ip (𝒥.comb E a ⊞₂ y) (𝒥.comb E a' ⊞₂ y') = ip (𝒥.comb E a) (𝒥.comb E a') + ip y y' := by
  have := 𝒥.prod E Z a a' y y' u i h h'
  simp only [dist_sq_eq, nrm_box_sq, inner_comb_eq_zero_of_indep 𝒥 u i h, inner_comb_eq_zero_of_indep 𝒥 u i h'] at this
  linarith
theorem boxAdd_comb_right_comm (i : Indep (fun ω α => E α ω) Z) (h : FixX W Z y) (h' : FixX W Z y') : (y ⊞₂ 𝒥.comb E a) ⊞₂ y' = (y ⊞₂ y') ⊞₂ 𝒥.comb E a :=
  flat3 (inner_comb_eq_zero_of_indep 𝒥 u i h) (inner_comb_eq_zero_of_indep 𝒥 u i h') (inner_comb_eq_zero_of_indep 𝒥 u i ((fix_cone Z).box h h')).le
theorem comb_eq_single_boxAdd_compl (α) (a) : 𝒥.comb E a = 𝒥.comb (fun _ : Unit => E α) (fun x => a (α, x.2)) ⊞₂ 𝒥.comb (fun γ : {γ // γ ≠ α} => E γ.1) fun x => a (x.1.1, x.2) := by
  have := 𝒥.sub E (.subtype (· ≠ α)) (fun x => if x.1 = α then 0 else a x) u fun q n => if_pos (by_contra fun e => n ⟨⟨_, e⟩, rfl⟩)
  rw [jetComb_single 𝒥 u, show (fun x : {γ // γ ≠ α} × _ => a (x.1.1, x.2)) = fun x => if x.1.1 = α then 0 else a (x.1.1, x.2) from funext fun x => (if_neg x.1.2).symm]
  refine Eq.trans ?_ ((𝒥.comb_add E _ _ u).trans (congrArg _ this))
  congr 1; ext x; by_cases e : x.1 = α <;> simp [onR, e]
  rw [← e]
theorem comb_shift_boxAdd_eq (i : Indep (fun ω α => E α ω) Z) (h : Wt ϱ a) (κ : σ → Γ → ZMod (p ^ w)) :
    𝒥.comb (fun α ω => E α ω + κ α (Z ω)) a ⊞₂ ϱ • FZ W Z = 𝒥.comb E a ⊞₂ ϱ • FZ W Z := by
  let F : Finset σ → σ → NameSampleSpace → ZMod (p ^ w) := fun s α ω => E α ω + if α ∈ s then κ α (Z ω) else 0
  have U : ∀ s, JointlyUniform (F s) ∧ Indep (fun ω α => F s α ω) Z := fun s => ShiftOrder.shift u i fun z α => if α ∈ s then κ α z else 0
  have r : ∀ s α, 𝒥.comb (F s) a ⊞₂ ϱ • FZ W Z = (𝒥.comb (fun _ : Unit => F s α) (fun x => a (α, x.2)) ⊞₂ ϱ • FZ W Z) ⊞₂
      𝒥.comb (fun γ : {γ // γ ≠ α} => F s γ.1) fun x => a (x.1.1, x.2) := fun s α => by
    rw [comb_eq_single_boxAdd_compl 𝒥 (U s).1 α]
    refine boxAdd_comb_right_comm 𝒥 ((U s).1.sub Subtype.val_injective) (Z := pair Z (F s α)) (Indep.assoc (Z₂ := fun ω (γ : {γ // γ ≠ α}) => F s γ.1 ω) (Z₃ := F s α)
      ((U s).2.symm.mono (funOf_refl _) fun _ _ e => Prod.ext (funext fun γ => congrFun e γ.1) (congrFun e α)) ((U s).1.indep_of_ne fun γ : {γ // γ ≠ α} => γ.2).symm).2
      (fix_mono (comb_fixed 𝒥 (jointlyUniform_single ((U s).1.one α)) _) fun _ _ e => funext fun _ => congrArg Prod.snd e)
      ((fix_cone _).smul _ (fix_mono (fix_FZ i.2.1) (funOf_fst _ _)))
  have k : ∀ s, 𝒥.comb (F s) a ⊞₂ ϱ • FZ W Z = 𝒥.comb E a ⊞₂ ϱ • FZ W Z := fun s => by
    induction s using Finset.induction with
    | empty => simp [F]
    | insert α s n ih =>
      rw [← ih, r _ α, r s α, ← 𝒥.shift_invariant (F s α) Z (κ α) _ ϱ ((U s).1.one α) ((U s).2.mono (fun _ _ e => congrFun e α) (funOf_refl _)) (h α),
        show F (insert α s) α = fun ω => F s α ω + κ α (Z ω) from funext fun _ => by simp [F, n],
        show (fun γ : {γ // γ ≠ α} => F (insert α s) γ.1) = fun γ => F s γ.1 from funext fun γ => funext fun _ => by simp [F, γ.2]]
  simpa [F] using k univ
theorem comb_shear₂ {α γ : σ} (n : γ ≠ α) (h : ∀ x, a (α, x) ≤ a (γ, x)) (χ) : 𝒥.comb (Sh E α γ χ) a = 𝒥.comb E a := by
  simpa using 𝒥.shear E a α γ 1 χ 0 n.symm u fun l m => sum_le_sum fun j _ => by simp only [Fin.val_zero, add_zero]; split_ifs; exacts [h _, le_rfl]
theorem jetComb_add_variables {α γ : σ} (n : γ ≠ α) (a) : 𝒥.comb (fun (_ : Unit) ω => E γ ω + E α ω) a ⊞₂ 𝒥.comb (fun _ : Unit => E γ) a = 𝒥.comb E (onR α a + onR γ a) := by
  have u' := unif_sh u n 1
  rw [← comb_shear₂ 𝒥 u n (fun x => by simp [onR, n, n.symm]) 1, 𝒥.comb_add _ _ _ u', ← jetComb_single 𝒥 u', ← jetComb_single 𝒥 u']
  simp [n, add_comm]
omit u in
theorem jetComb_invertible_matrix [Fact (p ^ w).Prime] (a) (M : Matrix σ σ (ZMod (p ^ w))) (h : M.det ≠ 0) : ∀ E, JointlyUniform E → JointlyUniform (fun α ω => ∑ γ, M α γ * E γ ω) ∧
    𝒥.comb (fun α ω => ∑ γ, M α γ * E γ ω) (alR σ a) = 𝒥.comb E (alR σ a) := by
  refine diagonal_transvection_induction_of_det_ne_zero (fun M : Matrix σ σ (ZMod (p ^ w)) => ∀ E, JointlyUniform E → JointlyUniform (fun α ω => ∑ γ, M α γ * E γ ω) ∧
    𝒥.comb (fun α ω => ∑ γ, M α γ * E γ ω) (alR σ a) = 𝒥.comb E (alR σ a)) M h (fun D d E u => ?_) (fun t E u => ?_) fun A B _ _ x y E u => ?_
  · let v := fun α => Units.mk0 (D α) (prod_ne_zero_iff.1 (fun z => d (det_diagonal.trans z)) α (mem_univ _))
    simp only [diagonal_apply, ite_mul, zero_mul, Fintype.sum_ite_eq]
    exact ⟨unif_equiv u (.piCongrRight fun α => (v α).mulLeft), 𝒥.unit _ _ v u⟩
  · have : (fun α ω => ∑ γ, t.toMatrix α γ * E γ ω) = Sh E t.i t.j t.c := by
      ext α ω
      have : ∑ γ, t.toMatrix α γ * E γ ω = E α ω + if t.i = α then t.c * E t.j ω else 0 := by
        simp [TransvectionStruct.toMatrix, transvection, one_apply, single_apply, add_mul, sum_add_distrib, ite_and]
      rw [this]
      by_cases e : t.i = α
      · subst e; simp
      · simp [e, Ne.symm e]
    rw [this]
    exact ⟨unif_sh u t.hij.symm _, comb_shear₂ 𝒥 u t.hij.symm (fun _ => le_rfl) _⟩
  · have : (fun α ω => ∑ γ, (A * B) α γ * E γ ω) = fun α ω => ∑ γ, A α γ * ∑ δ, B γ δ * E δ ω := by
      ext α ω; simp only [Matrix.mul_apply, sum_mul, mul_sum, mul_assoc]; exact sum_comm
    rw [this]
    exact ⟨(x _ (y E u).1).1, (x _ (y E u).1).2.trans (y E u).2⟩
omit u in
theorem mul_dist_mean_comb_sq {N : ℕ} {E : Option (Fin N) → NameSampleSpace → ZMod (p ^ w)} (u : JointlyUniform E) (N0 : 0 < N) (a) {z : ℕ → W.M.F} (h : ∀ i : Fin N, z i = 𝒥.comb E (onR none a + onR (some i) a)) :
    N * dist (sN z N) (𝒥.comb (fun _ : Unit => E none) a) ^ 2 = nrm (𝒥.comb (fun _ : Unit => E none) a) ^ 2 := by
  let c : ℕ → JetWeights₂ (Option (Fin N)) p w := fun i => if h : i < N then onR none a + onR (some ⟨i, h⟩) a else 0
  have n0 : (N : ℝ≥0) ≠ 0 := by exact_mod_cast N0.ne'
  have f := u.row none
  have s : ∑ i ∈ range N, c i = (N : ℝ≥0) • onR none a + ∑ i : Fin N, onR (some i) a := by
    rw [← Fin.sum_univ_eq_sum_range, Nat.cast_smul_eq_nsmul]
    simp only [c, Fin.is_lt, dif_pos, Fin.eta, sum_add_distrib, sum_const, card_univ, Fintype.card_fin]
  have ad := fun x y => @Jets.comb_add _ _ _ _ _ _ _ 𝒥 _ _ (fun _ _ => propDecidable _) E x y u
  have sm := fun x y => @Jets.comb_smul _ _ _ _ _ _ _ 𝒥 _ _ (fun _ _ => propDecidable _) E x y u
  rw [sN, bS_eq, HeightLimitLattices.boxSum_congr (y := fun i => 𝒥.comb E (c i)) fun i l => (h ⟨i, l⟩).trans (by simp only [c, dif_pos l]), boxSum_comb 𝒥 u, ← sm, s,
    smul_add, inv_smul_smul₀ n0, ad, ← jetComb_single 𝒥 u, dist_comm, dist_box_self, sm, nrm_smul, mul_pow,
    ← coneInner_self, ← coneInner_self, inner_comb_eq_sum 𝒥 u f, Fintype.sum_option]
  have e : ∀ o, (fun x : Unit × _ => (∑ i : Fin N, onR (some i) a) (o, x.2)) = if o = none then 0 else a := fun o => by
    ext x; cases o <;> simp [onR, Finset.sum_apply]
  simp only [Fin.eta, e, if_true, comb_zero 𝒥 (jointlyUniform_single f), coneInner_zero_right, reduceCtorEq, if_false, sum_const, card_univ, Fintype.card_fin]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast N0.ne'
  simp; field_simp

end JetModuleSystems.U
