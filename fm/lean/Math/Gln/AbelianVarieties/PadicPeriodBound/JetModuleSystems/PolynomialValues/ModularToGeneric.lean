import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.GenericToModular

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP MvPolynomial Vl
namespace UltrafilterModuleSystem
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {V : Type} [Fintype V] [DecidableEq V]
  {ι κ ν ν' μ : ExponentialSizeIndexSets b} {e e' r n : BoxSides b V} {ψ : PolynomialModuleFamily R V ν} {ψ' : PolynomialModuleFamily R V ν'} {c : ℝ}
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {u : S.X (ι.mul e.ix)}
theorem generic_jetModule (t : ∀ v, Tendsto (r.e · v) b.U atTop) : S.IsGeneralForDegrees (V := fun _ => V) (ν := r.ix) (fun _ _ => 1) fun j => J _ (r.e j) := by
  refine ⟨fun j v => r.e j v - 1, fun _ => 1, fun j => wp _ fun _ => 1, (share (d := fun _ _ => 1) (inv_le t)).congr fun j => by rw [mul_one],
    ExponentialSizeIndexSets.Lil.zero.congr fun j => ?_⟩
  have l : ∀ v, ((fun v => r.e j v - 1) + fun _ => 1 : V → ℕ) v ≤ r.e j v := fun v => (Nat.sub_add_cancel (r.pos j v)).le
  rw [cyclic_eq_functionMatrix (f := fun a _ v => (a v).castLE (l v)) fun a => by rw [J_wp, ← wp_mon, mul_one]; rfl, S.rk_eq, length_map_of_leftInverse (transpose_indexMatrix_mul_self ?_), length_top_eq, S.mass]
  · simp
  · exact fun x y h => Prod.ext (Prod.ext rfl (_root_.funext fun v => Fin.castLE_injective (l v) (congrFun (Prod.ext_iff.1 h).2 v :))) (Subsingleton.elim _ _)
theorem quasiInvertible_and_operator_comm_of_intertwining (hL : S.Laws) (h : ∀ j v, n.e j v = r.e j v * e.e j v) {t : Mat R ((ι.mul e.ix).mul r.ix) ((ι.mul e.ix).mul r.ix)}
    {s : Mat R (ι.mul n.ix) (ι.mul n.ix)} (q : S.AsymptoticMatrixCondition s) (i : ∀ j, bM R ι n e r j * t j = s j * bM R ι n e r j) :
    S.AsymptoticMatrixCondition t ∧ ∀ x, S.op (bM R ι n e r) (S.op t x) = S.op s (S.op (bM R ι n e r) x) := by
  have k : S.AsymptoticMatrixCondition t := (AsymptoticMatrixCondition.of_mul (φ := bM R ι n e r) (by simp only [i]; exact q.mul (quasiInvertible_blockFamily h)) (.refl _)).2
  exact ⟨k, fun x => by rw [← hL.op_mul _ _ (quasiInvertible_blockFamily h) k, ← hL.op_mul _ _ q (quasiInvertible_blockFamily h)]; exact congrArg (S.op · x) (_root_.funext i)⟩
theorem Mod.cyc (hL : S.Laws) (hG : S.GenLaws) (m : S.Mod e u) (h : ∀ j v, n.e j v = r.e j v * e.e j v) (K : ℕ) (s : ℕ → V →₀ ℕ) (l : ∀ j v, s j v ≤ K * e.e j v) :
    S.op (cM R ι n s) (S.op (bM R ι n e r) (S.cp 1 u)) = S.op (bM R ι n e r) (S.cp 1 u) := by
  obtain ⟨r₀, n₀, h₀, t, f⟩ := m
  generalize hx : S.op (bM R ι n e r) (S.cp 1 u) = x
  let P := fun s => S.op (cM R ι n s) x = x
  have add : ∀ s t, P s → P t → P (s + t) := fun s t p q => by
    change S.op _ x = x
    rw [cM_add, hL.op_mul _ _ (quasiInvertible_cyclicMatrix s) (quasiInvertible_cyclicMatrix t), q, p]
  have zero : P 0 := by
    change S.op _ x = x
    rw [show cM R ι n 0 = fun _ => 1 from _root_.funext fun j => (congrArg (oneKronecker _) (map_one (CyclicPolynomialModule _ _))).trans one_kronecker_one, hL.op_one]
  have one : ∀ v (a : ℕ → ℕ), (∀ j, a j ≤ e.e j v) → P fun j => .single v (a j) := fun v a l => by
    have A := quasiInvertible_and_operator_comm_of_intertwining (ι := ι) hL h₀ (t := fun j => atM (J _ _) (auxiliaryTransform _ _ _ v (a j))) (quasiInvertible_shiftMatrix h₀ t l) fun j => by
      rw [blockMatrix_eq_cyclic, shiftMatrix_eq_oneKronecker]; exact cyclic_mul_shift_eq_kronecker_mul (blockMatrix_mul_jet_eq_expand (h₀ j)) v (a j)
    have B := quasiInvertible_and_operator_comm_of_intertwining (ι := ι) hL h (t := fun j => atM (CyclicPolynomialModule _ _) (auxiliaryTransform _ _ _ v (a j))) (quasiInvertible_cyclicMatrix fun j => .single v (a j)) fun j => by
      rw [blockFamily_eq_functionMatrix h, cM, ← X_pow_eq_monomial]
      simp only [← cyclic_eq_functionMatrix (ι := ι.ι j) (cyclic_monomial_mul_blockMatrix (k := R j) (h j))]
      exact cyclic_mul_shift_eq_kronecker_mul (blockMatrix_mul_cyclic_eq_expand (h j) (e.pos j)) v (a j)
    have C := (hG.gen (V := fun _ => V) (ι := ι.mul e.ix) (ι' := ι.mul e.ix) (κ := ι.mul e.ix) (ν := r.ix) (ν' := r₀.ix) (fun _ _ => 1) (fun j => CyclicPolynomialModule _ _) (fun j => J _ _)
      (fun j => auxiliaryTransform _ _ _ v (a j)) (fun _ => 1) _ (fun _ => 1) _ (fun _ => 1) (.of_forall fun j => ⟨fun a' v' => ⟨fun _ => degreeOf_shift_le_one (l j) _ _ _, fun _ => by
        rw [one_apply]; split_ifs <;> simp⟩, rfl, (atM_one _).symm, rfl, (atM_one _).symm⟩) (generic_jetModule t) B.1 AsymptoticMatrixCondition.one).2.2 u u
    rw [(hL.op_iso _ (quasiInvertible_blockFamily h₀)).1.1.injective ((A.2 _).trans (f a v l)), hL.op_one, hL.op_one, dist_self, dist_le_zero] at C
    change S.op _ x = x
    rw [← hx, ← B.2, C]
  have many : ∀ v K (a : ℕ → ℕ), (∀ j, a j ≤ K * e.e j v) → P fun j => .single v (a j) := fun v K => by
    induction K with
    | zero => exact fun a l => one v a fun j => by have := l j; omega
    | succ K ih =>
      intro a l
      convert add _ _ (one v (fun j => min (a j) (e.e j v)) fun _ => min_le_right _ _) (ih (fun j => a j - e.e j v) fun j => by
        have := l j; rw [Nat.succ_mul] at this; omega) using 2 with j
      rw [Pi.add_apply, ← Finsupp.single_add]; congr 1; omega
  have := Finset.sum_induction (s := Finset.univ) (fun v j => Finsupp.single v (s j v)) P add zero fun v _ => many v K _ fun j => l j v
  rwa [show (∑ v, fun j => Finsupp.single v (s j v)) = s from _root_.funext fun j => by rw [Finset.sum_apply, Finsupp.univ_sum_single]] at this
theorem Mod.rep (hL : S.Laws) (hG : S.GenLaws) (m : S.Mod e u) (h : ∀ j v, n.e j v = r.e j v * e.e j v) (K : ℕ) (l : ∀ j v, r.e j v ≤ K) (c) :
    ∃ U : S.SubobjectSequence (ι.mul n.ix), cl _ U = (S.op (bM R ι n e r) (S.cp 1 u)).step c ∧ ∀ j s, (U j).map (oneKronecker _ (CyclicPolynomialModule _ _ (monomial s 1))) ≤ U j := by
  let Γ : ∀ j, Subgroup (G j × (Matrix ((ι.mul n.ix).ι j) ((ι.mul n.ix).ι j) (R j))ˣ) := fun j =>
    { carrier := {γ | γ.1 = 1 ∧ ∃ s, γ.2.1 = cM R ι n s j}
      one_mem' := ⟨rfl, 0, ((congrArg (oneKronecker _) (map_one (CyclicPolynomialModule _ _))).trans one_kronecker_one).symm⟩
      mul_mem' := fun ⟨a, s, p⟩ ⟨a', s', p'⟩ => ⟨by rw [Prod.fst_mul, a, a', one_mul], s + s', by rw [cM_add, Prod.snd_mul, Units.val_mul, p, p']⟩
      inv_mem' := fun ⟨a, s, p⟩ => ⟨by rw [Prod.fst_inv, a, inv_one], fun j => sm (n.e j - 1) (s j),
        Units.inv_eq_of_mul_eq_one_left ((congrArg (_ * ·) p).trans (cM_inv s j))⟩ }
  obtain ⟨s, p, k⟩ := fix_rep (S := S) (x := S.op (bM R ι n e r) (S.cp 1 u)) Γ (fun γ => by
    choose s hs using fun j => (γ j).2.2
    rw [hL.rename_one₂ _ (.of_forall fun j => (γ j).2.1)]
    convert m.cyc hL hG h K (fun j => Finsupp.equivFunOnFinite.symm fun v => s j j v % n.e j v) (fun j v =>
      (Nat.mod_lt _ (n.pos j v)).le.trans ((h j v).trans_le (Nat.mul_le_mul_right _ (l j v)))) using 3 with j
    rw [hs, cM, cM, cyclicModule_monomial, cyclicModule_monomial]
    exact congrArg (fun f => oneKronecker _ (mx _ f)) (_root_.funext fun y => _root_.funext fun v => Fin.ext (Nat.add_mod_mod _ _ _).symm)) c
  refine ⟨_, (cl_e s).trans p, fun j t => ?_⟩
  have := k j (1, ⟨_, _, mul_eq_one_comm.1 (cM_inv (fun _ => t) j), cM_inv (fun _ => t) j⟩) ⟨rfl, fun _ => t, rfl⟩
  rw [rnR, (S.a j).one] at this
  exact this.le
theorem rel_comap {k ι κ : Type} [CommRing k] [Fintype ι] [Fintype κ] {M : FiniteLengthSystem.{0} k} {y : M.Sub ι} {Z U : M.Sub κ} {t : Matrix κ ι k} (h : y.map t ≤ Z) :
    lg y - lg (y ⊓ U.comap t) ≤ lg Z - lg (Z ⊓ U) := by
  have a := length_eq_map_add_ker t (y ⊓ U.comap t)
  rw [Sub.map_inf_comap, inf_assoc, ← Sub.comap_inf, inf_bot_eq] at a
  have c := length_modular₂ (y.map t : M.Sub κ) (Z ⊓ U)
  rw [← inf_assoc, inf_eq_left.2 h] at c
  linarith [length_eq_map_add_ker t y, sub_length_mono (sup_le h (inf_le_left (b := U)))]
theorem Mod.near (hL : S.Laws) (hG : S.GenLaws) (m : S.Mod e u) (c) (K : ℕ) : ∃ w : S.SubobjectSequence (ι.mul e.ix), cl _ w = u.step c ∧ ∀ᶠ j in (b.U : Filter ℕ),
    (Fm.of (w j)).Rk ((val (u.step c) + 1 / ((K : ℝ) + 1)) * (1 + 1 / ((K : ℝ) + 1)) ^ card V * card (ι.ι j)) := by
  let r := BoxSides.cst b V (fun _ => K + 1) (K + 1 : ℕ) fun j => le_mul_of_one_le_right (Nat.cast_nonneg _) (b.ge j)
  have h : ∀ j v, (r.mul e).e j v = r.e j v * e.e j v := fun _ _ => rfl
  obtain ⟨U, p, st⟩ := m.rep hL hG h (K + 2) (fun _ _ => le_rfl) c
  obtain ⟨y, hy⟩ := cl_surj (u.step c)
  have l : ∀ j, e.e j ≤ (r.mul e).e j := fun j v => Nat.le_mul_of_pos_left _ (r.pos j v)
  let I : Mat R (ι.mul (r.mul e).ix) (ι.mul e.ix) := fun j => mx _ fun x => (x.1, fun v => (x.2 v).castLE (l j v))
  have cd : ∀ j, (card ((ι.mul (r.mul e).ix).ι j) : ℝ) = (K + 2) ^ card V * card ((ι.mul e.ix).ι j) := fun j => by
    simp [r, Finset.prod_mul_distrib]; ring
  refine ⟨fun j => y j ⊓ (U j).comap (I j), (le_antisymm (cl_mono (.of_forall fun _ => inf_le_left)) (cl_le_iff.2 ?_)).trans hy, ?_⟩
  · refine ((cl_le_iff.1 ((cl_op (quasiInvertible_blockFamily h) (class_copy_eq_step hy)).trans p.symm).le).of_abs ((K + 2) ^ card V) (by positivity) (.of_forall fun j => by
      rw [cd]; exact le_of_eq (by ring))).of_le (.of_forall fun j => ⟨sub_nonneg.2 (sub_length_mono inf_le_left), ?_⟩)
    rw [inf_left_idem]
    refine rel_comap ?_
    rw [blockFamily_eq_functionMatrix h, show I j = mx _ (fun x => (x.1.1, tl (h j) x.1.2 x.2)) * mx _ fun x => (x, fun v => (⟨0, r.pos j v⟩ : Fin _)) from by
      rw [functionMatrix_mul₂]; exact congrArg (mx _) (_root_.funext fun x => Prod.ext rfl (_root_.funext fun v => Fin.ext (by simp [tl]))), ← Sub.map_map]
    exact Sub.map_mono _ (map_le_pi fun q => scal_le (if q = fun v => ⟨0, r.pos j v⟩ then 1 else 0) fun _ _ => by simp [mx, ite_and])
  · have t := cl_val U
    rw [p, val_op (quasiInvertible_blockFamily h), value_step_copy] at t
    refine (t.eventually_lt_const (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := K)))).mono fun j a ν _ _ ψ => ?_
    have q := rk_of_stable (n := fun v => (K + 1) * e.e j v) (S.a j) (fun v => (Nat.succ_mul _ _).ge) (l j) (st j)
      (u := y j ⊓ (U j).comap (I j)) (Sub.map_le_iff.2 inf_le_right) ψ
    rw [div_lt_iff₀ (ExponentialSizeIndexSets.pos _ j), cd] at a
    refine le_of_mul_le_mul_left (q.trans ((mul_le_mul_of_nonneg_left a.le (Nat.cast_nonneg _)).trans_eq ?_))
      (Nat.cast_pos.2 (Finset.prod_pos fun v _ => mul_pos K.succ_pos (e.pos j v)))
    rw [show (K + 2 : ℝ) = (K + 1) * (1 + 1 / ((K : ℝ) + 1)) by field_simp; ring, mul_pow]
    simp [Finset.prod_mul_distrib]; ring
theorem Mod.gm (hL : S.Laws) (hG : S.GenLaws) (m : S.Mod e u) : FamilyClassCondition e u := fun c => by
  choose w p k using m.near hL hG c
  obtain ⟨ρ, t, d⟩ := (slow_top.and (slow_diag fun K => (k K).and ((ExponentialSizeIndexSets.Lil.iff.1 (cl_le_iff.1 ((p K).trans (p 0).symm).le) _ (Nat.one_div_pos_of_nat (n := K))).and
    (ExponentialSizeIndexSets.Lil.iff.1 (cl_le_iff.1 ((p 0).trans (p K).symm).le) _ (Nat.one_div_pos_of_nat (n := K)))))).exists
  have z := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp t
  have li : ∀ f : ℕ → ℝ, (∀ᶠ j in (b.U : Filter ℕ), |f j| ≤ 1 / ((ρ j : ℝ) + 1) * card ((ι.mul e.ix).ι j)) → (ι.mul e.ix).Lil f := fun f h =>
    ExponentialSizeIndexSets.Lil.iff.2 fun ε q => (h.and (z.eventually_lt_const q)).mono fun j a => a.1.trans (mul_le_mul_of_nonneg_right a.2.le (Nat.cast_nonneg _))
  refine ⟨fun j => .of (w (ρ j) j), fun j => w (ρ j) j, _, (le_antisymm (cl_le_iff.2 (li _ (d.mono fun j d => (d _ le_rfl).2.1)))
    (cl_le_iff.2 (li _ (d.mono fun j d => (d _ le_rfl).2.2)))).trans (p 0), ?_, d.mono fun j d => ⟨.rfl, (d _ le_rfl).1⟩⟩
  simpa using (z.const_add (val (u.step c))).mul ((z.const_add 1).pow (card V))
end UltrafilterModuleSystem

end JetModuleSystems
