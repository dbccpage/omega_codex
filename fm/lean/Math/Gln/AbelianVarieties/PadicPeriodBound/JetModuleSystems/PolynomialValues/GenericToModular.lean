import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.FamilyClasses
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.CyclicPolynomials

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
abbrev _root_.JetModuleSystems.BoxSides.mul (r e : BoxSides b V) : BoxSides b V where
  e j v := r.e j v * e.e j v
  pos j v := mul_pos (r.pos j v) (e.pos j v)
  small := (r.ix.mul e.ix).small.imp fun _ h => h.mono fun j h => by simpa [Finset.prod_mul_distrib] using h
abbrev _root_.JetModuleSystems.BoxSides.cst (b : Base) (V : Type) [Fintype V] [DecidableEq V] (f : ℕ → ℕ) (C : ℝ) (h : ∀ j, f j ≤ C * b.H₀ j) : BoxSides b V where
  e j _ := f j + 1
  pos _ _ := Nat.succ_pos _
  small := ⟨card V * C, .of_forall fun j => by
    have := Real.log_le_sub_one_of_pos (x := f j + 1) (by positivity)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (this.trans ((add_sub_cancel_right _ _).trans_le (h j))) (Nat.cast_nonneg (card V))⟩
theorem ex_long (h : Tendsto b.H₀ b.U atTop) : ∃ r : BoxSides b V, ∀ v, Tendsto (r.e · v) b.U atTop :=
  ⟨.cst b V (fun j => ⌊b.H₀ j⌋₊) 1 fun j => (Nat.floor_le (zero_le_one.trans (b.ge j))).trans_eq (one_mul _).symm,
    fun _ => (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp h)⟩
theorem share {d : ℕ → V → ℕ} (h : ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), ∀ v, (d j v : ℝ) ≤ ε * e.e j v) :
    e.ix.Lil fun j => card (ExponentBox₅ (e.e j)) - (∏ v, (e.e j v - d j v) : ℕ) := by
  have p : ∀ j v, (0 : ℝ) < e.e j v := fun j v => Nat.cast_pos.2 (e.pos j v)
  have t : ∀ v, Tendsto (fun j => 1 - (d j v : ℝ) / e.e j v) b.U (𝓝 (1 - 0)) := fun v => Tendsto.const_sub _ (Metric.tendsto_nhds.2 fun ε z =>
    (h (ε / 2) (half_pos z)).mono fun j a => by
      rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)]; exact ((div_le_iff₀ (p j v)).2 (a v)).trans_lt (half_lt_self z))
  have := (tendsto_finset_prod Finset.univ fun v _ => t v).const_sub 1
  simp only [sub_zero, Finset.prod_const_one, sub_self] at this
  refine this.congr' ((h 1 one_pos).mono fun j a => ?_)
  beta_reduce
  rw [sub_div, div_self (e.ix.pos j).ne', card_pi, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun v _ => ?_)
  rw [Nat.cast_sub (by simpa using a v), Fintype.card_fin, sub_div, div_self (p j v).ne']
variable {θ : PM R V κ ι}
def degreeBoundInVariable (θ : PM R V κ ι) (j : ℕ) (v : V) : ℕ := Finset.univ.sup fun x : κ.ι j × ι.ι j => (θ j x.1 x.2).degreeOf v
theorem degreeOf_le_maxDegree (j a' a v) : (θ j a' a).degreeOf v ≤ degreeBoundInVariable θ j v := Finset.le_sup (f := fun x : κ.ι j × ι.ι j => (θ j x.1 x.2).degreeOf v) (Finset.mem_univ (a', a))
theorem eventually_maxDegree_le_of_small (h : e.HasLittleODegrees θ) : ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), ∀ v, (degreeBoundInVariable θ j v : ℝ) ≤ ε * e.e j v := fun ε z => (h ε z).mono fun j a v => by
  obtain ⟨x, -, q⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun x : κ.ι j × ι.ι j => (θ j x.1 x.2).degreeOf v
  rw [degreeBoundInVariable, q]; exact a _ _ _
theorem negligible_of_negligible_mul_card {f : ℕ → ℝ} (h : (ι.mul ν).Lil fun j => f j * card (ν.ι j)) : ι.Lil f := Tendsto.congr (fun j => by
  have := (ν.pos j).ne'; simp only [card_prod, Nat.cast_mul]; field_simp) h
theorem sim_of_mul (h : (ι.mul ν).Sim (κ.mul ν)) : ι.Sim κ := negligible_of_negligible_mul_card (ν := ν) (ExponentialSizeIndexSets.Lil.congr h fun j => by simp only [card_prod, Nat.cast_mul]; ring)
theorem quasiIso_mul_matrix (s : e.HasLittleODegrees θ) (q : S.AsymptoticMatrixCondition (ι := ι.mul ν) (κ := κ.mul ν) fun j => atM (ψ j) (θ j)) :
    S.AsymptoticMatrixCondition (ι := ι.mul e.ix) (κ := κ.mul e.ix) fun j => truncatedMulMatrix _ _ (θ j) := by
  have a : ι.Lil fun j => card (ι.ι j) - S.rk (atM (ψ j) (θ j)) / card (ν.ι j) := negligible_of_negligible_mul_card (ν := ν) ((AsymptoticMatrixCondition.iff.1 q).2.congr fun j => by
    have := (ν.pos j).ne'; simp only [card_prod, Nat.cast_mul]; field_simp)
  refine AsymptoticMatrixCondition.iff.2 ⟨(sim_of_mul q.sim).mul (.refl _), ((a.mul e.ix).1.add ((share (eventually_maxDegree_le_of_small s)).mul ι).2).of_le ((eventually_maxDegree_le_of_small s 1 one_pos).mono fun j l =>
    ⟨sub_nonneg.2 (S.rk_le _).1, ?_⟩)⟩
  have v := val_le (n := fun v => e.e j v - degreeBoundInVariable θ j v) (N := e.e j) (ψ := ψ j) (x := ⊤) (S.a j) (degreeOf_le_maxDegree (θ := θ) j) fun v =>
    (Nat.sub_add_cancel (by simpa using l v)).le
  have m : truncatedMulMatrix (e.e j) (fun v => e.e j v - degreeBoundInVariable θ j v) (θ j) = truncatedMulMatrix _ _ (θ j) * mx _ fun x => (x.1, fun v => (x.2 v).castLE (Nat.sub_le _ _)) := by
    ext y x; rw [mul_functionMatrix]; rfl
  rw [Val, cpS, cpS, Sub.pi_top, Sub.pi_top, ← S.rk_eq, ← S.rk_eq, m] at v
  replace v := (div_le_iff₀' (ν.pos j)).2 (v.trans (mul_le_mul_of_nonneg_left (S.rk_mul _ _).1 (ν.pos j).le))
  have u : S.rk (atM (ψ j) (θ j)) / card (ν.ι j) ≤ card (ι.ι j) := (div_le_iff₀ (ν.pos j)).2 ((S.rk_le _).1.trans_eq (by simp))
  have w : ((∏ v, (e.e j v - degreeBoundInVariable θ j v) : ℕ) : ℝ) ≤ card (ExponentBox₅ (e.e j)) := by
    simp only [card_pi, Fintype.card_fin]; exact_mod_cast Finset.prod_le_prod' fun v _ => Nat.sub_le _ _
  rw [mul_div_assoc] at v
  rw [card_prod, Nat.cast_mul]
  nlinarith [mul_nonneg (sub_nonneg.2 u) (sub_nonneg.2 w)]
theorem upM_eq (p : ∀ j, μ.ι j → MvPolynomial V (R j)) : upM ι e' e p = fun j => cyc (ι.ι j) (e.e j) (J _ (e'.e j)) (wp _ (p j)) := by
  ext j y x; exact if_congr Iff.rfl (((congrFun (congrFun (J_wp _ _) y.2) x.2).trans (by rw [mul_comm]; rfl)).symm) rfl
theorem blk_eq (j c) : blk R e r j c = monomial (sm (e.e j) (mon c)) 1 := prod_X_pow_eq_monomial_scaledExponent _
variable (R ι) in
abbrev bM (e' e r : BoxSides b V) := upM ι e' e (blk R e r)
theorem blockMatrix_eq_cyclic : bM R ι e' e r = fun j => cyc (ι.ι j) (e.e j) (J _ (e'.e j)) (bw _ (e.e j) (e'.e j) (r.e j)) := by
  rw [bM, upM_eq]; exact _root_.funext fun j => by rw [_root_.funext (blk_eq j)]
theorem blockMatrix_apply_ite (j y s) : bM R ι e' e r j y s = if y.1 = s.1.1 ∧ mon y.2 = sm (e.e j) (mon s.2) + mon s.1.2 then 1 else 0 := by
  by_cases z : y.1 = s.1.1 <;> simp [upM, blk_eq, z, coeff_monomial, eq_comm]
theorem blockFamily_eq_functionMatrix (h : ∀ j v, n.e j v = r.e j v * e.e j v) : bM R ι n e r = fun j => mx _ fun x => (x.1.1, tl (h j) x.1.2 x.2) :=
  blockMatrix_eq_cyclic.trans (_root_.funext fun j => cyclic_eq_functionMatrix (jet_monomial_mul_blockMatrix (h j)))
theorem quasiInvertible_blockFamily (h : ∀ j v, n.e j v = r.e j v * e.e j v) : S.AsymptoticMatrixCondition (bM R ι n e r) := blockFamily_eq_functionMatrix (R := R) h ▸ AsymptoticMatrixCondition.mx (.of_forall fun j => boxTiling_injective (h j))
  (.of_eq (.of_forall fun j => by simp [h, Finset.prod_mul_distrib, mul_assoc, mul_comm]))
variable (R ι n) in
abbrev cM (s : ℕ → V →₀ ℕ) : Mat R (ι.mul n.ix) (ι.mul n.ix) := fun j => oneKronecker _ (CyclicPolynomialModule _ _ (monomial (s j) 1))
theorem cM_inv (s j) : cM R ι n (fun j => sm (n.e j - 1) (s j)) j * cM R ι n s j = 1 := by
  rw [← mul_kronecker_mul, cyclicModule_monomial_inv (n.pos j), Matrix.one_mul, one_kronecker_one]
theorem cM_add (s t) : cM R ι n (s + t) = fun j => cM R ι n s j * cM R ι n t j := _root_.funext fun j => by
  rw [← mul_kronecker_mul, ← map_mul, monomial_mul_monomial, one_mul, one_mul]; rfl
theorem quasiInvertible_cyclicMatrix (s) : S.AsymptoticMatrixCondition (cM R ι n s) := .left (.refl _) (.of_forall fun j => ⟨_, cM_inv s j⟩)
variable (R ι n) in
abbrev sM (v : V) (a : ℕ → ℕ) : Mat R (ι.mul n.ix) (ι.mul n.ix) := fun j => truncatedMulMatrix _ _ (diagonal fun _ => MvPolynomial.X v ^ a j)
theorem shiftMatrix_eq_oneKronecker (v a j) : sM R ι n v a j = oneKronecker _ (J _ _ (MvPolynomial.X v ^ a j)) := atM_diag (J _ _) _
theorem inv_le (t : ∀ v, Tendsto (r.e · v) b.U atTop) : ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), ∀ v, ((1 : ℕ) : ℝ) ≤ ε * r.e j v := fun ε z =>
  eventually_all.2 fun v => ((tendsto_natCast_atTop_atTop.comp (t v)).const_mul_atTop z).eventually_ge_atTop _
theorem quasiInvertible_shiftMatrix (h : ∀ j v, n.e j v = r.e j v * e.e j v) (t : ∀ v, Tendsto (r.e · v) b.U atTop) {v a} (l : ∀ j, a j ≤ e.e j v) : S.AsymptoticMatrixCondition (sM R ι n v a) := by
  refine quasiIso_mul_matrix (ν := n.ix) (ψ := fun j => CyclicPolynomialModule _ _) (fun ε z => (inv_le t ε z).mono fun j k a' a₀ v' => ?_) (by
    simp only [atM_diag, X_pow_eq_monomial]; exact quasiInvertible_cyclicMatrix _)
  refine (Nat.cast_le.2 (show _ ≤ e.e j v' from ?_)).trans (by rw [h, Nat.cast_mul, ← mul_assoc]; exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by simpa using k v'))
  rw [diagonal_apply]; split_ifs
  · refine (deg_X _ _ _).trans ?_
    split_ifs with u
    exacts [u ▸ l j, Nat.zero_le _]
  · simp
variable {u : S.X (ι.mul e.ix)}
theorem fix_of {x : S.X ι} {t : Mat R ι ι} (q : S.AsymptoticMatrixCondition t) (h : ∀ c, ∃ Y, cl ι Y = x.step c ∧ ∀ j, (Y j).map (t j) ≤ Y j) : S.op t x = x := ext_le fun c =>
  let ⟨_, p, k⟩ := h c; ⟨(cl_op q p).ge.trans ((cl_mono (.of_forall k)).trans p.le), (val_op q).ge⟩
theorem familyValue_map_shiftMatrix_le (F : S.FamilySequence V ι) (v a j) : ((F j).Φ (J _ (n.e j))).map (sM R ι n v a j) ≤ (F j).Φ (J _ _) :=
  (congrArg (Sub.map · _) (shiftMatrix_eq_oneKronecker v a j)).trans_le <| (F j).hom _ _ _ fun p => by rw [← map_mul, ← map_mul, mul_comm]
theorem Gd.bM {F} (g : Gd e (u.step c) F) (q : S.AsymptoticMatrixCondition (bM R ι e' e r)) :
    (cl (ι.mul e'.ix) fun j => (F j).Φ (J _ (e'.e j))) = (S.op (bM R ι e' e r) (S.cp 1 u)).step c := by
  rw [blockMatrix_eq_cyclic] at q ⊢; exact (g.full (ν := e'.ix) (μ := r.ix) q).symm
theorem FamilyClassCondition.fix (g : FamilyClassCondition e u) (h : ∀ j v, n.e j v = r.e j v * e.e j v) (t : ∀ v, Tendsto (r.e · v) b.U atTop) (a v) (l : ∀ j, a j ≤ e.e j v) :
    S.op (sM R ι n v a) (S.op (bM R ι n e r) (S.cp 1 u)) = S.op (bM R ι n e r) (S.cp 1 u) :=
  fix_of (quasiInvertible_shiftMatrix h t l) fun c => let ⟨F, g⟩ := g c; ⟨_, g.bM (quasiInvertible_blockFamily h), familyValue_map_shiftMatrix_le F v a⟩
theorem FamilyClassCondition.mod (H : Tendsto b.H₀ b.U atTop) (g : FamilyClassCondition e u) : S.Mod e u :=
  let ⟨r, t⟩ := ex_long (V := V) H; ⟨r, r.mul e, fun _ _ => rfl, t, g.fix (fun _ _ => rfl) t⟩
end UltrafilterModuleSystem

end JetModuleSystems
