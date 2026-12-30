import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Dirac.DistributionDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.DistributionRules
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology ArtinSoluble.C.Rec ArtinSoluble.L.Loc.LocalModelProperties Matrix
set_option linter.unusedSectionVars false
variable {p N h : ℕ} [hp : Fact p.Prime] {𝔈 : Loc.Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Loc.Model 𝔈 K) (s : Bool)
  {Ψ : Matrix (Fin N) (Fin N) K → ℂ_[p]}

def mv (x : Matrix (Fin N) (Fin N) K) (i : F.Idx N) : ℂ_[p] := embIn ℂ_[p] (F.emb (!s, i.1)) (x i.2.1 i.2.2)
def mc (x : F.Idx N → 𝔈.X) (i : F.Idx N) : ℂ_[p] := F.coord s (F.emb (!s, i.1)) x i.2.1 i.2.2

theorem mc_pt (x : Matrix (Fin N) (Fin N) K) : mc F s (F.pt s x) = mv F s x := by
  funext i; rw [mc, F.coord_pt, if_neg (by simp)]; rfl

theorem continuous_mv (u : MvPolynomial (F.Idx N) ℂ_[p]) : Continuous fun x => u.eval (mv F s x) :=
  u.continuous_eval.comp (continuous_pi fun i =>
    (cEmb (F.emb (!s, i.1))).toLinearMap.continuous_of_finiteDimensional.comp (continuous_id.matrix_elem _ _))

theorem mc_mem (u : MvPolynomial (F.Idx N) ℂ_[p]) : (fun x => u.eval (mc F s x)) ∈ (𝔈.disc (F.Idx N)).hol := by
  induction u using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact Disc.const_mem (Subring.mem_top a)
  | add a b ha hb => simp only [map_add]; exact Subring.add_mem _ ha hb
  | mul_X a e ha => simp only [map_mul, MvPolynomial.eval_X]; exact Subring.mul_mem _ ha (F.coord_mem _ _ _ _)

theorem prod_cm {R : Type} [CommMonoid R] (f : L.Emb p K → R) : ∏ σ ∈ cmType K s, f σ = ∏ i, f (F.emb (s, i)) := by
  rw [cmType, Finset.prod_filter, F.prod_sides s]; simp

def box (a : Matrix (Fin N) (Fin N) K) (h : ℕ) : Set (Matrix (Fin N) (Fin N) K) := {x | ∀ i j, ‖x i j - a i j‖ ≤ (p : ℝ)⁻¹ ^ h}

theorem mem_box (a : Matrix (Fin N) (Fin N) K) (h) : a ∈ box a h := fun i j => by rw [sub_self, norm_zero]; positivity

theorem isClopen_box (a : Matrix (Fin N) (Fin N) K) (h) : IsClopen (box a h) := by
  simp only [box, Set.setOf_forall, ← dist_eq_norm]
  exact isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j =>
    (IsUltrametricDist.isClopen_closedBall (a i j) (by simp [hp.1.ne_zero])).preimage (continuous_id.matrix_elem i j)

theorem isCompact_box (a : Matrix (Fin N) (Fin N) K) (h) : IsCompact (box a h) := by
  have := FiniteDimensional.proper ℚ_[p] K
  simp only [box, ← dist_eq_norm]
  exact isCompact_pi_infinite fun i => isCompact_pi_infinite fun j => isCompact_closedBall (a i j) _

theorem lc_indicator {U} (hU : IsClopen U) (hΨ : IsLocallyConstant Ψ) : IsLocallyConstant (U.indicator Ψ) :=
  (LocallyConstant.indicator ⟨Ψ, hΨ⟩ hU).2

theorem isCc_indicator {U} (hU : IsClopen U) (hΨ : IsCc Ψ) : IsCc (U.indicator Ψ) :=
  ⟨lc_indicator hU hΨ.1, hΨ.2.mono (by simp)⟩

theorem exists_eq_classicalFunction {f} (hf : f ∈ doms N K s h) : ∃ Ψ g Q, IsCc Ψ ∧ f = cfn F s Ψ g Q := by
  obtain ⟨f, ⟨a, m, -, e⟩, g, ⟨n, -, e'⟩, rfl⟩ := hf
  refine ⟨(box a h).indicator 1, ∏ i : F.Idx N, ((.X i - .C (mv F s a i)) * .C ((p : ℂ_[p]) / p ^ h)) ^ m (F.emb (!s, i.1)) i.2.1 i.2.2,
    ∏ i : F.Idx N, .X (i.1, i.2.2, i.2.1) ^ n (F.emb (s, i.1)) i.2.1 i.2.2,
    ⟨lc_indicator (isClopen_box a h) (.const _), .intro (isCompact_box a h) fun _ k => Set.indicator_of_notMem k _⟩, funext fun x => ?_⟩
  beta_reduce
  rw [Pi.mul_apply, e, e', cfn, mul_div_assoc, Finset.prod_div_distrib]
  congr 1
  · simp only [Set.indicator_apply, box, Set.mem_setOf_eq, Pi.one_apply, ite_mul, one_mul, zero_mul, prod_cm F, map_prod, Fintype.prod_prod_type,
      map_pow, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, mv, mul_div_assoc]
  · simp only [prod_cm F, map_prod, Fintype.prod_prod_type, map_pow, MvPolynomial.eval_X]

theorem eval_lin {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ_[p]) (P : MvPolynomial ι ℂ_[p]) (y) :
    (linSubst A P).eval y = P.eval fun i => ∑ j, A i j * y j := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [linSubst]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a e ha => simp only [map_mul, ha]; simp [linSubst]

theorem at_inv (σ : L.Emb p K) (x : GL (Fin N) K) : at' σ x⁻¹ = (at' σ x)⁻¹ :=
  (inv_eq_left_inv (by rw [← Matrix.map_mul, x.inv_mul]; simp)).symm

theorem at_mul (σ : L.Emb p K) (x y : GL (Fin N) K) : at' σ (x * y) = at' σ x * at' σ y := Matrix.map_mul

theorem classicalFunction_translate (hΨ : IsCc Ψ) (g Q) (a b : GL (Fin N) K) :
    ∃ Ψ' g' Q', IsCc Ψ' ∧ (fun x => cfn F s Ψ g Q (a * x * b)) = cfn F s Ψ' g' Q' ∧ F.pull a b (polynomialClassVector F s Ψ g Q) = polynomialClassVector F s Ψ' g' Q' := by
  have ok : F.Ok s Ψ fun x => g.eval (mc F s x) := ⟨F.isZeros s, hΨ.1, hΨ.2, Disc.hol_le_ratOn (mc_mem F s g)⟩
  have ok' := Model.ok_comp_mulMat ok a b
  let B := blk (fun i => (at' (F.emb (s, i)) a)⁻¹) fun i => (at' (F.emb (s, i)) b)⁻¹
  refine ⟨_, linSubst (blk (fun i => at' (F.emb (!s, i)) a) fun i => at' (F.emb (!s, i)) b) g, B.det • linSubst Bᵀ Q,
    ⟨ok'.smooth, ok'.compact⟩, funext fun x => ?_, (Model.pull_cls ok a b Q).trans ?_⟩
  · have e1 (i : F.Idx N) := sum_blk (fun i => at' (F.emb (!s, i)) a) (fun i => at' (F.emb (!s, i)) b) (fun i => at' (F.emb (!s, i)) x) i
    simp only [← at_mul] at e1
    simp only [Matrix.map_apply] at e1
    have e2 (i : F.Idx N) : ∑ j, Bᵀ i j * at' (F.emb (s, j.1)) x⁻¹ j.2.2 j.2.1 = at' (F.emb (s, i.1)) (a * x * b)⁻¹ i.2.2 i.2.1 := by
      simp only [B, _root_.mul_inv_rev, at_mul, ← at_inv, transpose_apply, blk_apply, Fintype.sum_prod_type_right, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.mul_apply, Finset.mul_sum]
      exact Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => by ring
    simp only [Matrix.map_apply] at e2
    simp only [cfn, MvPolynomial.smul_eval, eval_lin, e1, e2]
    simp only [B, det_blk, prod_cm F, det_nonsing_inv, Ring.inverse_eq_inv, det_at, map_mul, Units.val_mul, mul_pow, Finset.prod_mul_distrib, inv_pow,
      Finset.prod_inv_distrib]
    ring
  · rw [polynomialClassVector, map_smul]
    refine congrArg (fun w => B.det • F.cls s _ w _) (funext fun x => ?_)
    simp only [Function.comp_apply, eval_lin, sum_blk _ _ fun j => F.coord s (F.emb (!s, j)) x, ← F.coord_lin]; rfl

theorem tendsto_cls {w u} (ok : F.Ok s Ψ w) (hu : u ∈ (𝔈.disc (F.Idx N)).hol) (lt : ∀ a, Ψ a ≠ 0 → ‖u (F.pt s a)‖ < ‖(p : ℂ_[p])‖) (Q) :
    Tendsto (fun j : ℕ => F.cls s Ψ (u ^ j * w) Q) atTop (𝓝 0) := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  induction Q using MvPolynomial.induction_on' with
  | add _ _ a b => simpa only [map_add, add_zero] using a.add b
  | monomial m c =>
    simp only [Model.cls, Disc.dfrac_monomial]
    have ok := Disc.RF.isRationalFractionData_pow ok m
    obtain ⟨C, hC⟩ := rationalFractionSymbol_poly ok (add_mem (Div.smul_hol (p : ℂ_[p])⁻¹ hu) (one_mem _)) fun a ha => by
      have : ‖(p : ℂ_[p])⁻¹ * u (F.pt s a)‖ < ‖(1 : ℂ_[p])‖ := by
        rw [norm_mul, norm_inv, norm_one, inv_mul_lt_one₀ (norm_pos_iff.2 p0)]; exact lt a ha
      exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne).trans ((max_eq_right this.le).trans norm_one)
    rw [← smul_zero (c * ∏ i, ((m i).factorial : ℂ_[p]))]
    refine .const_smul (squeeze_zero_norm (fun j => ?_) (zero_mul (C * ‖(𝔈.disc (F.Idx N)).rationalFractionSymbol
      (fun i => (fun x => F.coord s (F.emb (s, i.1)) x i.2.1 i.2.2) ^ (m i + 1)) (F.pt s) Ψ w‖) ▸
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Disc.ReciprocityFractions.p_lt (p := p))).mul_const _)) _
    obtain ⟨mem, le⟩ := hC w ok.rat ((.X - 1) ^ j)
    simp only [map_pow, map_sub, Polynomial.aeval_X, map_one, add_sub_cancel_right] at mem le
    rw [show u ^ j * w = (p : ℂ_[p]) ^ j • (((p : ℂ_[p])⁻¹ • u) ^ j * w) by rw [← smul_mul_assoc, ← smul_pow, smul_inv_smul₀ p0],
      Disc.RF.smul (Disc.RF.to' ok mem), norm_smul, norm_pow]
    gcongr

section
variable {ι : Type} (N)

def mat (y : ι × Fin N × Fin N → ℂ_[p]) (i : ι) : Matrix (Fin N) (Fin N) ℂ_[p] := .of fun r c => y (i, r, c)

variable (ι p) in
def rationalFunctionSubring : Subring ((ι × Fin N × Fin N → ℂ_[p]) → ℂ_[p]) where
  carrier := {ν | ∃ D g : MvPolynomial _ ℂ_[p], (∀ y, (∀ i, (mat N y i).det ≠ 0) → D.eval y ≠ 0) ∧ ∀ y, ν y * D.eval y = g.eval y}
  zero_mem' := ⟨1, 0, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  neg_mem' := fun ⟨D, g, a, b⟩ => ⟨D, -g, a, by simpa⟩
  mul_mem' := fun ⟨D, g, a, b⟩ ⟨D', g', a', b'⟩ => ⟨D * D', g * g', fun y k => by simp [a y k, a' y k], fun y => by simp [← b, ← b']; ring⟩
  add_mem' := fun ⟨D, g, a, b⟩ ⟨D', g', a', b'⟩ => ⟨D * D', g * D' + g' * D, fun y k => by simp [a y k, a' y k], fun y => by simp [← b, ← b']; ring⟩

theorem eval_inv_mul_det_zpow_mem_rats (i : ι) (f : MvPolynomial (Fin N × Fin N) ℂ_[p]) (k : ℤ) :
    (fun y => (f.eval fun e => (mat N y i)⁻¹ e.1 e.2) * (mat N y i).det ^ k) ∈ rationalFunctionSubring p N ι := by
  set S := rationalFunctionSubring p N ι
  have po (g : MvPolynomial _ ℂ_[p]) : (g.eval ·) ∈ S := ⟨1, g, by simp, by simp⟩
  let Y : Matrix (Fin N) (Fin N) (MvPolynomial (ι × Fin N × Fin N) ℂ_[p]) := .of fun r c => .X (i, r, c)
  have hY (y) : (MvPolynomial.eval y).mapMatrix Y = mat N y i := by ext; simp [Y, mat]
  have d := po Y.det
  simp only [RingHom.map_det, hY] at d
  have d' : (fun y => (mat N y i).det⁻¹) ∈ S := ⟨Y.det * Y.det, Y.det, by simp +contextual only [map_mul, RingHom.map_det, hY]; simp +contextual,
    fun y => by simp only [map_mul, RingHom.map_det, hY, ← mul_assoc, inv_mul_mul_self]⟩
  refine S.mul_mem ?_ ?_
  · induction f using MvPolynomial.induction_on with
    | C a => simpa using po (.C a)
    | add a b ha hb => simp only [map_add]; exact S.add_mem ha hb
    | mul_X a e ha =>
      convert S.mul_mem ha (S.mul_mem d' (po (Y.adjugate e.1 e.2))) using 1
      ext y
      rw [map_mul, MvPolynomial.eval_X]
      refine congrArg (_ * ·) ?_
      rw [inv_def, Ring.inverse_eq_inv, Pi.mul_apply, ← hY, ← RingHom.map_adjugate]; rfl
  · obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa [Pi.pow_def] using S.pow_mem d n
    · simpa [Pi.pow_def] using S.pow_mem d' n
end

def nu (f : L.Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) (k : L.Emb p K → ℤ) (y : F.Idx N → ℂ_[p]) : ℂ_[p] :=
  ∏ i, ((f (F.emb (!s, i))).eval fun e => (mat N y i)⁻¹ e.1 e.2) * (mat N y i).det ^ (-k (F.emb (!s, i)))

theorem nu_mem (f k) : nu F s f k ∈ rationalFunctionSubring p N _ := by
  unfold nu
  rw [← Finset.prod_fn]
  exact Subring.prod_mem _ fun i _ => eval_inv_mul_det_zpow_mem_rats ..

theorem eq_nu_mul_classicalFunction (Φ : GL (Fin N) K → ℂ_[p]) (f : L.Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) {k : L.Emb p K → ℤ} (hk : ∀ σ ∈ cmType K s, N ≤ k σ) (x) :
    Φ x * (∏ σ, (f σ).eval fun i => embIn ℂ_[p] σ (x⁻¹ i.1 i.2)) / algHom k x.det = nu F s f k (mv F s x) * cfn F s (ext0 Φ) 1 (F.weightDetPolynomial s f k) x := by
  have e1 (i) : mat N (mv F s x) i = at' (F.emb (!s, i)) x := rfl
  have e2 (σ r c) : embIn ℂ_[p] σ (x⁻¹ r c) = (at' σ x)⁻¹ r c := by rw [← at_inv]; rfl
  have e3 (i) (z : ℂ_[p]) : z ^ k (F.emb (s, i)) = z ^ (k (F.emb (s, i)) - N).toNat * z ^ N := by
    rw [← pow_add, ← zpow_natCast]; congr 1; have := hk (F.emb (s, i)) (by simp [cmType]); omega
  simp only [nu, cfn, e1, e2, extendByZeroFromUnits_val, Model.weightDetPolynomial, map_prod, MvPolynomial.eval_rename, Function.comp_def]
  simp only [map_mul, map_pow, map_one, RingHom.map_det, mvPolynomialX_mapMatrix_eval, det_nonsing_inv, Ring.inverse_eq_inv, det_at, algHom_apply,
    F.prod_sides s, prod_cm F, e3, Finset.prod_mul_distrib, _root_.zpow_neg, inv_pow, Finset.prod_inv_distrib]
  ring

end ArtinAllFields.EF.An.DistributionRules
