import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.PerelomovPopov
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.SingularValueDecomposition
section
open Matrix Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.Hs
open LocalHarmonicAnalysis LocalHarmonicAnalysis.Hs AutomorphicComparison
attribute [local instance 100] LieRing.ofAssociativeRing
variable {N r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ} {η : ℂ} {U : Matrix ι (Fin N) ℂ}
theorem exp_mul_neg (X : Matrix ι ι ℂ) : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left, neg_add_cancel, NormedSpace.exp_zero]
theorem exp_intertw {a X X' : Matrix ι ι ℂ} (u : IsUnit a) (h : a * X = X' * a) :
    a * NormedSpace.exp X = NormedSpace.exp X' * a := by
  have d := (isUnit_iff_isUnit_det _).1 u
  rw [show X' = a * X * a⁻¹ by rw [h, mul_nonsing_inv_cancel_right _ _ d], Matrix.exp_conj _ _ u,
    nonsing_inv_mul_cancel_right _ _ d]
def eS (hS : IsHermitianInvolution S) {X : Matrix ι ι ℂ} (h : S * Xᴴ = -(X * S)) (t : ℝ) : UC S :=
  mkU hS (NormedSpace.exp (t • X)) (by
    rw [← Matrix.exp_conjTranspose, Matrix.mul_assoc, exp_intertw (X' := -(t • X)) (IsUnit.of_mul_eq_one S hS.2)
      (by simp [h]), ← Matrix.mul_assoc, mul_eq_one_comm.1 (exp_mul_neg (t • X)), Matrix.one_mul])
variable {π : UnitaryContinuousRep (UC S)} (d : Diff π)
def coL (π : UnitaryContinuousRep (UC S)) (w : π.E) (g : UC S) : π.E →L[ℂ] ℂ :=
  (innerSL ℂ w).comp (π.ρ g).toLinearIsometry.toContinuousLinearMap
theorem coL_apply_eq_inner (w : π.E) (g x) : coL π w g x = ⟪w, π.ρ g x⟫_ℂ := rfl
theorem adj (g : UC S) (x y : π.E) : ⟪x, π.ρ g y⟫_ℂ = ⟪π.ρ g⁻¹ x, y⟫_ℂ := by
  rw [← (π.ρ g).inner_map_map (π.ρ g⁻¹ x), ← π.mul, mul_inv_cancel, π.one]
theorem inner_action_lie_eq_neg_mul_inner (hS : IsHermitianInvolution S) {Z : Matrix ι ι ℂ} (hZ : S * Zᴴ = -(Z * S)) (c : ℝ) (a : UC S)
    (h : mat a * Z = c • Z * mat a) (w v : d.D) :
    ⟪v.1, π.ρ a (d.L Z w)⟫_ℂ = -c * ⟪(d.L Z v).1, π.ρ a w⟫_ℂ := by
  have hZ' : S * ((-c) • Z)ᴴ = -((-c) • Z * S) := by simp [hZ]
  have h1 := ((coL π (v : π.E) a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (d.der Z (eS hS hZ) (fun _ => rfl) w)
  have h2 := (d.der ((-c) • Z) (eS hS hZ') (fun _ => rfl) v).inner ℂ (hasDerivAt_const 0 (π.ρ a w))
  have e : ∀ s, eS hS hZ' s * (a * eS hS hZ s) = a := fun s => mat_ext (by
    show NormedSpace.exp (s • ((-c) • Z)) * (mat a * NormedSpace.exp (s • Z)) = mat a
    rw [exp_intertw (X' := s • c • Z) a.1.isUnit (by simp [h]), ← Matrix.mul_assoc, neg_smul, smul_neg, exp_mul_neg,
      Matrix.one_mul])
  have := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s => by
    show ⟪v.1, π.ρ a (π.ρ _ w.1)⟫_ℂ = _
    rw [← π.mul, eq_inv_mul_of_mul_eq (e s), π.mul, adj, inv_inv]))
  refine this.trans ?_
  rw [inner_zero_right, ← Complex.coe_smul, map_smul]
  simp [inner_smul_left, -Complex.coe_smul]
theorem move (hS : IsHermitianInvolution S) (Z : Matrix ι ι ℂ) (c : ℝ) (a : UC S) (h : mat a * Z = c • Z * mat a) (w v : d.D) :
    ⟪v.1, π.ρ a (d.L Z w)⟫_ℂ = c * ⟪(d.L (S * Zᴴ * S) v).1, π.ρ a w⟫_ℂ := by
  have SS : ∀ X : Matrix ι ι ℂ, S * (S * X) = X := fun X => by rw [← Matrix.mul_assoc, hS.2, Matrix.one_mul]
  set W := S * Zᴴ * S with hW
  have hw : mat a * W = c • W * mat a := by
    have i := mat_S hS a
    have j := mul_eq_one_comm.1 i
    have k : W * (S * (mat a)ᴴ * S) = c • ((S * (mat a)ᴴ * S) * W) := by
      have := congrArg (fun X => S * Xᴴ * S) h
      simpa [hW, Matrix.mul_assoc, SS] using this
    calc _ = mat a * (W * (S * (mat a)ᴴ * S)) * mat a := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc W, i, Matrix.mul_one]
      _ = _ := by rw [k, Matrix.mul_smul, ← Matrix.mul_assoc, j, Matrix.one_mul]
  have WH : Wᴴ = S * Z * S := by simp [hW, hS.1.eq, Matrix.mul_assoc]
  have m1 := inner_action_lie_eq_neg_mul_inner d hS (Z := Z - W) (by
    rw [conjTranspose_sub, WH]; simp [hW, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, SS, hS.2]) c a
    (by simp [Matrix.mul_sub, Matrix.sub_mul, h, hw, smul_sub]) w v
  have m2 := inner_action_lie_eq_neg_mul_inner d hS (Z := Complex.I • (Z + W)) (by
    rw [conjTranspose_smul, conjTranspose_add, WH]
    simp [hW, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, SS, hS.2, add_comm]) c a
    (by simp [Matrix.mul_add, Matrix.add_mul, h, hw, smul_comm c]) w v
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_I] at m1 m2
  linear_combination m1 / 2 - Complex.I / 2 * m2 + (⟪v.1, π.ρ a (d.L Z w)⟫_ℂ + ⟪v.1, π.ρ a (d.L W w)⟫_ℂ
    - c * ⟪(d.L Z v).1, π.ρ a w⟫_ℂ - c * ⟪(d.L W v).1, π.ρ a w⟫_ℂ) / 2 * Complex.I_mul_I
def cj (U : Matrix ι (Fin N) ℂ) : M N →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X := U * X * Uᴴ
  map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp
theorem cj_apply_eq_mul_mul_conjTranspose (X : M N) : cj U X = U * X * Uᴴ := rfl
variable (f : Fr S r η U)
include f in
theorem cj_mul_cj₂ (X Y : M N) : cj U X * cj U Y = cj U (X * Y) := by simp only [cj_apply_eq_mul_mul_conjTranspose, Matrix.mul_assoc, f.can]
def ConjugatedEnvelopingAction : GlEnvelopingAlgebra N →ₐ[ℂ] Module.End ℂ d.D := UniversalEnvelopingAlgebra.lift ℂ
  { toLinearMap := d.L ∘ₗ cj U
    map_lie' := fun {X Y} => by
      show d.L (cj U (X * Y - Y * X)) = d.L (cj U X) * d.L (cj U Y) - d.L (cj U Y) * d.L (cj U X)
      rw [← d.br, cj_mul_cj₂ f, cj_mul_cj₂ f, map_sub] }
theorem Aa_io_eq_L_cj (X : M N) : ConjugatedEnvelopingAction d f (io X) = d.L (cj U X) := lift_envelopingInclusion _ _
theorem Aa_trace_pow (k) : ConjugatedEnvelopingAction d f (trace (ElementaryImageMatrix io ^ k)) = trace (ElementaryImageMatrix d.L ^ k) := by
  let φ := algebraMap ℂ (Module.End ℂ d.D)
  have e : (ConjugatedEnvelopingAction d f).mapMatrix (ElementaryImageMatrix io) = Uᵀ.map φ * ElementaryImageMatrix d.L * Uᴴᵀ.map φ := by
    ext1 a b
    show ConjugatedEnvelopingAction d f (io _) = _
    rw [Aa_io_eq_L_cj, matrix_eq_sum_single (cj U _)]
    simp only [mul_apply, Finset.sum_mul, map_sum, map_apply, transpose_apply, ElementaryImageMatrix, of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← Algebra.commutes, ← mul_assoc, ← map_mul, ← Algebra.smul_def, ← map_smul]
    simp [cj_apply_eq_mul_mul_conjTranspose, mul_apply, single_apply, ite_and, mul_comm]
  have q : Uᴴᵀ.map φ * Uᵀ.map φ = 1 := by rw [← Matrix.map_mul, ← transpose_mul, f.r']; simp
  have q' : Uᵀ.map φ * Uᴴᵀ.map φ = 1 := by rw [← Matrix.map_mul, ← transpose_mul, f.l]; simp
  have p : (ConjugatedEnvelopingAction d f).mapMatrix (ElementaryImageMatrix io ^ k) = Uᵀ.map φ * (ElementaryImageMatrix d.L ^ k * Uᴴᵀ.map φ) := by
    induction k with
    | zero => simp [q']
    | succ k ih =>
      rw [pow_succ, map_mul, ih, e, pow_succ]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Uᴴᵀ.map φ), q, Matrix.one_mul]
  have t : ∀ Y : Matrix ι (Fin N) (Module.End ℂ d.D), trace (Uᵀ.map φ * Y) = trace (Y * Uᵀ.map φ) := fun Y => by
    simp only [trace, diag, mul_apply, map_apply, φ, Algebra.commutes]; exact Finset.sum_comm
  rw [show ConjugatedEnvelopingAction d f (trace (ElementaryImageMatrix io ^ k)) = trace ((ConjugatedEnvelopingAction d f).mapMatrix (ElementaryImageMatrix io ^ k)) by simp [trace], p, t,
    Matrix.mul_assoc, q, Matrix.mul_one]
theorem perelomovPopov_comp_equiv (e : Fin N ≃ ι) (lam : ι → ℂ) (k) : pp (fun a => lam (e a)) k = pp lam k := by
  unfold pp; rw [Fintype.card_congr e, ← e.prod_comp]
def nu (N : ℕ) (i : Fin r) (a : Fin N) : ℤ := (if (a.rev : ℕ) ≤ i then 1 else 0) - if (a : ℕ) ≤ i then 1 else 0
theorem ex_om_eq_ite (i : Fin r) (m) : ex (om i) m = if m ≤ i then 1 else 0 := by
  have := i.2
  simp only [ex, om, Fin.le_def]; split_ifs <;> first | rfl | omega
theorem wl_om_eq_nu (i : Fin r) (a : Fin N) : wl (om i) a = nu N i a := by
  simp only [wl, ex_om_eq_ite, nu]; split_ifs <;> simp
theorem nu_sum (i : Fin r) : ∑ a, (nu N i a : ℂ) = 0 := by
  simp only [nu, Int.cast_sub, Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp Fin.revPerm fun a : Fin N => (((if (a : ℕ) ≤ i then 1 else 0 : ℤ)) : ℂ)
theorem nu_mono (i : Fin r) (a b : Fin N) (h : nu N i a < nu N i b) : a < b := by
  have := a.2; have := b.2
  simp only [nu, Fin.val_rev, Fin.lt_def] at h ⊢; split_ifs at h <;> omega
theorem al_le_ex_sub_ex {H : Fin r → ℝ} (h : InPositiveChamber H) (i : Fin r) {m m' : ℕ} (a : m ≤ i) (b : ¬m' ≤ i) :
    al i H ≤ ex H m - ex H m' := by
  have := i.2
  have e : ex H m = H ⟨m, by omega⟩ := dif_pos _
  by_cases q : m' < r
  · rw [e, show ex H m' = H ⟨m', q⟩ from dif_pos _]; exact simpleRoot_le_sub_of_chamber h i a b
  · rw [e, ex_ge H (by omega), sub_zero]; exact al_le_apply_of_cham h i a
theorem ex_anti {H : Fin r → ℝ} (h : InPositiveChamber H) {m m' : ℕ} (a : m ≤ m') : ex H m' ≤ ex H m := by
  by_cases q : m' < r
  · rw [show ex H m = H ⟨m, by omega⟩ from dif_pos _, show ex H m' = H ⟨m', q⟩ from dif_pos _]; exact h.1 a
  · rw [ex_ge H (by omega)]; exact ex_nonneg h _
theorem wl_sub_wl_le_neg_al {H : Fin r → ℝ} (h : InPositiveChamber H) (i : Fin r) {a b : Fin N} (l : nu N i a < nu N i b) :
    wl H a - wl H b ≤ -al i H := by
  have lt := nu_mono i a b l
  have k1 := ex_anti h (show (a : ℕ) ≤ b from lt.le)
  have k2 := ex_anti h (show (b.rev : ℕ) ≤ a.rev from (Fin.rev_lt_rev.2 lt).le)
  simp only [nu, wl] at l ⊢
  rcases show ((a : ℕ) ≤ i ∧ ¬(b : ℕ) ≤ i) ∨ ((b.rev : ℕ) ≤ i ∧ ¬(a.rev : ℕ) ≤ i) by split_ifs at l <;> omega with q | q <;>
    linarith [al_le_ex_sub_ex h i q.1 q.2]
def rho (N : ℕ) (H : Fin r → ℝ) : ℝ := ∑ a : Fin N, wl H a * (a : ℕ)
theorem rho_add (H H' : Fin r → ℝ) (t : ℝ) : rho N (H + t • H') = rho N H + t * rho N H' := by
  simp only [rho, wl_add_smul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem rho_eq (h : r ≤ N) (H : Fin r → ℝ) : rho N H = ∑ i : Fin r, (N - 1 - 2 * (i : ℕ)) * H i := by
  rw [← sum_ex h H fun m => N - 1 - 2 * m]
  simp only [rho, wl, sub_mul, Finset.sum_sub_distrib]
  rw [← Equiv.sum_comp Fin.revPerm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  rw [Fin.val_rev, Nat.cast_sub a.2]; push_cast; ring
theorem aH_add_smul_eq_mul (hS : IsHermitianInvolution S) (H H' : Fin r → ℝ) (t : ℝ) : aH hS f (H + t • H') = aH hS f H * aH hS f (t • H') := by
  refine mat_ext ((congrArg (cj U) ?_).trans (cj_mul_cj₂ f _ _).symm)
  have := fun a : Fin N => wl_add_smul 0 H' t a
  have z : ∀ a : Fin N, wl (0 : Fin r → ℝ) a = 0 := fun a => by simp [wl, ex]
  simp only [zero_add, z] at this
  simp only [dg, diagonal_mul_diagonal, wl_add_smul, this, Real.exp_add, Complex.ofReal_mul]
theorem aH_oneParameter (hS : IsHermitianInvolution S) (H : Fin r → ℝ) :
    IsOneParameterSubgroup₂ (cj U (diagonal fun a => (wl H a : ℂ))) fun t => aH hS f (t • H) := fun t => by
  have z : ∀ a : Fin N, wl (t • H) a = t * wl H a := fun a => by simpa [wl, ex] using wl_add_smul 0 H t a
  let φ : M N →+* Matrix ι ι ℂ :=
    { toFun := cj U, map_one' := by rw [cj_apply_eq_mul_mul_conjTranspose, Matrix.mul_one, f.r'], map_mul' := fun X Y => (cj_mul_cj₂ f X Y).symm
      map_zero' := map_zero _, map_add' := map_add _ }
  have : φ (NormedSpace.exp (diagonal fun a => ((t * wl H a : ℝ) : ℂ))) = NormedSpace.exp (φ _) :=
    open scoped Matrix.Norms.Operator in NormedSpace.map_exp φ (cj U).continuous_of_finiteDimensional _
  rw [← Complex.coe_smul, ← map_smul, ← diagonal_smul]
  refine Eq.trans ?_ (this.trans ?_)
  · rw [Matrix.exp_diagonal]
    refine congrArg (cj U) (congrArg diagonal (funext fun a => ?_))
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, z, Complex.ofReal_exp]
  · refine congrArg (fun x => NormedSpace.exp (cj U (diagonal x))) (funext fun a => by simp)
end UnitaryWhittaker.Hs
end
end
section
open Matrix Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.Hs
open LocalHarmonicAnalysis LocalHarmonicAnalysis.Hs AutomorphicComparison
attribute [local instance 100] LieRing.ofAssociativeRing
theorem norm_le_of_hasDerivAt_exp_decay {F G : ℝ → ℂ} {r γ t M : ℝ} (h : ∀ t, HasDerivAt F (G t + r * F t) t) (r0 : 0 ≤ r) (hγ : 0 < γ)
    (l2 : Tendsto (fun x => (Real.exp (-r * x) : ℂ) * F x) atTop (𝓝 0)) (b : ∀ x, t ≤ x → ‖G x‖ ≤ M * Real.exp (-γ * (x - t))) : ‖F t‖ ≤ M / γ := by
  have M0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (b t le_rfl)
  have k : ∀ x, t ≤ x → ‖(Real.exp (-r * x) : ℂ) * F x - Real.exp (-r * t) * F t‖ ≤ Real.exp (-r * t) * (M / γ) :=
    fun x hx => by
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := t) (b := x)
      (f := fun x => (Real.exp (-r * x) : ℂ) * F x - Real.exp (-r * t) * F t) (f' := fun x => Real.exp (-r * x) * G x)
      (fun y _ => ((hasDerivAt_exp_neg_mul h y).sub_const _).continuousAt.continuousWithinAt)
      (fun y _ => ((hasDerivAt_exp_neg_mul h y).sub_const _).hasDerivWithinAt)
      (B := fun y => Real.exp (-r * t) * (M / γ) * (1 - Real.exp (-γ * (y - t))))
      (B' := fun y => Real.exp (-r * t) * (M * Real.exp (-γ * (y - t)))) (by simp) (fun y => by
        refine (((((hasDerivAt_id y).sub_const t).const_mul (-γ)).exp.const_sub 1).const_mul _).congr_deriv ?_
        simp; field_simp) (fun y hy => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine mul_le_mul (Real.exp_le_exp.2 (by nlinarith [hy.1])) (b y hy.1) (norm_nonneg _) (Real.exp_pos _).le)
      ⟨hx, le_rfl⟩
    exact this.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-γ * (x - t))]))
  have := le_of_tendsto (l2.sub_const _).norm ((eventually_ge_atTop t).mono k)
  rw [zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at this
  exact le_of_mul_le_mul_left this (Real.exp_pos _)
variable {N r : ℕ}
structure Dat (N r : ℕ) where
  V : Type
  [ac : AddCommGroup V]
  [md : Module ℂ V]
  A : GlEnvelopingAlgebra N →ₐ[ℂ] Module.End ℂ V
  c : V → (Fin r → ℝ) → V →ₗ[ℂ] ℂ
  der : ∀ v v' H (i : Fin r) (t : ℝ), HasDerivAt (fun t : ℝ => c v' (H + t • om i) v)
    (c v' (H + t • om i) (A (io (diagonal fun a => (nu N i a : ℂ))) v)) t
  mv : ∀ a b v', ∃ v'', ∀ w H, c v' H (A (E a b) w) = Real.exp (wl H a - wl H b) * c v'' H w
attribute [instance] Dat.ac Dat.md
variable (d : Dat N r)
def Dat.f (v v' : d.V) (H : Fin r → ℝ) : ℂ := (Real.exp (rho N H) : ℂ) * d.c v' H v
def Dat.T (i : Fin r) : Module.End ℂ d.V := d.A (ev (lp (nu N i)))
theorem Dat.f_add (v w v' : d.V) (H) : d.f (v + w) v' H = d.f v v' H + d.f w v' H := by simp [Dat.f, mul_add]
theorem Dat.f_smul (c : ℂ) (v v' : d.V) (H) : d.f (c • v) v' H = c * d.f v v' H := by simp [Dat.f, mul_left_comm]
theorem Dat.deriv (v v' : d.V) (H) (i : Fin r) (t : ℝ) :
    HasDerivAt (fun t : ℝ => d.f v v' (H + t • om i)) (d.f (d.T i v) v' (H + t • om i)) t := by
  have h3 := ((((hasDerivAt_id t).mul_const (rho N (om i))).const_add (rho N H)).exp.ofReal_comp).mul (d.der v v' H i t)
  simp only [Dat.f, rho_add]
  refine h3.congr_deriv ?_
  have : ∑ a, (nu N i a : ℂ) * (a : ℕ) = rho N (om i) := by simp [rho, wl_om_eq_nu]
  simp only [Dat.T, ev_lp, this]
  simp [Module.algebraMap_end_apply]; ring
def Dat.Gd (θ : (Fin r → ℝ) → ℝ) : Submodule ℂ d.V where
  carrier := {v | ∀ v', ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ H, InPositiveChamber H → ‖d.f v v' H‖ ≤ C * Real.exp (θ H) * (1 + ‖H‖) ^ q}
  zero_mem' v' := ⟨0, 0, le_rfl, fun H _ => by simp [Dat.f]⟩
  add_mem' ha hb v' := by
    obtain ⟨C, q, c, h⟩ := ha v'
    obtain ⟨C', q', c', h'⟩ := hb v'
    refine ⟨C + C', max q q', by positivity, fun H hH => ?_⟩
    have : 1 ≤ 1 + ‖H‖ := by simp
    rw [d.f_add, add_mul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((h H hH).trans ?_) ((h' H hH).trans ?_)) <;> gcongr <;> simp
  smul_mem' c v ha v' := by
    obtain ⟨C, q, c', h⟩ := ha v'
    refine ⟨‖c‖ * C, q, by positivity, fun H hH => ?_⟩
    rw [d.f_smul, norm_mul, mul_assoc, mul_assoc, ← mul_assoc C]
    gcongr; exact h H hH
theorem Dat.moderateGrowthVectors_mono {θ θ' : (Fin r → ℝ) → ℝ} (h : ∀ H, InPositiveChamber H → θ H ≤ θ' H) : d.Gd θ ≤ d.Gd θ' := fun _ hv v' =>
  let ⟨C, q, c, b⟩ := hv v'
  ⟨C, q, c, fun H hH => (b H hH).trans (by gcongr; exact h H hH)⟩
theorem Dat.gain {θ} (h : d.Gd θ = ⊤) (i : Fin r) {u} (hu : u ∈ MatrixUnitRightIdeal fun a b => nu N i a < nu N i b) (v) :
    d.A u v ∈ d.Gd fun H => θ H - al i H := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, b, w, s, rfl⟩ := hu
    intro v'
    obtain ⟨v'', e⟩ := d.mv a b v'
    obtain ⟨C, q, c, k⟩ := (h ▸ Submodule.mem_top : d.A w v ∈ d.Gd θ) v''
    refine ⟨C, q, c, fun H hH => ?_⟩
    beta_reduce
    rw [map_mul, Module.End.mul_apply, Dat.f, e, mul_left_comm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, sub_eq_neg_add (θ H), Real.exp_add, mul_left_comm, mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.2 (wl_sub_wl_le_neg_al hH i s)) (k H hH) (norm_nonneg _) (Real.exp_pos _).le
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ _ hb
def ell (θ H : Fin r → ℝ) : ℝ := ∑ j, θ j * al j H
theorem ell_add (θ H : Fin r → ℝ) (i : Fin r) (t : ℝ) : ell θ (H + t • om i) = ell θ H + θ i * t := by
  simp [ell, simpleRoot_add_smul_coweight, mul_add, Finset.sum_add_distrib]
theorem ell_update (θ H : Fin r → ℝ) (i : Fin r) (s : ℝ) : ell (Function.update θ i s) H = ell θ H + (s - θ i) * al i H := by
  rw [ell, ell, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)], Function.update_self]
  ring
theorem Dat.one {θ : Fin r → ℝ} (h : d.Gd (ell θ) = ⊤) (i : Fin r) {s ρ : ℝ} (hs : s < 0) (hr : ρ ≤ s ∨ 0 ≤ ρ)
    (dec : 0 ≤ ρ → ∀ v v' H, InPositiveChamber H → Tendsto (fun t : ℝ => (Real.exp (-ρ * t) : ℂ) * d.f v v' (H + t • om i)) atTop (𝓝 0)) {v : d.V}
    (hv : d.T i v - (ρ : ℂ) • v ∈ d.Gd (ell (Function.update θ i s))) : v ∈ d.Gd (ell (Function.update θ i s)) := by
  intro v'
  obtain ⟨C, q, c, b⟩ := hv v'
  have der : ∀ H t, HasDerivAt (fun t : ℝ => d.f v v' (H + t • om i))
      (d.f (d.T i v - (ρ : ℂ) • v) v' (H + t • om i) + ρ * d.f v v' (H + t • om i)) t := fun H t => by
    rw [← d.f_smul, ← d.f_add, sub_add_cancel]; exact d.deriv v v' H i t
  generalize d.T i v - (ρ : ℂ) • v = w at b der
  rcases hr with hr | hr
  · obtain ⟨C0, q0, c0, b0⟩ := (h ▸ Submodule.mem_top : v ∈ d.Gd (ell θ)) v'
    refine ⟨C0 + C, max q0 (q + 1), by positivity, fun H hH => ?_⟩
    have t0 := cham_iff_al_nonneg.1 hH i
    have tH : al i H ≤ 1 + ‖H‖ := by
      linarith [al_le_apply_of_cham hH i le_rfl, (le_abs_self _).trans (norm_le_pi_norm H i)]
    obtain ⟨H', e, z, h'⟩ : ∃ H', H = H' + al i H • om i ∧ al i H' = 0 ∧ InPositiveChamber H' :=
      ⟨H + (-al i H) • om i, by module, by simp [simpleRoot_add_smul_coweight, -neg_smul], cham_add_smul_om hH i le_rfl⟩
    generalize al i H = t at e t0 tH
    have nm : ∀ x ∈ Set.Icc 0 t, ‖H' + x • om i‖ ≤ ‖H‖ := fun x hx => by
      have := norm_mono (cham_add_smul_om h' i (t := x) (by linarith [hx.1])) i (t := t - x) (by linarith [hx.2])
      rwa [add_assoc, ← add_smul, add_sub_cancel, ← e] at this
    have k := norm_le_of_linear_ode (der H') hr t0 (M := C * Real.exp (ell θ H') * (1 + ‖H‖) ^ q) fun x hx => by
      refine (b _ (cham_add_smul_om h' i (by linarith [hx.1]))).trans ?_
      rw [ell_add, ell_update, z, Function.update_self, mul_zero, add_zero, Real.exp_add, ← mul_assoc, mul_right_comm]
      gcongr; exact nm x hx
    have k0 := b0 H' h'
    have n0 := nm 0 ⟨le_rfl, t0⟩
    simp only [← e, zero_smul, add_zero] at k n0
    have o : 1 ≤ 1 + ‖H‖ := by simp
    refine k.trans ?_
    conv_rhs => rw [e, ell_add, ell_update, z, Function.update_self, mul_zero, add_zero, Real.exp_add, ← e]
    calc _ ≤ Real.exp (s * t) * (C0 * Real.exp (ell θ H') * (1 + ‖H‖) ^ max q0 (q + 1) +
          C * Real.exp (ell θ H') * (1 + ‖H‖) ^ max q0 (q + 1)) := by
          gcongr _ * (?_ + ?_)
          · refine k0.trans ?_
            gcongr _ * ?_
            exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ o (le_max_left _ _))
          · rw [mul_assoc]; gcongr _ * ?_
            refine le_trans ?_ (pow_le_pow_right₀ o (le_max_right _ _))
            rw [pow_succ]; gcongr
      _ = _ := by ring
  · have hγ : 0 < -s / 2 := by linarith
    obtain ⟨K, k0, hK⟩ := pow_le_exp q hγ
    refine ⟨C * K / (-s / 2), q, by positivity, fun H hH => ?_⟩
    have t0 := cham_iff_al_nonneg.1 hH i
    have k := norm_le_of_hasDerivAt_exp_decay (t := 0) (der H) hr hγ (dec hr v v' H hH)
      (M := C * K * Real.exp (ell (Function.update θ i s) H) * (1 + ‖H‖) ^ q) fun x hx => by
      refine (b _ (cham_add_smul_om hH i (by linarith))).trans ?_
      have : 1 + ‖H + x • om i‖ ≤ (1 + ‖H‖) * (1 + x) := by
        have := norm_add_le H (x • om i)
        rw [norm_smul, Real.norm_of_nonneg hx] at this
        nlinarith [norm_fundamentalCoweight_le_one i, norm_nonneg H]
      rw [ell_add, Function.update_self, Real.exp_add, show -(-s / 2) * (x - 0) = s * x + -s / 2 * x by ring, Real.exp_add]
      calc _ ≤ C * (Real.exp _ * Real.exp _) * ((1 + ‖H‖) ^ q * (K * Real.exp (-s / 2 * x))) := by
            gcongr _ * ?_
            refine (pow_le_pow_left₀ (by positivity) this _).trans ?_
            rw [mul_pow]; gcongr; exact hK x hx
        _ = _ := by ring
    simp only [zero_smul, add_zero] at k
    exact k.trans (le_of_eq (by ring))
def rt (lam : Fin N → ℝ) (i : Fin r) (w : Equiv.Perm (Fin N)) : ℝ := ∑ a, (nu N i a : ℝ) * lam (w a)
open Polynomial in
theorem Dat.step {lam : Fin N → ℝ} (hA : ∀ k, d.A (trace (ElementaryImageMatrix io ^ k)) = algebraMap ℂ _ (pp (fun a => lam a) k))
    {θ : Fin r → ℝ} (h : d.Gd (ell θ) = ⊤) (i : Fin r) {s : ℝ} (hs : s < 0) (hθ : θ i - 1 ≤ s)
    (hr : ∀ w, rt lam i w < 0 → rt lam i w ≤ s)
    (dec : ∀ w, 0 ≤ rt lam i w → ∀ v v' H, InPositiveChamber H →
      Tendsto (fun t : ℝ => (Real.exp (-rt lam i w * t) : ℂ) * d.f v v' (H + t • om i)) atTop (𝓝 0)) :
    d.Gd (ell (Function.update θ i s)) = ⊤ := by
  obtain ⟨u, hu, e⟩ := key (nu_mono i) (nu_sum i) (fun a => lam a) d.A hA
  have e' : ∀ w : Equiv.Perm (Fin N), ∑ a, (nu N i a : ℂ) * lam (w a) = rt lam i w := fun w => by simp [rt]
  simp only [e'] at e
  have k : ∀ (S : Finset (Equiv.Perm (Fin N))) v, aeval (d.T i) (∏ w ∈ S, (X - C (rt lam i w : ℂ))) v ∈
      d.Gd (ell (Function.update θ i s)) → v ∈ d.Gd (ell (Function.update θ i s)) := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert w S hw ih =>
      intro v hv
      rw [Finset.prod_insert hw, mul_comm, map_mul, Module.End.mul_apply] at hv
      refine d.one h i hs ((lt_or_ge (rt lam i w) 0).imp (hr w) id) (dec w) ?_
      simpa [Module.algebraMap_end_apply] using ih _ hv
  refine eq_top_iff.2 fun v _ => k Finset.univ v ?_
  rw [Dat.T, e]
  refine d.moderateGrowthVectors_mono (fun H hH => ?_) (d.gain h i hu v)
  rw [ell_update]; nlinarith [cham_iff_al_nonneg.1 hH i]
theorem Dat.mono {θ θ' : Fin r → ℝ} (h : d.Gd (ell θ) = ⊤) (l : θ ≤ θ') : d.Gd (ell θ') = ⊤ :=
  eq_top_iff.2 (h.ge.trans (d.moderateGrowthVectors_mono fun _ hH => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (l j) (cham_iff_al_nonneg.1 hH j)))
theorem Dat.all {lam : Fin N → ℝ}
    (hA : ∀ k, d.A (trace (ElementaryImageMatrix io ^ k)) = algebraMap ℂ _ (pp (fun a => lam a) k))
    (h : d.Gd (ell 0) = ⊤) {μ : Fin r → ℝ} (hr : ∀ i w, rt lam i w < 0 → rt lam i w ≤ μ i)
    (dec : ∀ i w, 0 ≤ rt lam i w → ∀ v v' H, InPositiveChamber H →
      Tendsto (fun t : ℝ => (Real.exp (-rt lam i w * t) : ℂ) * d.f v v' (H + t • om i)) atTop (𝓝 0)) : d.Gd (ell μ) = ⊤ := by
  have k1 : ∀ i θ, d.Gd (ell θ) = ⊤ → θ i = 0 → d.Gd (ell (Function.update θ i (μ i))) = ⊤ := fun i θ h z => by
    rcases le_or_gt 0 (μ i) with l | l
    · exact d.mono h (le_update_iff.2 ⟨z ▸ l, fun _ _ => le_rfl⟩)
    have : ∀ k : ℕ, d.Gd (ell (Function.update θ i (max (μ i) (-k)))) = ⊤ := fun k => by
      induction k with
      | zero => rwa [Nat.cast_zero, neg_zero, max_eq_right l.le, ← z, Function.update_eq_self]
      | succ k ih =>
        have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
        have := d.step hA ih i (s := max (μ i) (-(k + 1 : ℕ))) (max_lt l (by push_cast; linarith)) (by
          rw [Function.update_self, sub_le_iff_le_add, ← max_add_add_right]; push_cast
          exact max_le_max (by linarith) (by linarith)) (fun w a => (hr i w a).trans (le_max_left _ _)) (dec i)
        rwa [Function.update_idem] at this
    obtain ⟨k, hk⟩ := exists_nat_ge (-μ i)
    have := this k
    rwa [max_eq_left (by linarith)] at this
  have k2 : ∀ S : Finset (Fin r), d.Gd (ell fun j => if j ∈ S then μ j else 0) = ⊤ := fun S => by
    induction S using Finset.induction_on with
    | empty => exact h
    | insert i S hi ih =>
      convert k1 i _ ih (if_neg hi) using 3
      funext j; by_cases e : j = i <;> simp [e]
  simpa using k2 Finset.univ
end UnitaryWhittaker.Hs
end
end
section
open Matrix Filter Topology Finset
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Hs
open LocalHarmonicAnalysis LocalHarmonicAnalysis.Hs AutomorphicComparison
variable {N r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ} {η : ℂ} {U : Matrix ι (Fin N) ℂ}
  {π : UnitaryContinuousRep (UC S)}
def dat (hS : IsHermitianInvolution S) (f : Fr S r η U) (d : Diff π) : Dat N r where
  V := d.D
  A := ConjugatedEnvelopingAction d f
  c v' H := (coL π v' (aH hS f H)).toLinearMap ∘ₗ d.D.subtype
  der v v' H i t := by
    have h0 := d.der _ _ (aH_oneParameter f hS (om i)) v
    have h1 := ((coL π (v' : π.E) (aH hS f (H + t • om i))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h0
    rw [← sub_self t] at h1
    simp only [wl_om_eq_nu, Complex.ofReal_intCast] at h1
    rw [Aa_io_eq_L_cj]
    refine (h1.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => ?_)
    show ⟪v'.1, π.ρ _ v.1⟫_ℂ = ⟪v'.1, π.ρ _ (π.ρ _ v.1)⟫_ℂ
    rw [← π.mul, ← aH_add_smul_eq_mul, add_assoc, ← add_smul, add_sub_cancel]
  mv a b v' := ⟨d.L (S * (cj U (single a b 1))ᴴ * S) v', fun w H => by
    rw [Aa_io_eq_L_cj]
    refine move d hS _ _ _ ?_ w v'
    show cj U (dg N H) * _ = _ * cj U (dg N H)
    rw [← Complex.coe_smul, ← map_smul, cj_mul_cj₂ f, cj_mul_cj₂ f]
    congr 1; ext x y
    simp only [dg, diagonal_mul, mul_diagonal, Matrix.smul_apply, single_apply, smul_eq_mul]
    split_ifs with q
    · obtain ⟨rfl, rfl⟩ := q
      rw [mul_one, mul_one, ← Complex.ofReal_mul, ← Real.exp_add, sub_add_cancel]
    · simp⟩
theorem rt_eq_sum_sub_sum (lam : Fin N → ℝ) (i : Fin r) (w : Equiv.Perm (Fin N)) : rt lam i w =
    ∑ a with ((a : Fin N).rev : ℕ) ≤ i, lam (w a) - ∑ a with ((a : Fin N) : ℕ) ≤ i, lam (w a) := by
  simp [rt, nu, sub_mul, sum_filter]
theorem rt_le_neg_of_spread (hr : 2 * r ≤ N) (e : Fin N ≃ ι) {lam : ι → ℝ} {k : ℝ} (h : Spread k lam) (i : Fin r) (w)
    (l : rt (fun a => lam (e a)) i w < 0) : rt (fun a => lam (e a)) i w ≤ -k := by
  rw [rt_eq_sum_sub_sum] at l ⊢
  have := h ((univ.filter fun a : Fin N => (a.rev : ℕ) ≤ i).map (w.trans e).toEmbedding)
    ((univ.filter fun a : Fin N => (a : ℕ) ≤ i).map (w.trans e).toEmbedding)
    ((Finset.disjoint_map _).2 (disjoint_filter.2 fun a _ p q => by have := i.2; rw [Fin.val_rev] at p; omega))
    (by rw [card_map, card_map]; exact card_equiv Fin.revPerm (by simp [-Fin.val_rev]))
  simp only [sum_map] at this
  exact this l
theorem rt_ne_zero_of_injective (hr : 2 * r ≤ N) {lam : Fin N → ℝ} (h : Function.Injective lam) (i : Fin r) (z : (i : ℕ) = 0) (w) :
    rt lam i w ≠ 0 := by
  have := i.2
  rw [rt_eq_sum_sub_sum, show (univ.filter fun a : Fin N => (a.rev : ℕ) ≤ i) = {⟨N - 1, by omega⟩} by
      ext a; have := a.2; simp [Fin.ext_iff]; omega,
    show (univ.filter fun a : Fin N => (a : ℕ) ≤ i) = {⟨0, by omega⟩} by ext a; simp [Fin.ext_iff]; omega,
    sum_singleton, sum_singleton, sub_ne_zero]
  intro e
  have := congrArg Fin.val (w.injective (h e))
  simp only at this; omega
theorem orb_basis (d : Diff π) {u : π.E} (hu : u ∈ d.D) : ∃ (m : ℕ) (b : Fin m → d.D),
    ∀ k ∈ RealUnitaryMaximalCompact S, ∃ c : Fin m → ℂ, (∀ i, ‖c i‖ ≤ ‖u‖) ∧ π.ρ k u = ∑ i, c i • (b i : π.E) := by
  let W := Submodule.span ℂ ((fun k => π.ρ k u) '' (RealUnitaryMaximalCompact S : Set _))
  have : FiniteDimensional ℂ W := d.kf u hu
  have le : W ≤ d.D := Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact d.compact_stable k hk u hu)
  let b := stdOrthonormalBasis ℂ W
  refine ⟨_, fun i => ⟨b i, le (b i).2⟩, fun k hk => ?_⟩
  let x : W := ⟨π.ρ k u, Submodule.subset_span ⟨k, hk, rfl⟩⟩
  refine ⟨fun i => inner ℂ (b i) x, fun i => (norm_inner_le_norm _ _).trans (le_of_eq ?_), ?_⟩
  · rw [b.orthonormal.1 i, one_mul]; exact (π.ρ k).norm_map u
  · simpa using congrArg Subtype.val (b.sum_repr' x).symm
theorem good (hS : IsHermitianInvolution S) (f : Fr S r η U) (d : Diff π) (hr : 2 * r ≤ N) (N1 : 1 ≤ N) (e : Fin N ≃ ι) {lam : ι → ℝ}
    {k : ℝ} (hI : d.Inf fun i => lam i) (inj : Function.Injective lam) (sp : Spread k lam)
    (ap : ∀ u ∈ d.D, ∀ u' ∈ d.D, ∃ C, ∀ g, ‖⟪u', π.ρ g u⟫_ℂ‖ ≤ C * hgt g ^ (-((N : ℝ) - 1) / 2)) :
    (dat hS f d).Gd (ell fun _ => -k) = ⊤ := by
  have bd : ∀ v v' : d.D, ∃ C, 0 ≤ C ∧ ∀ H, ‖(dat hS f d).f v v' H‖ ≤ C * Real.exp (-2 * ∑ i : Fin r, (i : ℕ) * H i) :=
    fun v v' => by
    obtain ⟨C, h⟩ := ap v v.2 v' v'.2
    refine ⟨|C|, abs_nonneg _, fun H => ?_⟩
    have a := exp_two_mul_sum_le_hgt_aH hS f hr H
    have p := Real.exp_pos (2 * ∑ i, H i)
    have n1 : (1 : ℝ) ≤ N := by exact_mod_cast N1
    have b := ((h (aH hS f H)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (p.le.trans a) _))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos p a (by linarith)) (abs_nonneg C))
    unfold Dat.f
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_left_comm, ← Real.exp_mul, ← Real.exp_add, rho_eq (by omega)]
    congr 2
    simp only [mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have pos : ∀ H : Fin r → ℝ, InPositiveChamber H → 0 ≤ ∑ i : Fin r, (i : ℕ) * H i := fun H h =>
    sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (h.2 i)
  refine (dat hS f d).all (lam := fun a => lam (e a)) (fun k => ?_) (eq_top_iff.2 fun v _ v' => ?_)
    (fun i w => rt_le_neg_of_spread hr e sp i w) fun i w hw v v' H hH => ?_
  · exact (Aa_trace_pow d f k).trans ((hI k).trans (congrArg _ (perelomovPopov_comp_equiv e (fun i => lam i) k).symm))
  · obtain ⟨C, c, h⟩ := bd v v'
    refine ⟨C, 0, c, fun H hH => (h H).trans ?_⟩
    have := pos H hH
    simp only [ell, Pi.zero_apply, zero_mul, sum_const_zero, pow_zero, mul_one]
    gcongr; linarith
  obtain ⟨C, c, h⟩ := bd v v'
  have γ : 0 < rt (fun a => lam (e a)) i w + 2 * ∑ j : Fin r, (j : ℕ) * om i j := by
    by_cases z : (i : ℕ) = 0
    · have := lt_of_le_of_ne hw (rt_ne_zero_of_injective hr (inj.comp e.injective) i z w).symm
      linarith [pos _ (cham_om i)]
    · have := single_le_sum (f := fun j : Fin r => ((j : ℕ) : ℝ) * om i j)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) ((cham_om i).2 j)) (mem_univ i)
      have p : (0 : ℝ) < (i : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero z
      simp only [show om i i = 1 from if_pos le_rfl] at this
      linarith
  generalize rt (fun a => lam (e a)) i w = ρ at γ
  have l := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop γ)).const_mul C
  rw [mul_zero] at l
  refine squeeze_zero_norm (fun t => ?_) l
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (h _) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  have := pos H hH
  have s : ∑ j : Fin r, (j : ℕ) * (H + t • om i) j = ∑ j : Fin r, (j : ℕ) * H j + t * ∑ j : Fin r, (j : ℕ) * om i j := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
  simp only [Function.comp, id, s]
  gcongr; linarith
end Hs
open Hs LocalHarmonicAnalysis LocalHarmonicAnalysis.Hs AutomorphicComparison
theorem coefficientDecayImprovement_holds : CoefficientDecayImprovement := by
  intro ι _ _ S hS π d lam k hI inj sp ap κ hκ u hu u' hu'
  have n1 : ∀ g : UC S, 1 ≤ nrm g := fun g => le_add_of_nonneg_right (by positivity)
  by_cases tr : κ ≤ 0 ∨ Fintype.card ι = 0
  · refine ⟨‖u'‖ * ‖u‖, fun g => (norm_inner_le_norm _ _).trans ?_⟩
    rw [(π.ρ g).norm_map]
    refine le_mul_of_one_le_right (by positivity) ?_
    rcases tr with h | h
    · exact Real.one_le_rpow (n1 g) (by linarith)
    · have := Fintype.card_eq_zero_iff.1 h
      simp [nrm]
  obtain ⟨κ0, N0⟩ := not_or.1 tr
  obtain ⟨η, r, hr, fr⟩ := frame hS
  obtain ⟨U, -, -, f, -⟩ := fr 0 (by simp [IsHermitian]) (by simp)
  have G := good hS f d hr (by omega) (Fintype.equivFin ι).symm hI inj sp ap
  obtain ⟨m, b, hb⟩ := orb_basis d hu
  obtain ⟨m', b', hb'⟩ := orb_basis d hu'
  choose C q c0 h using fun i j => (G ▸ Submodule.mem_top : b i ∈ (dat hS f d).Gd _) (b' j)
  choose K K0 hK using fun i j => pow_le_exp (q i j) (sub_pos.2 hκ)
  set B : ℝ := 1 + Fintype.card ι * (Fintype.card ι * ((Fintype.card ι : ℕ) + 1)) with hB
  have B0 : 0 < B := by positivity
  refine ⟨(∑ i, ∑ j, ‖u‖ * ‖u'‖ * (C i j * K i j)) * B ^ κ, fun g => ?_⟩
  obtain ⟨k1, hk, k', hk', H, hH, rfl, nb⟩ := exists_cartan_decomposition_norm_le hS hr f fr g
  have nb' : Real.exp (-κ * sz H) ≤ B ^ κ * nrm (k1 * aH hS f H * k') ^ (-κ) := by
    have := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (n1 _)) nb (by linarith : -κ ≤ 0)
    rw [Real.mul_rpow B0.le (Real.exp_pos _).le, ← Real.exp_mul, Real.rpow_neg B0.le, inv_mul_le_iff₀ (by positivity),
      mul_comm (sz H)] at this
    exact this
  rw [mul_assoc _ (B ^ κ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left nb' (sum_nonneg fun i _ => sum_nonneg fun j _ => by
    have := c0 i j; have := K0 i j; positivity))
  obtain ⟨c, c1, e⟩ := hb k' hk'
  obtain ⟨c', c1', e'⟩ := hb' k1⁻¹ (inv_mem hk)
  rw [mul_assoc, π.mul, adj, π.mul, e, e']
  simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right, mul_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
  have t := h i j H hH
  have ρ0 : 0 ≤ rho (Fintype.card ι) H := by
    rw [rho_eq (by omega)]
    refine sum_nonneg fun a _ => mul_nonneg ?_ (hH.2 a)
    have : 2 * (a : ℕ) + 1 ≤ Fintype.card ι := by have := a.2; omega
    have : (2 * (a : ℕ) + 1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast this
    linarith
  unfold Dat.f at t
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    show ell (fun _ => -k) H = -k * sz H from (mul_sum ..).symm] at t
  have t2 : ‖⟪(b' j : π.E), π.ρ (aH hS f H) (b i)⟫_ℂ‖ ≤ C i j * K i j * Real.exp (-κ * sz H) := by
    refine ((le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ρ0)).trans t).trans ?_
    have := c0 i j
    calc _ ≤ C i j * Real.exp (-k * sz H) * (K i j * Real.exp ((k - κ) * sz H)) := by
          gcongr _ * ?_
          exact (pow_le_pow_left₀ (by positivity) (by linarith [norm_le_sz hH]) _).trans (hK i j _ (sz_nonneg hH))
      _ = _ := by rw [show -κ * sz H = -k * sz H + (k - κ) * sz H by ring, Real.exp_add]; ring
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  calc _ ≤ ‖u‖ * (‖u'‖ * (C i j * K i j * Real.exp (-κ * sz H))) := by
        gcongr
        · exact c1 i
        · exact c1' j
    _ = _ := by ring
end UnitaryWhittaker
end
end
