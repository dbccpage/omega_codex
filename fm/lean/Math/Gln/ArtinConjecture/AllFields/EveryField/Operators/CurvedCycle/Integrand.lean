import Gln.ArtinConjecture.AllFields.EveryField.Operators.GaussianIntegralDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaCocycle
noncomputable section
open Matrix Filter Topology
namespace ArtinAllFields.EF.Op.CurvedCycle.Cv
open ArtinSoluble.L.Op ArtinSoluble.L.Op.Th
variable {k L I D : Type} [Field k] [NumberField k] [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {σ : k →+* ℂ} {δ : D → I → k} (G : Data L σ δ) (o : L ⊕ I ⊕ I ≃ D ⊕ L) (a b : L) (c : ℝ) (τ τ' : D → ℝ) (s : L → ℝ) (w : L ⊕ I ⊕ I → ℝ) (z : L ⊕ I ⊕ I → ℂ)

def nu (d : D) : Matrix (L ⊕ I ⊕ I) (L ⊕ I ⊕ I) ℂ := (G.ν (δ d)).map σ
def mv : Matrix (L ⊕ I ⊕ I) (L ⊕ I ⊕ I) ℂ := 1 - ∑ d, (τ d : ℂ) • nu G d
def wt : L ⊕ I ⊕ I → ℝ := Sum.elim s (Sum.elim (fun _ => s a) fun _ => c * s b)
def lin : L ⊕ I ⊕ I → ℂ := fun j => w j * star (z j)
def qf : ℝ := ∑ j, w j * ‖z j‖ ^ 2
def jac : D ⊕ L → L ⊕ I ⊕ I → ℂ :=
  Sum.elim (fun d => -(lin (wt a b c s) z ᵥ* nu G d + lin (wt a b c s) (nu G d *ᵥ z))) fun i => lin (wt a b c (Pi.single i 1)) z
def poly : ℂ := G.P.eval (lin (wt a b c s) z) * G.R.eval (star z) * (of fun j => jac G a b c s z (o j)).det
def pt : (D ⊕ L) ⊕ Unit → ℝ := Sum.elim (Sum.elim τ s) fun _ => c

theorem nu_eq (d) : nu G d = fromBlocks 0 (fromCols 0 (∑ i, σ (δ d i) • (G.β i).map σ)) (fromRows (∑ i, σ (δ d i) • (G.α i).map σ) 0) 0 := by
  ext (i | i | i) (j | j | j) <;> simp [nu, Rad.ν, Matrix.sum_apply]

theorem nu_mul (d d') : nu G d * nu G d' = 0 := by
  rw [nu, nu, ← Matrix.map_mul]
  simp [Rad.ν, Finset.sum_mul, Finset.mul_sum, fromBlocks_multiply, fromCols_mul_fromRows, G.zero]

theorem nu_mv (d) : nu G d * mv G τ = nu G d := by simp [mv, mul_sub, Finset.mul_sum, nu_mul]

theorem mv_neg : mv G (-τ) * mv G τ = 1 := by
  nth_rw 1 [mv]; simp [add_mul, Finset.sum_mul, nu_mv]; simp [mv]

theorem det_mv : (mv G τ).det = 1 := by
  have := (isNilpotent_charpoly_sub_pow_of_isNilpotent (M := ∑ d, (τ d : ℂ) • nu G d) ⟨2, by simp [sq, Finset.sum_mul, Finset.mul_sum, nu_mul]⟩).eq_zero
  simpa [eval_charpoly, mv] using congrArg (Polynomial.eval 1) (sub_eq_zero.1 this)

theorem mv_ind {f : Matrix (L ⊕ I ⊕ I) (L ⊕ I ⊕ I) ℂ → ℂ} (hf : Continuous f) {y} (h : ∀ m, f (1 + (G.ν m).map σ) = y) : f (mv G τ) = y := by
  refine (DenseRange.piMap fun _ : D => Rat.denseRange_cast (𝕜 := ℝ)).induction_on τ (isClosed_eq (by unfold mv; fun_prop) continuous_const) fun q => ?_
  rw [← h (-∑ d, q d • δ d), mv, sub_eq_add_neg]; congr 2; ext i j
  simp only [nu, Rad.ν, map_apply, Matrix.sum_apply, Matrix.neg_apply, Matrix.smul_apply]
  simp [Finset.mul_sum, Finset.sum_mul, Rat.smul_def, mul_assoc]
  exact Finset.sum_comm

theorem P_mv : G.P.eval (z ᵥ* mv G τ) = G.P.eval z :=
  mv_ind G τ (f := fun g => G.P.eval (z ᵥ* g)) (G.P.continuous_eval.comp (by fun_prop)) fun m => by simpa [vecMul_add] using G.invP m z

theorem R_mv : G.R.eval (star (mv G τ *ᵥ z)) = G.R.eval (star z) :=
  mv_ind G τ (f := fun g => G.R.eval (star (g *ᵥ z))) (G.R.continuous_eval.comp (by fun_prop)) fun m => by simpa [add_mulVec] using G.invR m z

theorem form_eq (ρ) : G.form c s ρ τ *ᵥ star z = lin (Sum.elim s (Sum.elim (fun _ => ρ) fun _ => c)) (mv G τ *ᵥ z) ᵥ* mv G τ := by
  change ((mv G τ)ᵀ * _ * (mv G τ).map star) *ᵥ _ = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose]; congr 1; ext j
  rw [mulVec_diagonal]; simp [lin, mulVec, dotProduct]

theorem diff : Differentiable ℝ fun p : (L ⊕ I ⊕ I → ℝ) × (D → ℝ) => lin p.1 (mv G p.2 *ᵥ z) ᵥ* mv G p.2 := by
  refine differentiable_pi.2 fun j => ?_
  have : Differentiable ℝ Complex.ofReal := Complex.ofRealCLM.differentiable
  simp only [vecMul, mulVec, dotProduct, lin, mv, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem measurable_theta : Measurable (G.theta c o) := by
  have := Th.countable (k := k)
  have u (z) : Measurable (G.u c z) := by
    unfold Data.u; simp only [form_eq]
    refine (diff G z).continuous.measurable.comp (f := fun x : D ⊕ L → ℝ => (_, x ∘ .inl)) (.prodMk (measurable_pi_iff.2 ?_) (by fun_prop))
    rintro (j | j | j)
    exacts [measurable_pi_apply _, Measurable.iInf fun _ => measurable_pi_apply _, Measurable.const_mul (f := fun x : D ⊕ L → ℝ => ⨆ i, x (.inr i)) (.iSup fun _ => measurable_pi_apply _) c]
  refine Measurable.tsum fun l => ((((G.P.continuous_eval.measurable.comp (u _)).const_mul _).mul_const _).mul
    ((continuous_const.dotProduct continuous_id).measurable.comp (u _)).neg.cexp).mul ?_
  simp only [det_apply', of_apply]
  exact Finset.measurable_sum _ fun _ _ => (Finset.measurable_prod _ fun j _ => (measurable_pi_apply j).comp (measurable_fderiv_apply_const ℝ _ _)).const_mul _

theorem fderiv_of_quad {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x v A} (B)
    (hf : DifferentiableAt ℝ f x) (h : ∀ t : ℝ, f (x + t • v) = f x + t • A + t ^ 2 • B) : fderiv ℝ f x v = A := by
  rw [← hf.lineDeriv_eq_fderiv, lineDeriv]; simp only [h]
  exact ((((hasDerivAt_id (0 : ℝ)).smul_const A).const_add (f x)).add ((hasDerivAt_pow 2 (0 : ℝ)).smul_const B)).deriv.trans (by simp)

variable {a b s} (inj : s.Injective) (ha : ∀ i, s a ≤ s i) (hb : ∀ i, s i ≤ s b)
include inj ha hb in
theorem fderiv_u (j) : fderiv ℝ (G.u c z) (Sum.elim τ s) (Pi.single j 1) = jac G a b c s (mv G τ *ᵥ z) j ᵥ* mv G τ := by
  have near (i j) (h : s i ≤ s j) : ∀ᶠ x : D ⊕ L → ℝ in 𝓝 (Sum.elim τ s), x (.inr i) ≤ x (.inr j) := by
    obtain h | h := h.eq_or_lt
    · simp [inj h]
    · exact ((continuous_apply (Sum.inr i)).continuousAt.eventually_lt (continuous_apply (Sum.inr j)).continuousAt h).mono fun _ => le_of_lt
  have e : G.u c z =ᶠ[𝓝 (Sum.elim τ s)] fun x => lin (wt a b c (x ∘ .inr)) (mv G (x ∘ .inl) *ᵥ z) ᵥ* mv G (x ∘ .inl) := by
    filter_upwards [eventually_all.2 fun i => near _ _ (ha i), eventually_all.2 fun i => near _ _ (hb i)] with x ha hb
    have : Nonempty L := ⟨a⟩
    rw [Data.u, form_eq, le_antisymm (ciSup_le hb) (Finite.le_ciSup (fun i => x (.inr i)) b), le_antisymm (Finite.ciInf_le (fun i => x (.inr i)) a) (le_ciInf ha)]; rfl
  have d : Differentiable ℝ fun x : D ⊕ L → ℝ => lin (wt a b c (x ∘ .inr)) (mv G (x ∘ .inl) *ᵥ z) ᵥ* mv G (x ∘ .inl) :=
    (diff G z).comp (f := fun x : D ⊕ L → ℝ => (wt a b c (x ∘ .inr), x ∘ .inl)) (.prodMk (differentiable_pi.2 (by
      rintro (j | j | j) <;> simp only [wt, Sum.elim_inl, Sum.elim_inr, Function.comp] <;> fun_prop)) (by unfold Function.comp; fun_prop))
  rw [e.fderiv_eq]
  obtain j | j := j
  · refine fderiv_of_quad (lin (wt a b c s) (nu G j *ᵥ z) ᵥ* nu G j) (d _) fun t => ?_
    have h1 : (Sum.elim τ s + t • Pi.single (.inl j) 1 : D ⊕ L → ℝ) ∘ .inr = s := by ext; simp
    have h2 : mv G ((Sum.elim τ s + t • Pi.single (.inl j) 1 : D ⊕ L → ℝ) ∘ .inl) = mv G τ - t • nu G j := by
      simp only [mv, Complex.coe_smul]; simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, sub_sub]
    have h3 (w) (y y' : L ⊕ I ⊕ I → ℂ) : lin w (y - t • y') = lin w y - t • lin w y' := by ext; simp [lin]; ring
    simp only [h1, h2, h3, jac, Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, sub_mulVec, smul_mulVec, vecMul_sub, sub_vecMul, smul_vecMul, vecMul_smul,
      neg_vecMul, add_vecMul, vecMul_vecMul, mulVec_mulVec, nu_mv]
    module
  · refine fderiv_of_quad 0 (d _) fun t => ?_
    have h1 : (Sum.elim τ s + t • Pi.single (.inr j) 1 : D ⊕ L → ℝ) ∘ .inl = τ := by ext; simp
    rw [h1, smul_zero, add_zero, Sum.elim_comp_inl, ← smul_vecMul, ← add_vecMul]; congr 1
    have h2 : (Sum.elim τ s + t • Pi.single (.inr j) 1 : D ⊕ L → ℝ) ∘ .inr = s + t • Pi.single j 1 := by ext; simp [Pi.single_apply]
    rw [h2]; ext (i | i | i) <;> simp [lin, wt, jac] <;> ring

include inj ha hb in
theorem theta_eq : G.theta c o (Sum.elim τ s) =
    ∑' l, G.ϕ l * poly G o a b c s (mv G τ *ᵥ σ ∘ l) * Real.exp (-qf (wt a b c s) (mv G τ *ᵥ σ ∘ l)) := by
  have : Nonempty L := ⟨a⟩
  refine tsum_congr fun l => ?_
  generalize σ ∘ l = z
  have e : G.u c z (Sum.elim τ s) = lin (wt a b c s) (mv G τ *ᵥ z) ᵥ* mv G τ := by
    simp only [Data.u, form_eq, Sum.elim_inr]
    rw [le_antisymm (ciSup_le hb) (Finite.le_ciSup s b), le_antisymm (Finite.ciInf_le s a) (le_ciInf ha)]; rfl
  have m (A : L ⊕ I ⊕ I → L ⊕ I ⊕ I → ℂ) : (of fun j => A j ᵥ* mv G τ) = of A * mv G τ := rfl
  have q (w) (y : L ⊕ I ⊕ I → ℂ) : lin w y ⬝ᵥ y = qf w y := by simp [lin, qf, dotProduct, mul_assoc, Complex.conj_mul']
  simp only [fderiv_u G c τ z inj ha hb]
  rw [m, det_mul, det_mv, e, P_mv, dotProduct_comm, ← dotProduct_mulVec, q, poly, R_mv]; push_cast; ring

variable (a b) in
theorem pol_poly : Pol fun (t : (D ⊕ L) ⊕ Unit → ℝ) z => poly G o a b (t (.inr ())) (fun i => t (.inl (.inr i))) (mv G (fun d => t (.inl (.inl d))) *ᵥ z) := by
  have w (j : L ⊕ I ⊕ I) : Pol fun (t : (D ⊕ L) ⊕ Unit → ℝ) (_ : L ⊕ I ⊕ I → ℂ) => wt a b (t (.inr ())) (fun i => t (.inl (.inr i))) j := by
    obtain j | j | j := j
    exacts [.t _, .t _, by simpa [wt] using (Pol.t _).mul (.t _)]
  have m (τ i j) : mv G τ i j = (1 : Matrix _ _ ℂ) i j + ∑ d, τ d * (-nu G d) i j := by simp [mv, Matrix.sum_apply, sub_eq_add_neg]
  have x (j) : Pol fun (t : (D ⊕ L) ⊕ Unit → ℝ) z => (mv G (fun d => t (.inl (.inl d))) *ᵥ z) j := by
    simp only [mulVec, dotProduct, m]; exact .sum fun i => ((Pol.c _).add (.sum fun d => (Pol.t _).mul (.c _))).mul (.x i)
  have y (j) : Pol fun (t : (D ⊕ L) ⊕ Unit → ℝ) z => star ((mv G (fun d => t (.inl (.inl d))) *ᵥ z) j) := by
    simp only [mulVec, dotProduct, m, star_sum, star_mul', star_add, show ∀ x : ℝ, star (x : ℂ) = x from Complex.conj_ofReal]
    exact .sum fun i => ((Pol.c _).add (.sum fun d => (Pol.t _).mul (.c _))).mul (.bar i)
  refine ((Pol.eval (fun j => (w j).mul (y j)) _).mul (.eval y _)).mul ?_
  simp only [det_apply', of_apply]
  refine .sum fun p => (Pol.c _).mul (.prod fun j => ?_)
  obtain d | i := o (p j)
  · convert (Pol.c (-1)).mul ((Pol.sum fun i => ((w i).mul (y i)).mul (.c (nu G d i j))).add ((w j).mul (.sum fun i => (Pol.c (star (nu G d j i))).mul (y i)))) using 3
    generalize mv G _ *ᵥ _ = z
    simp [jac, lin, vecMul, mulVec, dotProduct]
  · refine Pol.mul ?_ (y j)
    obtain j | j | j := j
    · simpa only [wt, Sum.elim_inl] using Pol.c _
    · simpa only [wt, Sum.elim_inl, Sum.elim_inr] using Pol.c _
    · simpa [wt] using (Pol.t _).mul (.c _)

end ArtinAllFields.EF.Op.CurvedCycle.Cv
