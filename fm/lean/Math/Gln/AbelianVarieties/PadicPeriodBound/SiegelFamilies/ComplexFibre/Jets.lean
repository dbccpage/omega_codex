import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.FamilyStatements
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.Jets

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.J
variable {g : ℕ} {κ : Type} [Fintype κ] {f : (Fin g → ℂ) → ℂ}

def rf (B S : Mat ℂ g) (f : (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) : ℂ := exp (z ⬝ᵥ S *ᵥ z) * f (B *ᵥ z)
def gr (f : (Fin g → ℂ) → ℂ) : Fin g → ℂ := fun k => pd k f 0
def HessianAtOrigin (f : (Fin g → ℂ) → ℂ) : Mat ℂ g := of fun k l => pd k (pd l f) 0

theorem analyticEverywhere_comp_mulVec (hf : AnalyticEverywhere f) (B : Mat ℂ g) : AnalyticEverywhere fun z => f (B *ᵥ z) := fun z =>
  (hf _).comp (f := fun z => B *ᵥ z) (analyticAt_pi_iff.2 fun l => analyticEverywhere_mulVec B l z)
theorem partialDeriv_comp_mulVec₄ (hf : AnalyticEverywhere f) (B : Mat ℂ g) (k z) : pd k (fun z => f (B *ᵥ z)) z = ∑ m, B m k * pd m f (B *ᵥ z) := by
  have h := (hf.has (B *ᵥ z)).comp z (LinearMap.toContinuousLinearMap (Matrix.toLin' B)).hasFDerivAt
  have h' : HasFDerivAt (fun z => f (B *ᵥ z)) _ z := h
  rw [pd, h'.fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_partialDeriv_dotProduct]
  simp [dotProduct, mul_comm]
theorem partialDeriv_sum_mul {G : κ → (Fin g → ℂ) → ℂ} (hG : ∀ j, AnalyticEverywhere (G j)) (c : κ → ℂ) (k z) :
    pd k (fun z => ∑ j, c j * G j z) z = ∑ j, c j * pd k (G j) z := by
  have := partialDeriv_linearRelation (f := fun z => ∑ j, c j * G j z) (A := 1) (B := c)
    (fun z => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hG j z)) hG (by simp) k z
  simpa using this
theorem analyticEverywhere_sum_mul {G : κ → (Fin g → ℂ) → ℂ} (hG : ∀ j, AnalyticEverywhere (G j)) (c : κ → ℂ) : AnalyticEverywhere fun z => ∑ j, c j * G j z :=
  fun z => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hG j z)
theorem gr_sum {G : κ → (Fin g → ℂ) → ℂ} (hG : ∀ j, AnalyticEverywhere (G j)) (c : κ → ℂ) (k) :
    gr (fun z => ∑ j, c j * G j z) k = ∑ j, c j * gr (G j) k := partialDeriv_sum_mul hG c k 0
theorem hs_sum {G : κ → (Fin g → ℂ) → ℂ} (hG : ∀ j, AnalyticEverywhere (G j)) (c : κ → ℂ) (k l) :
    HessianAtOrigin (fun z => ∑ j, c j * G j z) k l = ∑ j, c j * HessianAtOrigin (G j) k l := by
  simp only [HessianAtOrigin, of_apply]
  rw [funext (partialDeriv_sum_mul hG c l), partialDeriv_sum_mul (fun j => (hG j).pd l)]
theorem analyticEverywhere_reframe (hf : AnalyticEverywhere f) (B S : Mat ℂ g) : AnalyticEverywhere (rf B S f) := fun z =>
  (analyticEverywhere_quadraticForm S z).cexp.mul (analyticEverywhere_comp_mulVec hf B z)
theorem reframe_apply_zero (B S : Mat ℂ g) : rf B S f 0 = f 0 := by simp [rf]
theorem partialDeriv_reframe (hf : AnalyticEverywhere f) (B : Mat ℂ g) {S : Mat ℂ g} (hS : S.IsSymm) (l) : pd l (rf B S f) = fun z =>
    ((S *ᵥ z) l + (S *ᵥ z) l) * rf B S f z + ∑ m, B m l * rf B S (pd m f) z := by
  funext z
  have := partialDeriv_mul (analyticEverywhere_quadraticForm S z).differentiableAt.cexp (analyticEverywhere_comp_mulVec hf B z).differentiableAt l
  rw [partialDeriv_exp_quadraticForm hS, partialDeriv_comp_mulVec₄ hf] at this
  refine this.trans ?_
  simp only [rf, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun _ _ => by ring
theorem gradient_reframe (hf : AnalyticEverywhere f) (B : Mat ℂ g) {S : Mat ℂ g} (hS : S.IsSymm) : gr (rf B S f) = gr f ᵥ* B := by
  funext l
  simp [gr, partialDeriv_reframe hf B hS, reframe_apply_zero, vecMul, dotProduct, mul_comm]
theorem hessian_reframe (hf : AnalyticEverywhere f) (B : Mat ℂ g) {S : Mat ℂ g} (hS : S.IsSymm) : HessianAtOrigin (rf B S f) = (2 * f 0) • S + Bᵀ * HessianAtOrigin f * B := by
  ext k l
  have dl := (analyticEverywhere_mulVec S l 0).differentiableAt
  have a := fun m => analyticEverywhere_reframe (hf.pd m) B S
  have e := fun m => congrFun (gradient_reframe (hf.pd m) B hS) k
  simp only [gr] at e
  rw [HessianAtOrigin, of_apply, partialDeriv_reframe hf B hS, partialDeriv_add ((dl.fun_add dl).fun_mul (analyticEverywhere_reframe hf B S 0).differentiableAt)
    (analyticEverywhere_sum_mul a _ 0).differentiableAt, partialDeriv_mul (dl.fun_add dl) (analyticEverywhere_reframe hf B S 0).differentiableAt, partialDeriv_add dl dl,
    partialDeriv_mulVec, partialDeriv_sum_mul a, hS.apply k l]
  simp only [e, reframe_apply_zero, vecMul, dotProduct, Matrix.add_apply, Matrix.smul_apply, mul_apply, transpose_apply, HessianAtOrigin, of_apply, gr,
    mulVec_zero, Pi.zero_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem hs_symm (hf : AnalyticEverywhere f) : (HessianAtOrigin f).IsSymm := IsSymm.ext fun i j => partialDeriv_comm₂ hf j i 0
theorem reframe_neg_one_zero : rf (-1) 0 f = fun z => f (-z) := by
  funext z; simp [rf, neg_mulVec]
theorem gr_even (hf : AnalyticEverywhere f) (h : ∀ z, f (-z) = f z) : gr f = 0 := by
  have := gradient_reframe hf (-1) (S := 0) (by simp)
  rw [reframe_neg_one_zero, funext h, vecMul_neg, vecMul_one] at this
  funext k
  have := congrFun this k
  simp only [Pi.neg_apply] at this
  rw [Pi.zero_apply]
  linear_combination this / 2
theorem hs_odd (hf : AnalyticEverywhere f) (h : ∀ z, f (-z) = -f z) : HessianAtOrigin f = 0 ∧ f 0 = 0 := by
  have h0 : f 0 = 0 := by have := h 0; rw [neg_zero] at this; linear_combination this / 2
  refine ⟨?_, h0⟩
  have := hessian_reframe hf (-1) (S := 0) (by simp)
  have e := hs_sum (κ := Unit) (G := fun _ => f) (fun _ => hf) fun _ => -1
  simp only [Finset.univ_unique, Finset.sum_singleton, neg_mul, one_mul] at e
  rw [reframe_neg_one_zero, funext h] at this
  ext k l
  have := congrFun (congrFun this k) l
  rw [e] at this
  simp only [smul_zero, zero_add, transpose_neg, transpose_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.one_mul, Matrix.mul_one] at this
  rw [Matrix.zero_apply]
  linear_combination this / (-2)

open MvPolynomial
variable {θ : κ → (Fin g → ℂ) → ℂ}
theorem analyticEverywhere_eval (h : ∀ i, AnalyticEverywhere (θ i)) (F : MP κ ℂ) : AnalyticEverywhere fun z => eval (fun i => θ i z) F := by
  intro z
  induction F using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q a b => simpa using a.fun_add b
  | mul_X p i a => simpa using a.fun_mul (h i z)
theorem partialDeriv_eval_chain_rule (h : ∀ i, AnalyticEverywhere (θ i)) (F : MP κ ℂ) (k z) :
    pd k (fun z => eval (fun i => θ i z) F) z = ∑ i, eval (fun i => θ i z) (pderiv i F) * pd k (θ i) z := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp [pd]
  | add p q a b =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [partialDeriv_add (analyticEverywhere_eval h p z).differentiableAt (analyticEverywhere_eval h q z).differentiableAt, a, b]
  | mul_X p i a =>
    simp only [map_mul, eval_X]
    rw [partialDeriv_mul (analyticEverywhere_eval h p z).differentiableAt (h i z).differentiableAt, a]
    simp [pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul, apply_ite, add_comm]
    exact Finset.sum_congr rfl fun _ _ => by ring
theorem jet_eq (h : ∀ i, AnalyticEverywhere (θ i)) {F : MP κ ℂ} (e : ∀ z, eval (fun i => θ i z) F = 0) (k l) :
    ∑ i, eval (fun i => θ i 0) (pderiv i F) * gr (θ i) k = 0 ∧ ∑ i, eval (fun i => θ i 0) (pderiv i F) * HessianAtOrigin (θ i) k l =
      -∑ i, ∑ j, eval (fun i => θ i 0) (pderiv j (pderiv i F)) * gr (θ j) k * gr (θ i) l := by
  have a : ∀ k z, ∑ i, 1 * (eval (fun i => θ i z) (pderiv i F) * pd k (θ i) z) = 0 := fun k z => by
    simp only [one_mul]
    rw [← partialDeriv_eval_chain_rule h, funext e]; simp [pd]
  refine ⟨by simpa [gr] using a k 0, ?_⟩
  have b := partialDeriv_sum_mul (fun i z => (analyticEverywhere_eval h (pderiv i F) z).fun_mul ((h i).pd l z)) (fun _ => 1) k 0
  rw [funext (a l)] at b
  simp only [one_mul, partialDeriv_mul (analyticEverywhere_eval h _ 0).differentiableAt ((h _).pd l 0).differentiableAt, partialDeriv_eval_chain_rule h, Finset.sum_add_distrib,
    Finset.sum_mul] at b
  have c : pd k (fun _ : Fin g → ℂ => (0 : ℂ)) 0 = 0 := by simp [pd]
  rw [c] at b
  exact eq_neg_of_add_eq_zero_right b.symm

end MumfordTateTateForms.LG.LevelRing.J
