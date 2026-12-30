import Gln.AutomorphicForms.GeneralLinear.TemperedSphericalParameters.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.HaarMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliOperator.CharacterDerivative

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedSphericalParameters_loc
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem differential_operator_mul {Φ Ψ : Mx n 𝕜 → ℂ} (h : ContDiff ℝ ∞ Φ) (h' : ContDiff ℝ ∞ Ψ) (k b : Fin n) (x : Mx n 𝕜) :
    P k b (fun y => Φ y * Ψ y) x = P k b Φ x * Ψ x + Φ x * P k b Ψ x := by
  rw [P, P, P, D_mul isOpen_univ h.contDiffOn h'.contDiffOn _ (mem_univ x), D_mul isOpen_univ h.contDiffOn h'.contDiffOn _ (mem_univ x)]; ring

theorem differential_operator_comp {h : Mx n 𝕜 → ℝ} {ρ : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (hρ : ContDiff ℝ ∞ ρ) (k b : Fin n) (x : Mx n 𝕜) :
    P k b (fun y => ρ (h y)) x = deriv ρ (h x) * P k b (fun y => (h y : ℂ)) x := by
  have h1 := (hh.differentiable (by simp) x).hasFDerivAt
  have h2 := (hρ.differentiable (by simp) (h x)).hasDerivAt.hasFDerivAt.comp x h1
  have h3 := ofRealCLM.hasFDerivAt.comp x h1
  have e : ∀ v, D v (fun y => ρ (h y)) x = deriv ρ (h x) * D v (fun y => (h y : ℂ)) x := fun v => by
    unfold D
    rw [show fderiv ℝ (fun y => ρ (h y)) x = _ from h2.fderiv, show fderiv ℝ (fun y => (h y : ℂ)) x = _ from h3.fderiv]
    simp [mul_comm]
  rw [P, P, e, e]; ring

theorem Psum {ι : Type} (s : Finset ι) (Φ : ι → Mx n 𝕜 → ℂ) (h : ∀ i, ContDiff ℝ ∞ (Φ i)) (k b : Fin n) (x : Mx n 𝕜) :
    P k b (fun y => ∑ i ∈ s, Φ i y) x = ∑ i ∈ s, P k b (Φ i) x := by
  simp only [P, D]
  rw [fderiv_fun_sum fun i _ => (h i).differentiable (by simp) x]
  simp only [_root_.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]

theorem differentialOperator_const (c : ℂ) (k b : Fin n) (x : Mx n 𝕜) : P k b (fun _ => c) x = 0 := by simp [P, D]

theorem pdV (Φ : Mx n 𝕜 → ℂ) (k b : Fin n) : pd k b (fun g : GL (Fin n) 𝕜 => Φ (vl g)) = fun g => P k b Φ (vl g) :=
  funext fun g => by rw [partialDeriv_eq_entryDeriv_extendZero]; exact P_congr (extendZero_eq_of_forall_eq fun _ => rfl) k b (mem_U g)

def cb (k b : Fin n) : Mx n 𝕜 →L[ℝ] ℂ := (conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (co k b)
theorem conjCoordinate_apply (k b : Fin n) (x : Mx n 𝕜) : cb k b x = conj (cc (x k b)) := rfl

theorem P_conjCoordinate (k b k' b' : Fin n) (x : Mx n 𝕜) : P k' b' (fun y => cb k b y) x = if k' = k ∧ b' = b then 2 / (dd 𝕜 : ℂ) - 1 else 0 := by
  have e : fderiv ℝ (fun y => cb k b y) x = cb k b := (cb (𝕜 := 𝕜) k b).hasFDerivAt.fderiv
  rw [P, D, D, e, conjCoordinate_apply, conjCoordinate_apply, singleEntry_apply, singleEntry_apply]
  split_ifs
  · have h := realDegree_ne_zero (𝕜 := 𝕜)
    field_simp
    rw [realDegree_eq_one_add_im_I]
    simp [cc]
    linear_combination ((RCLike.im (RCLike.I : 𝕜) : ℝ) : ℂ) * I_mul_I
  · simp [cc]

def NN (x : Mx n 𝕜) : ℝ := ∑ a, ∑ b, ‖x a b‖ ^ 2
theorem contDiff_NN : ContDiff ℝ ∞ (NN : Mx n 𝕜 → ℝ) :=
  ContDiff.sum fun a _ => ContDiff.sum fun b _ => (contDiff_norm_sq 𝕜).comp (contDiff_apply_apply ℝ 𝕜 a b)

theorem cc_sq (z : 𝕜) : cc z * conj (cc z) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_conj, normSq_eq_norm_sq, ((RealOrComplexCharacters.main 𝕜).1 z z).2.2]

theorem P_NN_eq_mul_conjCoordinate (k b : Fin n) (x : Mx n 𝕜) : P k b (fun y => (NN y : ℂ)) x = 2 / (dd 𝕜 : ℂ) * cb k b x := by
  have e : (fun y : Mx n 𝕜 => (NN y : ℂ)) = fun y => ∑ a, ∑ c, co a c y * cb a c y := by
    funext y; simp only [NN, co_apply, conjCoordinate_apply, cc_sq]; push_cast; rfl
  have s : ∀ a c, ContDiff ℝ ∞ fun y : Mx n 𝕜 => co a c y * cb a c y := fun a c => (co (𝕜 := 𝕜) a c).contDiff.mul (cb (𝕜 := 𝕜) a c).contDiff
  rw [e, Psum _ _ fun a => ContDiff.sum fun c _ => s a c]
  simp only [Psum _ _ (s _), differential_operator_mul (co _ _).contDiff (cb _ _).contDiff, P_co, P_conjCoordinate, ite_and, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.mem_univ, if_true, Finset.sum_const_zero]
  rcases (RealOrComplexCharacters.main 𝕜).2.2.2 with ⟨h1, h2⟩ | ⟨h1, -⟩
  · simp [h1, co_apply, conjCoordinate_apply, cc, h2]; ring
  · simp [h1]

theorem fold {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B) (σ : Fin n → Fin n) (L : List (Fin n)) (hL : L.Nodup) :
    L.foldr (fun b h => pd (σ b) b h) (fun g : GL (Fin n) 𝕜 => B (NN (vl g))) =
      (fun g => (2 / (dd 𝕜 : ℂ)) ^ L.length * deriv^[L.length] B (NN (vl g)) * (L.map fun c => cb (σ c) c (vl g)).prod) ∧
    (ContDiff ℝ ∞ fun x : Mx n 𝕜 => (L.map fun c => cb (σ c) c x).prod) ∧
      ∀ c ∉ L, ∀ k x, P k c (fun x : Mx n 𝕜 => (L.map fun c => cb (σ c) c x).prod) x = 0 := by
  induction L with
  | nil => exact ⟨by simp, by simpa using contDiff_const, fun c _ k x => by simpa using differentialOperator_const 1 k c x⟩
  | cons b L ih =>
    obtain ⟨h1, h2, h3⟩ := ih hL.of_cons
    have hb : b ∉ L := (List.nodup_cons.1 hL).1
    have hd : ContDiff ℝ ∞ (deriv^[L.length] B) := hB.iterate_deriv _
    have hd' : ContDiff ℝ ∞ fun x : Mx n 𝕜 => deriv^[L.length] B (NN x) := hd.comp contDiff_NN
    refine ⟨?_, by simpa using (cb _ _).contDiff.mul h2, fun c hc k x => ?_⟩
    · rw [List.foldr_cons, h1, pdV (fun x => (2 / (dd 𝕜 : ℂ)) ^ L.length * deriv^[L.length] B (NN x) * (L.map fun c => cb (σ c) c x).prod)]
      funext g
      rw [differential_operator_mul (contDiff_const.mul hd') h2, h3 b hb, differential_operator_mul contDiff_const hd', differentialOperator_const, differential_operator_comp contDiff_NN hd, P_NN_eq_mul_conjCoordinate]
      simp only [List.length_cons, Function.iterate_succ', List.map_cons, List.prod_cons, Function.comp]
      ring
    · simp only [List.map_cons, List.prod_cons]
      rw [List.mem_cons, not_or] at hc
      rw [differential_operator_mul (cb _ _).contDiff h2, h3 c hc.2, P_conjCoordinate, if_neg fun h => hc.1 h.2]; simp

theorem pdet_radial_eq_iterate_deriv {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B) (g : GL (Fin n) 𝕜) :
    partialDerivDet (fun g : GL (Fin n) 𝕜 => B (NN (vl g))) g = (2 / (dd 𝕜 : ℂ)) ^ n * deriv^[n] B (NN (vl g)) * conj (cc g.val.det) := by
  unfold partialDerivDet
  simp only [(fold hB _ _ (List.nodup_finRange n)).1, List.length_finRange]
  have := DeterminantCharacterSmoothness.cc_det (vl g)
  rw [show cc g.val.det = _ from this, Matrix.det_apply', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Fin.prod_univ_def, map_mul, map_prod]
  simp only [map_intCast, conjCoordinate_apply, of_apply, co_apply]
  ring

end GeneralLinearForms.Proofs₂.TemperedSphericalParameters_loc
