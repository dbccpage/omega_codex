import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MatrixDerivatives.Main
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BorelEquivariantFunctional

open Filter Complex MeasureTheory Set Matrix
open scoped Topology ContDiff ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.PeelingRankOne
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.GodementJacquet RamanujanSelberg
open GeneralLinearForms.Proofs₂.MatrixDerivatives (Sm ex ex_zero ex_deriv vl mulL U_open mem_U smooth_iff_contDiffOn_extendZero dat extendZero_apply_toMatrix)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem ex_add (X : Matrix (Fin n) (Fin n) 𝕜) (s t : ℝ) : ex X (s + t) = ex X s * ex X t := by
  apply Units.ext
  show NormedSpace.exp (((s + t : ℝ) : 𝕜) • X) = NormedSpace.exp ((s : 𝕜) • X) * NormedSpace.exp ((t : 𝕜) • X)
  rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl X).smul_left _ |>.smul_right _)]
  congr 1; push_cast; rw [add_smul]

theorem lie_has {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (X : Matrix (Fin n) (Fin n) 𝕜) (g : GL (Fin n) 𝕜) :
    HasDerivAt (fun t : ℝ => f (g * ex X t)) (lie (MonoidHom.id _) X f g) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => vl (g * ex X t)) (mulL g.val X) 0 :=
    (mulL g.val).hasFDerivAt.comp_hasDerivAt 0 (ex_deriv X)
  have h2 : DifferentiableAt ℝ (ex0 f) (vl (g * ex X 0)) := dat U_open ((smooth_iff_contDiffOn_extendZero f).1 hf) (mem_U _)
  have h3 := h2.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have e : (fun t : ℝ => f (g * ex X t)) = ex0 f ∘ fun t : ℝ => vl (g * ex X t) := by
    ext t; exact (extendZero_apply_toMatrix f _).symm
  have h4 : DifferentiableAt ℝ (fun t : ℝ => f (g * ex X t)) 0 := by rw [e]; exact h3.differentiableAt
  exact h4.hasDerivAt

theorem flow {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (X : Matrix (Fin n) (Fin n) 𝕜) (c : ℂ) (h : ∀ g, lie (MonoidHom.id _) X f g = c * f g)
    (g : GL (Fin n) 𝕜) (t : ℝ) : f (g * ex X t) = cexp (c * t) * f g := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (g * ex X t)) (c * f (g * ex X t)) t := fun t => by
    have h0 := lie_has hf X (g * ex X t)
    rw [h, ← sub_self t] at h0
    have h2 := h0.comp_sub_const t t
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    show f (g * ex X s) = f (g * ex X t * ex X (s - t))
    rw [mul_assoc, ← ex_add]; congr 3; ring
  have h3 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cexp (-(c * t)) * f (g * ex X t)) 0 t := fun t => by
    have e1 : HasDerivAt (fun t : ℝ => cexp (-(c * t))) (cexp (-(c * t)) * (-(c * 1))) t :=
      ((((hasDerivAt_id t).ofReal_comp).const_mul c).neg).cexp
    exact (e1.mul (h1 t)).congr_deriv (by ring)
  have h4 := is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt) (fun t => (h3 t).deriv) t 0
  simp only [ex_zero, mul_one, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at h4
  rw [← h4, ← mul_assoc, ← Complex.exp_add]; simp

theorem lie_conj (f : GL (Fin n) 𝕜 → ℂ) (X : Matrix (Fin n) (Fin n) 𝕜) (g : GL (Fin n) 𝕜) :
    lie (MonoidHom.id _) X (fun y => conj (f y)) g = conj (lie (MonoidHom.id _) X f g) := by
  unfold lie
  exact deriv.star

theorem capelli_rankOne (u : ℂ) (f : GL (Fin 1) 𝕜 → ℂ) (g : GL (Fin 1) 𝕜) :
    capelli (MonoidHom.id _) u f g = elementaryLieDerivative (MonoidHom.id _) 0 0 f g + u * f g := by
  unfold capelli
  simp [List.finRange_succ]

theorem lie_eigenvalues_rankOne {f : GL (Fin 1) 𝕜 → ℂ} {p p' : Multiset ℂ} (h1 : InfAt (MonoidHom.id _) f p) (h2 : ArchimedeanModels.HasConjugateInfinitesimalCharacter (MonoidHom.id _) f p') :
    ∃ a b : ℂ, p = {a} ∧ p' = {b} ∧ (∀ g, lie (MonoidHom.id _) (single 0 0 1) f g = ((dd 𝕜 : ℂ) * (a + b) / 2) * f g) ∧
      ∀ g, lie (MonoidHom.id _) (single 0 0 RCLike.I) f g = (I * (dd 𝕜 : ℂ) * (a - b) / 2) * f g := by
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 h1.1
  obtain ⟨b, hb⟩ := Multiset.card_eq_one.1 ((Multiset.card_map _ _).symm.trans h2.1)
  have hd : (dd 𝕜 : ℂ) ≠ 0 := GeneralLinearForms.Proofs₂.MatrixDerivatives.realDegree_ne_zero
  have e1 : ∀ g, (lie (MonoidHom.id _) (single 0 0 1) f g - I * lie (MonoidHom.id _) (single 0 0 RCLike.I) f g) / (dd 𝕜 : ℂ) = a * f g := fun g => by
    have := h1.2.2 0 g
    rw [capelli_rankOne, ha] at this
    simpa [elementaryLieDerivative, dd] using this
  have e2 : ∀ g, (lie (MonoidHom.id _) (single 0 0 1) f g + I * lie (MonoidHom.id _) (single 0 0 RCLike.I) f g) / (dd 𝕜 : ℂ) = b * f g := fun g => by
    have := h2.2.2 0 g
    rw [capelli_rankOne, hb] at this
    simp only [elementaryLieDerivative, lie_conj, zero_mul, add_zero, Multiset.map_singleton, Multiset.prod_singleton, zero_add] at this
    have h3 := congrArg conj this
    simpa [dd] using h3
  refine ⟨a, b, ha, hb, fun g => ?_, fun g => ?_⟩
  · have q1 := e1 g; have q2 := e2 g; rw [div_eq_iff hd] at q1 q2; linear_combination (1 / 2 : ℂ) * q1 + (1 / 2 : ℂ) * q2
  · have q1 := e1 g; have q2 := e2 g; rw [div_eq_iff hd] at q1 q2
    have hI : I * I = -1 := Complex.I_mul_I
    linear_combination (I / 2 : ℂ) * q1 - (I / 2 : ℂ) * q2 + (lie (MonoidHom.id _) (single 0 0 RCLike.I) f g) * hI

end GeneralLinearForms.Proofs₂.PeelingRankOne
