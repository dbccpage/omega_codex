import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormClosed.TermwiseDerivative
import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.RadialDerivative
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology Set
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizTheta
open ArtinGalois.Z ArtinGaloisProofs.ThetaSmoothness

section gen
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {d : ℕ}

def evL : (E [⋀^Fin d]→L[ℝ] F) →ₗ[ℝ] ((Fin d → Fin (Module.finrank ℝ E)) → F) where
  toFun om f := om (fun i => Module.finBasis ℝ E (f i))
  map_add' om om' := by ext f; simp
  map_smul' c om := by ext f; simp

theorem ker_evL : LinearMap.ker (evL (E := E) (F := F) (d := d)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro om h
  have h0 : om.toAlternatingMap = 0 := Module.Basis.ext_alternating (Module.finBasis ℝ E) fun v _ => by
    have := congrFun h v
    simpa [evL] using this
  ext v
  have := congrArg (fun f : E [⋀^Fin d]→ₗ[ℝ] F => f v) h0
  simpa using this

def BasisEvaluationLeftInverse : ((Fin d → Fin (Module.finrank ℝ E)) → F) →ₗ[ℝ] (E [⋀^Fin d]→L[ℝ] F) :=
  Classical.choose (LinearMap.exists_leftInverse_of_injective _ (ker_evL (E := E) (F := F) (d := d)))

theorem PL_evL (om : E [⋀^Fin d]→L[ℝ] F) : BasisEvaluationLeftInverse (evL om) = om := by
  have h := Classical.choose_spec (LinearMap.exists_leftInverse_of_injective _ (ker_evL (E := E) (F := F) (d := d)))
  exact LinearMap.congr_fun h om

def AlternatingFormOfCoefficients : ((Fin d → Fin (Module.finrank ℝ E)) → F) →L[ℝ] (E [⋀^Fin d]→L[ℝ] F) :=
  LinearMap.toContinuousLinearMap BasisEvaluationLeftInverse

theorem contDiffOn_of_contDiffOn_apply_finBasis {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : X → E [⋀^Fin d]→L[ℝ] F}
    {s : Set X} {n : WithTop ℕ∞}
    (h : ∀ f : Fin d → Fin (Module.finrank ℝ E), ContDiffOn ℝ n (fun x => T x (fun i => Module.finBasis ℝ E (f i))) s) :
    ContDiffOn ℝ n T s := by
  have e : T = AlternatingFormOfCoefficients ∘ fun x f => T x (fun i => Module.finBasis ℝ E (f i)) := funext fun x => (PL_evL (T x)).symm
  rw [e]
  exact AlternatingFormOfCoefficients.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun f => h f)
end gen

section theta
variable {J : Type} [Fintype J] [DecidableEq J]

theorem mv_add (x y : J → J → ℂ) (s : J → ℂ) : Matrix.of (x + y) *ᵥ s = Matrix.of x *ᵥ s + Matrix.of y *ᵥ s := by
  ext k; simp [mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

theorem theta_update_add₂ (h1a : T1a) [Nonempty J] {α : Frac J} (hα : Good α) {H : J → J → ℂ} (hH : H ∈ Dom J)
    (A : J → J → J → ℂ) (j : J) (x y : J → J → ℂ) :
    theta α H (Function.update A j (x + y)) = theta α H (Function.update A j x) + theta α H (Function.update A j y) := by
  rw [theta_eq, theta_eq, theta_eq, ← (term_summable h1a hα hH _).tsum_add (term_summable h1a hα hH _)]
  congr 1; funext l
  simp only [term_eq, R_update, mv_add, det_updateRow_add]; ring

theorem theta_update_smul₂ {α : Frac J} {H : J → J → ℂ}
    (A : J → J → J → ℂ) (j : J) (c : ℝ) (x : J → J → ℂ) :
    theta α H (Function.update A j (c • x)) = (c : ℂ) * theta α H (Function.update A j x) := by
  rw [theta_eq, theta_eq, ← tsum_mul_left]
  congr 1; funext l
  simp only [term_eq, R_update, auxiliary_fact₃, det_updateRow_smul]; ring

theorem theta_eq_zero (α : Frac J) (H : J → J → ℂ) (A : J → J → J → ℂ) {j j' : J} (h : A j = A j')
    (hjj : j ≠ j') : theta α H A = 0 := by
  rw [theta_eq]
  have : ∀ l, term α l H A = 0 := fun l => by
    rw [term_eq, det_zero_of_row_eq hjj (by show Matrix.of (A j) *ᵥ star l = Matrix.of (A j') *ᵥ star l; rw [h]),
      mul_zero]
  simp [this]

theorem theta_cont (h1a : T1a) [Nonempty J] {α : Frac J} (hα : Good α) {H : J → J → ℂ} (hH : H ∈ Dom J) :
    Continuous fun A : J → J → J → ℂ => theta α H A := by
  have hc := (h1a J α hα).1.continuousOn
  rw [continuous_iff_continuousAt]
  intro A
  have hin : (H, A) ∈ Dom J ×ˢ (univ : Set (J → J → J → ℂ)) := ⟨hH, mem_univ _⟩
  have h1 : ContinuousAt (fun z : (J → J → ℂ) × (J → J → J → ℂ) => theta α z.1 z.2) (H, A) :=
    hc.continuousAt ((dom_open.prod isOpen_univ).mem_nhds hin)
  exact h1.comp (f := fun A' => (H, A')) (by fun_prop)

theorem update_comp_equiv_apply {β : Type} {d : ℕ} (e : J ≃ Fin d) [DecidableEq (Fin d)] (w : Fin d → β) (i : Fin d) (x : β) :
    (fun j => Function.update w i x (e j)) = Function.update (fun j => w (e j)) (e.symm i) x := by
  exact Function.update_comp_equiv w e i x

variable {δ : Type} [Fintype δ]

def thMap (h1a : T1a) [Nonempty J] (αs : δ → δ → Frac J) (hα : ∀ b b', Good (αs b b')) (c : ℂ) {d : ℕ}
    (e : J ≃ Fin d) (H : J → J → ℂ) (hH : H ∈ Dom J) : (J → J → ℂ) [⋀^Fin d]→L[ℝ] (δ → δ → ℂ) where
  toFun w := fun b b' => c * theta (αs b b') H (fun j => w (e j))
  map_update_add' := by
    intro _ w i x y
    funext b b'
    simp only [update_comp_equiv_apply e, theta_update_add₂ h1a (hα b b') hH, Pi.add_apply, mul_add]
  map_update_smul' := by
    intro _ w i r x
    funext b b'
    simp only [update_comp_equiv_apply e, theta_update_smul₂, Pi.smul_apply, Complex.real_smul]; ring
  cont := by
    refine continuous_pi fun b => continuous_pi fun b' => continuous_const.mul ?_
    exact (theta_cont h1a (hα b b') hH).comp (by fun_prop)
  map_eq_zero_of_eq' := by
    intro w i i' h hii
    funext b b'
    simp only [Pi.zero_apply]
    rw [theta_eq_zero (αs b b') H _ (j := e.symm i) (j' := e.symm i') (by simp [h])
      (fun h' => hii (e.symm.injective h')), mul_zero]

def ThetaAlternatingForm (h1a : T1a) [Nonempty J] (αs : δ → δ → Frac J) (hα : ∀ b b', Good (αs b b')) (c : ℂ) {d : ℕ}
    (e : J ≃ Fin d) (H : J → J → ℂ) : (J → J → ℂ) [⋀^Fin d]→L[ℝ] (δ → δ → ℂ) :=
  if hH : H ∈ Dom J then thMap h1a αs hα c e H hH else 0

theorem Th_apply (h1a : T1a) [Nonempty J] (αs : δ → δ → Frac J) (hα : ∀ b b', Good (αs b b')) (c : ℂ) {d : ℕ}
    (e : J ≃ Fin d) {H : J → J → ℂ} (hH : H ∈ Dom J) (w : Fin d → J → J → ℂ) :
    ThetaAlternatingForm h1a αs hα c e H w = fun b b' => c * theta (αs b b') H (fun j => w (e j)) := by
  simp only [ThetaAlternatingForm, dif_pos hH]; rfl

theorem Th_smooth (h1a : T1a) (hD : ArtinGalois.OmegaClosedThetaDecay.ThD) [Nonempty J] (αs : δ → δ → Frac J) (hα : ∀ b b', Good (αs b b'))
    (c : ℂ) {d : ℕ} (e : J ≃ Fin d) : ContDiffOn ℝ ∞ (ThetaAlternatingForm h1a αs hα c e) (Dom J) := by
  refine contDiffOn_of_contDiffOn_apply_finBasis fun f => ?_
  refine ContDiffOn.congr (f := fun H => fun b b' => c * theta (αs b b') H
    (fun j => Module.finBasis ℝ (J → J → ℂ) (f (e j)))) ?_ fun H hH => by rw [Th_apply h1a αs hα c e hH]
  refine contDiffOn_pi.2 fun b => contDiffOn_pi.2 fun b' => contDiffOn_const.mul ?_
  have h := (hD J (αs b b') (hα b b')).1
  refine h.comp (g := fun z : (J → J → ℂ) × (J → J → J → ℂ) => theta (αs b b') z.1 z.2)
    (f := fun H => (H, fun j => Module.finBasis ℝ (J → J → ℂ) (f (e j)))) (by fun_prop) ?_
  intro H hH; exact ⟨hH, mem_univ _⟩
end theta
end ArtinGaloisProofs.OmegaLeibnizTheta
