import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.RayFormLinear
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.AffineSimplex
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.RecursiveShuffleSum
import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.TermDerivative
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.HolomorphicSmooth
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

section RayAlternating
variable {J : Type} [Fintype J] [DecidableEq J]

theorem rows_update (A : J → J → J → ℂ) (i : J) (x : J → J → ℂ) (l : J → ℂ) :
    (Matrix.of fun i' => Matrix.of (Function.update A i x i') *ᵥ star l) =
      (Matrix.of fun i' => Matrix.of (A i') *ᵥ star l).updateRow i (Matrix.of x *ᵥ star l) := by
  ext i' j
  by_cases h : i' = i
  · subst h; simp
  · simp [Function.update_of_ne h, Matrix.updateRow_ne h]

theorem theta_update_add (h1 : T1a) [Nonempty J] (α : Frac J) (hα : Good α) (H : J → J → ℂ) (hH : H ∈ Dom J)
    (A : J → J → J → ℂ) (i : J) (x y : J → J → ℂ) :
    theta α H (Function.update A i (x + y)) = theta α H (Function.update A i x) + theta α H (Function.update A i y) := by
  have hs1 := theta_summable h1 α hα H hH (Function.update A i x)
  have hs2 := theta_summable h1 α hα H hH (Function.update A i y)
  unfold theta
  rw [← hs1.tsum_add hs2]
  congr 1
  funext l
  rw [rows_update, rows_update, rows_update, show Matrix.of (x + y) *ᵥ star l = Matrix.of x *ᵥ star l +
    Matrix.of y *ᵥ star l by ext j; simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib],
    Matrix.det_updateRow_add]
  ring

theorem theta_update_smul (α : Frac J) (H : J → J → ℂ) (A : J → J → J → ℂ) (i : J) (c : ℂ) (x : J → J → ℂ) :
    theta α H (Function.update A i (c • x)) = c * theta α H (Function.update A i x) := by
  unfold theta
  rw [← tsum_mul_left]
  congr 1
  funext l
  rw [rows_update, rows_update, show Matrix.of (c • x) *ᵥ star l = c • (Matrix.of x *ᵥ star l) by
    ext j; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc], Matrix.det_updateRow_smul]
  ring

theorem theta_eq_zero (α : Frac J) (H : J → J → ℂ) (A : J → J → J → ℂ) {i i' : J} (hne : i ≠ i')
    (h : A i = A i') : theta α H A = 0 := by
  unfold theta
  refine (tsum_congr fun l => ?_).trans tsum_zero
  rw [Matrix.det_zero_of_row_eq hne (by ext j; simp [h]), mul_zero]


theorem update_smul_update_comm (j₀ i : J) (hi : i ≠ j₀) (A : J → J → J → ℂ) (x H : J → J → ℂ) (r : ℝ) :
    Function.update (r • Function.update A i x) j₀ H = Function.update (Function.update (r • A) j₀ H) i (r • x) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [Function.update_of_ne hi]
  · by_cases hk0 : k = j₀
    · subst hk0; rw [Function.update_self, Function.update_of_ne hk, Function.update_self]
    · simp [Function.update_of_ne hk, Function.update_of_ne hk0]

theorem ray_update_add (h1 : T1a) (h2 : ThetaDecayAtZero) [Nonempty J] (j₀ : J) (α : Frac J) (hα : Good α) (H : J → J → ℂ)
    (hH : H ∈ Dom J) (A : J → J → J → ℂ) (i : J) (hi : i ≠ j₀) (x y : J → J → ℂ) :
    ray j₀ α H (Function.update A i (x + y)) = ray j₀ α H (Function.update A i x) + ray j₀ α H (Function.update A i y) := by
  unfold ray
  rw [← integral_add (ray_integrable h1 h2 j₀ α hα H hH _) (ray_integrable h1 h2 j₀ α hα H hH _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [update_smul_update_comm j₀ i hi, update_smul_update_comm j₀ i hi, update_smul_update_comm j₀ i hi, smul_add,
    theta_update_add h1 α hα _ (dom_smul hH hr)]

theorem ray_update_smul (j₀ : J) (α : Frac J) (H : J → J → ℂ) (A : J → J → J → ℂ) (i : J) (hi : i ≠ j₀) (c : ℂ)
    (x : J → J → ℂ) : ray j₀ α H (Function.update A i (c • x)) = c * ray j₀ α H (Function.update A i x) := by
  unfold ray
  rw [← integral_const_mul]
  congr 1
  funext r
  rw [update_smul_update_comm j₀ i hi, update_smul_update_comm j₀ i hi, smul_comm r c x, theta_update_smul]

theorem ray_eq_zero (j₀ : J) (α : Frac J) (H : J → J → ℂ) (A : J → J → J → ℂ) {i i' : J} (hne : i ≠ i')
    (hi : i ≠ j₀) (hi' : i' ≠ j₀) (h : A i = A i') : ray j₀ α H A = 0 := by
  unfold ray
  refine (integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)).trans (integral_zero ℝ ℂ)
  show theta α (r • H) (Function.update (r • A) j₀ H) = 0
  exact theta_eq_zero α _ _ hne (by simp [Function.update_of_ne hi, Function.update_of_ne hi', h])

def slotsE {n : ℕ} (e : J ≃ Option (Fin n)) (v : Fin n → J → J → ℂ) : J → J → J → ℂ := fun i => (e i).elim 0 v

theorem slotsE_update {n : ℕ} (e : J ≃ Option (Fin n)) (v : Fin n → J → J → ℂ) (m : Fin n) (x : J → J → ℂ) :
    slotsE e (Function.update v m x) = Function.update (slotsE e v) (e.symm (some m)) x := by
  funext i
  by_cases hi : i = e.symm (some m)
  · subst hi; simp [slotsE]
  · rw [Function.update_of_ne hi]
    have he : e i ≠ some m := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    unfold slotsE
    rcases h : e i with _ | m'
    · rfl
    · have : m' ≠ m := fun h' => he (by rw [h, h'])
      simp [Function.update_of_ne this]

theorem slot_ne {n : ℕ} (e : J ≃ Option (Fin n)) (m : Fin n) : e.symm (some m) ≠ e.symm none := by
  simp


def rayAlternatingMap (h1 : T1a) (h2 : ThetaDecayAtZero) [Nonempty J] (α : Frac J) (hα : Good α) (H : J → J → ℂ) (hH : H ∈ Dom J)
    {n : ℕ} (e : J ≃ Option (Fin n)) : (J → J → ℂ) [⋀^Fin n]→ₗ[ℝ] ℂ where
  toFun v := ray (e.symm none) α H (slotsE e v)
  map_update_add' := by
    intro inst m i x y
    have : inst = instDecidableEqFin n := Subsingleton.elim _ _
    subst this
    simp only [slotsE_update]
    exact ray_update_add h1 h2 _ α hα H hH _ _ (slot_ne e i) x y
  map_update_smul' := by
    intro inst m i c x
    have : inst = instDecidableEqFin n := Subsingleton.elim _ _
    subst this
    simp only [slotsE_update]
    have hc : c • x = (c : ℂ) • x := by funext a b; simp [Complex.real_smul]
    rw [hc, ray_update_smul _ α H _ _ (slot_ne e i), Complex.real_smul]
  map_eq_zero_of_eq' := by
    intro v i i' hv hne
    refine ray_eq_zero (e.symm none) α H (slotsE e v) (i := e.symm (some i)) (i' := e.symm (some i'))
      (by simpa using hne) (slot_ne e i) (slot_ne e i') ?_
    simp [slotsE, hv]

theorem slotsE_cont {n : ℕ} (e : J ≃ Option (Fin n)) : Continuous (slotsE e) := by
  refine continuous_pi fun i => ?_
  unfold slotsE
  rcases e i with _ | m
  · exact continuous_const
  · exact continuous_apply m

theorem t_a (h1 : T1a) (h2 : ThetaDecayAtZero) (h3 : T2) [Nonempty J] (α : Frac J) (hα : Good α) {n : ℕ} (e : J ≃ Option (Fin n)) :
    ContinuousOn (fun z : (J → J → ℂ) × (J → J → J → ℂ) => ray (e.symm none) α z.1 z.2) (Dom J ×ˢ Set.univ) :=
  ((h3 h1 h2 J α hα (e.symm none)).1).continuousOn

theorem ray_slots_cont (h1 : T1a) (h2 : ThetaDecayAtZero) (h3 : T2) [Nonempty J] (α : Frac J) (hα : Good α) (H : J → J → ℂ)
    (hH : H ∈ Dom J) {n : ℕ} (e : J ≃ Option (Fin n)) :
    Continuous (fun v : Fin n → J → J → ℂ => ray (e.symm none) α H (slotsE e v)) := by
  have hc := t_a h1 h2 h3 α hα e
  refine continuous_iff_continuousAt.2 fun v => ?_
  have hat : ContinuousAt (fun z : (J → J → ℂ) × (J → J → J → ℂ) => ray (e.symm none) α z.1 z.2) (H, slotsE e v) :=
    hc.continuousAt ((ArtinGaloisProofs.ThetaSmoothness.dom_open.prod isOpen_univ).mem_nhds ⟨hH, Set.mem_univ _⟩)
  have hg : ContinuousAt (fun v : Fin n → J → J → ℂ => ((H, slotsE e v) : (J → J → ℂ) × (J → J → J → ℂ))) v :=
    (continuous_const.prodMk (slotsE_cont e)).continuousAt
  exact ContinuousAt.comp (f := fun v : Fin n → J → J → ℂ => ((H, slotsE e v) : (J → J → ℂ) × (J → J → J → ℂ)))
    (g := fun z : (J → J → ℂ) × (J → J → J → ℂ) => ray (e.symm none) α z.1 z.2) hat hg


def rayContinuousAlternatingMap (h1 : T1a) (h2 : ThetaDecayAtZero) (h3 : T2) [Nonempty J] (α : Frac J) (hα : Good α) (H : J → J → ℂ) (hH : H ∈ Dom J)
    {n : ℕ} (e : J ≃ Option (Fin n)) : (J → J → ℂ) [⋀^Fin n]→L[ℝ] ℂ :=
  { rayAlternatingMap h1 h2 α hα H hH e with cont := ray_slots_cont h1 h2 h3 α hα H hH e }

def bundledRayForm (h1 : T1a) (h2 : ThetaDecayAtZero) (h3 : T2) [Nonempty J] (α : Frac J) (hα : Good α) {n : ℕ} (e : J ≃ Option (Fin n))
    (H : J → J → ℂ) : (J → J → ℂ) [⋀^Fin n]→L[ℝ] ℂ :=
  if hH : H ∈ Dom J then rayContinuousAlternatingMap h1 h2 h3 α hα H hH e else 0

theorem bundledRayForm_apply (h1 : T1a) (h2 : ThetaDecayAtZero) (h3 : T2) [Nonempty J] (α : Frac J) (hα : Good α) {n : ℕ}
    (e : J ≃ Option (Fin n)) (H : J → J → ℂ) (hH : H ∈ Dom J) (v : Fin n → J → J → ℂ) :
    bundledRayForm h1 h2 h3 α hα e H v = ray (e.symm none) α H (fun i => (e i).elim 0 v) := by
  unfold bundledRayForm
  rw [dif_pos hH]
  rfl


theorem contDiffOn_bundledRayForm (h1 : T1a) (h2 : ThetaDecayAtZero) (h3 : T2) (hH0 : ArtinGalois.QuotientStokesForms.HolomorphicImpliesSmooth) [Nonempty J] (α : Frac J) (hα : Good α)
    {n : ℕ} (e : J ≃ Option (Fin n)) : ContDiffOn ℝ ∞ (bundledRayForm h1 h2 h3 α hα e) (Dom J) := by
  set bE := Module.finBasis ℝ (J → J → ℂ)
  let T : ((J → J → ℂ) [⋀^Fin n]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin n → Fin (Module.finrank ℝ (J → J → ℂ))) → ℂ) :=
    { toFun := fun f σ => f (fun k => bE (σ k)), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro f hf
    have h0 : f.toAlternatingMap = 0 := by
      refine Module.Basis.ext_alternating bE fun v _ => ?_
      have := congrFun hf v
      simpa [T] using this
    ext v
    have := congrArg (fun F : (J → J → ℂ) [⋀^Fin n]→ₗ[ℝ] ℂ => F v) h0
    simpa using this
  obtain ⟨g, hg⟩ := T.exists_leftInverse_of_injective hT
  have hsm : ContDiffOn ℝ ∞ (fun H => T (bundledRayForm h1 h2 h3 α hα e H)) (Dom J) := by
    refine contDiffOn_pi.2 fun σ => ?_
    have hd : DifferentiableOn ℂ (fun H : J → J → ℂ => ray (e.symm none) α H
        (fun i => (e i).elim 0 fun k => bE (σ k))) (Dom J) := by
      have h5 := (h3 h1 h2 J α hα (e.symm none)).1
      intro H hH
      have hat : DifferentiableAt ℂ (fun z : (J → J → ℂ) × (J → J → J → ℂ) => ray (e.symm none) α z.1 z.2)
          (H, fun i => (e i).elim 0 fun k => bE (σ k)) :=
        h5.differentiableAt ((ArtinGaloisProofs.ThetaSmoothness.dom_open.prod isOpen_univ).mem_nhds ⟨hH, Set.mem_univ _⟩)
      have hin : DifferentiableAt ℂ (fun H : J → J → ℂ =>
          ((H, fun i => (e i).elim 0 fun k => bE (σ k)) : (J → J → ℂ) × (J → J → J → ℂ))) H :=
        differentiableAt_id.prodMk (differentiableAt_const _)
      exact (DifferentiableAt.comp (g := fun z : (J → J → ℂ) × (J → J → J → ℂ) => ray (e.symm none) α z.1 z.2)
        (f := fun H : J → J → ℂ => ((H, fun i => (e i).elim 0 fun k => bE (σ k)) : (J → J → ℂ) × (J → J → J → ℂ)))
        H hat hin).differentiableWithinAt
    have hc := (hH0 (J → J → ℂ) (Dom J) _ ArtinGaloisProofs.ThetaSmoothness.dom_open hd).restrict_scalars ℝ
    refine hc.congr fun H hH => ?_
    show bundledRayForm h1 h2 h3 α hα e H (fun k => bE (σ k)) = _
    exact bundledRayForm_apply h1 h2 h3 α hα e H hH _
  have hgc := (LinearMap.toContinuousLinearMap g).contDiff (n := ∞)
  refine (hgc.comp_contDiffOn hsm).congr fun H _ => ?_
  simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap']
  rw [← LinearMap.comp_apply, hg, LinearMap.id_apply]


theorem sa_val {n : ℕ} (p : Fin (n + 1)) (j : Fin n) :
    (p.succAbove j : ℕ) = if (j : ℕ) < p then (j : ℕ) else j + 1 := by
  unfold Fin.succAbove
  split_ifs with h h' h' <;> simp_all [Fin.lt_def]

theorem update_perm {E : Type} {n : ℕ} (v : Fin (n + 1) → E) (m : Fin n) :
    Function.update (fun k : Fin n => v k.succ) m (v 0) = (Fin.removeNth m.succ v) ∘ (Fin.cycleRange m) := by
  haveI : NeZero n := ⟨by have := m.isLt; omega⟩
  funext k
  simp only [Function.comp_apply, Fin.removeNth]
  rcases lt_trichotomy k m with h | h | h
  · rw [Function.update_of_ne h.ne]
    congr 1
    ext
    have h1 := Fin.coe_cycleRange_of_lt h
    rw [Fin.lt_def] at h
    rw [sa_val, h1]
    simp only [Fin.val_succ]
    rw [if_pos (by omega)]
  · subst h
    rw [Function.update_self, Fin.cycleRange_self]
    congr 1
  · rw [Function.update_of_ne h.ne', Fin.cycleRange_of_gt h]
    congr 1
    ext
    rw [Fin.lt_def] at h
    rw [sa_val]
    simp only [Fin.val_succ]
    rw [if_neg (by omega)]


open Filter Topology in
theorem extDeriv_bundledRayForm (h1 : T1a) (h2 : ThetaDecayAtZero) (h3 : T2) (hH0 : ArtinGalois.QuotientStokesForms.HolomorphicImpliesSmooth) [Nonempty J] (α : Frac J) (hα : Good α)
    {n : ℕ} (e : J ≃ Option (Fin n)) (H : J → J → ℂ) (hH : H ∈ Dom J) :
    extDeriv (bundledRayForm h1 h2 h3 α hα e) H = 0 := by
  set j0 := e.symm none with hj0
  have h5 := (h3 h1 h2 J α hα j0).1
  have hT2 := (h3 h1 h2 J α hα j0).2 H hH
  have hdC : ∀ A : J → J → J → ℂ, DifferentiableAt ℂ (fun G => ray j0 α G A) H := fun A => by
    have hat : DifferentiableAt ℂ (fun z : (J → J → ℂ) × (J → J → J → ℂ) => ray j0 α z.1 z.2) (H, A) :=
      h5.differentiableAt ((ArtinGaloisProofs.ThetaSmoothness.dom_open.prod isOpen_univ).mem_nhds ⟨hH, Set.mem_univ _⟩)
    have hin : DifferentiableAt ℂ (fun G : J → J → ℂ => ((G, A) : (J → J → ℂ) × (J → J → J → ℂ))) H :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact DifferentiableAt.comp (g := fun z : (J → J → ℂ) × (J → J → J → ℂ) => ray j0 α z.1 z.2)
      (f := fun G : J → J → ℂ => ((G, A) : (J → J → ℂ) × (J → J → J → ℂ))) H hat hin
  have hB : ∀ G ∈ Dom J, ∀ u, bundledRayForm h1 h2 h3 α hα e G u = ray j0 α G (slotsE e u) := fun G hG u =>
    bundledRayForm_apply h1 h2 h3 α hα e G hG u
  have hloc : ∀ (u : Fin n → J → J → ℂ) (w : J → J → ℂ),
      fderiv ℝ (fun G => bundledRayForm h1 h2 h3 α hα e G u) H w = fderiv ℂ (fun G => ray j0 α G (slotsE e u)) H w := by
    intro u w
    have heq : (fun G => bundledRayForm h1 h2 h3 α hα e G u) =ᶠ[𝓝 H] (fun G => ray j0 α G (slotsE e u)) :=
      Filter.eventually_of_mem (ArtinGaloisProofs.ThetaSmoothness.dom_open.mem_nhds hH) fun G hG => hB G hG u
    rw [heq.fderiv_eq, (hdC _).fderiv_restrictScalars ℝ]
    rfl
  have hcong : ∀ A A' : J → J → J → ℂ, (∀ i, i ≠ j0 → A i = A' i) →
      fderiv ℂ (fun G => ray j0 α G A) H = fderiv ℂ (fun G => ray j0 α G A') H := fun A A' h => by
    congr 1; funext G; exact ray_congr j0 α G A A' h
  have halt : ∀ (w : Fin n → J → J → ℂ) (π : Equiv.Perm (Fin n)),
      fderiv ℂ (fun G => ray j0 α G (slotsE e (w ∘ π))) H =
        ((Equiv.Perm.sign π : ℤ) : ℂ) • fderiv ℂ (fun G => ray j0 α G (slotsE e w)) H := by
    intro w π
    have heq : (fun G => ray j0 α G (slotsE e (w ∘ π))) =ᶠ[𝓝 H]
        (fun G => ((Equiv.Perm.sign π : ℤ) : ℂ) * ray j0 α G (slotsE e w)) :=
      Filter.eventually_of_mem (ArtinGaloisProofs.ThetaSmoothness.dom_open.mem_nhds hH) fun G hG => by
        show ray j0 α G (slotsE e (w ∘ π)) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ray j0 α G (slotsE e w)
        rw [← hB G hG, ← hB G hG]
        have := (bundledRayForm h1 h2 h3 α hα e G).toAlternatingMap.map_perm w π
        simp only [ContinuousAlternatingMap.coe_toAlternatingMap] at this
        rw [this, Units.smul_def, zsmul_eq_mul]
    rw [heq.fderiv_eq, fderiv_const_mul (hdC _)]
  have hdiff : DifferentiableAt ℝ (bundledRayForm h1 h2 h3 α hα e) H :=
    ((contDiffOn_bundledRayForm h1 h2 h3 hH0 α hα e).contDiffAt (ArtinGaloisProofs.ThetaSmoothness.dom_open.mem_nhds hH)).differentiableAt (by simp)
  ext v
  rw [extDeriv_apply hdiff]
  simp only [hloc]
  rw [Fin.sum_univ_succ]
  set B := Function.update (slotsE e (fun k => v k.succ)) j0 (v 0) with hBdef
  have hsl : ∀ m : Fin n, e.symm (some m) ≠ j0 := fun m => slot_ne e m
  have hT0 : fderiv ℂ (fun G => ray j0 α G (slotsE e (Fin.removeNth 0 v))) H (v 0) =
      ∑ m : Fin n, ((-1 : ℂ) ^ (m : ℕ)) *
        fderiv ℂ (fun G => ray j0 α G (slotsE e (m.succ.removeNth v))) H (v m.succ) := by
    have e1 : fderiv ℂ (fun G => ray j0 α G (slotsE e (Fin.removeNth 0 v))) H =
        fderiv ℂ (fun G => ray j0 α G B) H := hcong _ _ fun i hi => by
      rw [hBdef, Function.update_of_ne hi]
      simp [Fin.removeNth, slotsE]
      rfl
    have e2 : B j0 = v 0 := by rw [hBdef, Function.update_self]
    rw [e1, ← e2, hT2, Finset.sum_filter, ← Equiv.sum_comp e.symm, Fintype.sum_option, if_neg (by simp [hj0]),
      zero_add]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [if_pos (hsl m)]
    have e3 : B (e.symm (some m)) = v m.succ := by
      rw [hBdef, Function.update_of_ne (hsl m)]; simp [slotsE]
    have e4 : fderiv ℂ (fun G => ray j0 α G (Function.update B (e.symm (some m)) (B j0))) H =
        fderiv ℂ (fun G => ray j0 α G (slotsE e (Function.update (fun k => v k.succ) m (v 0)))) H := by
      refine hcong _ _ fun i hi => ?_
      rw [slotsE_update, e2]
      by_cases him : i = e.symm (some m)
      · subst him; simp
      · rw [Function.update_of_ne him, Function.update_of_ne him, hBdef, Function.update_of_ne hi]
    rw [e3, e4, update_perm, halt, Fin.sign_cycleRange]
    simp
  rw [hT0]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
    Finset.sum_neg_distrib]
  rw [show (0 : (J → J → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ) v = 0 from rfl, add_neg_eq_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← smul_eq_mul]
  first
    | rfl
    | (rw [zsmul_eq_mul]; push_cast; rfl)
    | (norm_num [Complex.real_smul])


end RayAlternating

theorem smoothClosedRayForm_of_holomorphic_smooth (hH0 : ArtinGalois.QuotientStokesForms.HolomorphicImpliesSmooth) : SmoothClosedRayForm := by
  intro h1 h2 h3 J _ _ α hα n e
  haveI : Nonempty J := ⟨e.symm none⟩
  exact ⟨bundledRayForm h1 h2 h3 α hα e, contDiffOn_bundledRayForm h1 h2 h3 hH0 α hα e, fun H hH => extDeriv_bundledRayForm h1 h2 h3 hH0 α hα e H hH,
    fun H hH v => bundledRayForm_apply h1 h2 h3 α hα e H hH v⟩

end ArtinGaloisProofs.z6cyc2
