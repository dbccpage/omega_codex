import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedSphericalParameters.RadialDeterminantOperator

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedSphericalParameters_loc
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def Hh (x : Mx n 𝕜) : ℝ := if dd 𝕜 = 1 then RCLike.re (of x).det else ‖(of x).det‖ ^ 2
theorem dsm : ContDiff ℝ ∞ fun x : Mx n 𝕜 => (of x).det := contDiff_det_matrixFun (fun x : Mx n 𝕜 => of x) fun i j => contDiff_apply_apply ℝ 𝕜 i j
theorem contDiff_Hh : ContDiff ℝ ∞ (Hh : Mx n 𝕜 → ℝ) := by
  unfold Hh
  split_ifs
  · exact (RCLike.reCLM (K := 𝕜)).contDiff.comp dsm
  · exact (contDiff_norm_sq 𝕜).comp dsm

theorem Hh_vl_eq_ch_dt (g : GL (Fin n) 𝕜) : (Hh (vl g) : ℂ) = ArchimedeanWhittaker.ch ((2 - dd 𝕜 : ℤ), 1) (dt g) := by
  have h0 : 0 < ‖(dt g).val‖ := norm_pos_iff.2 (dt g).ne_zero
  have e : (of (vl g)).det = (dt g).val := rfl
  rw [Hh, e, ArchimedeanWhittaker.ch, md, one_mul, ← ofReal_exp, Real.exp_log (pow_pos h0 _)]
  rcases (RealOrComplexCharacters.main 𝕜).2.2.2 with ⟨h1, h2⟩ | ⟨h1, -⟩
  · simp only [h1, if_true, cc, h2]
    norm_num
  · simp [h1]

theorem rA_two_sub_dd_one_eq_one : rA 𝕜 ((2 - dd 𝕜 : ℤ), 1) = 1 := by
  rcases (RealOrComplexCharacters.main 𝕜).2.2.2 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp [rA, h1]

def th (ρ : ℝ → ℂ) (r : ℝ) : ℂ := r * deriv ρ r
def ct (ρ : ℝ → ℂ) (t : ℝ) (g : GL (Fin n) 𝕜) : ℂ := ρ (t * Hh (vl g))

theorem smooth_cutoff₂ {ρ : ℝ → ℂ} (h : ContDiff ℝ ∞ ρ) (t : ℝ) : Sm (ct ρ t : GL (Fin n) 𝕜 → ℂ) :=
  smooth_of_contDiffOn (Ψ := fun x => ρ (t * Hh x)) (fun _ => rfl) (h.comp (contDiff_const.mul contDiff_Hh)).contDiffOn

theorem dE_ct_eq_ite_ct_th {ρ : ℝ → ℂ} (h : ContDiff ℝ ∞ ρ) (t : ℝ) (a b : Fin n) (g : GL (Fin n) 𝕜) :
    elementaryLieDerivative (MonoidHom.id _) a b (ct ρ t) g = if a = b then ct (th ρ) t g else 0 := by
  have h1 := DeterminantCharacterSmoothness.elementaryDeriv_character_det ((2 - dd 𝕜 : ℤ), 1) a b g
  simp only [← Hh_vl_eq_ch_dt, rA_two_sub_dd_one_eq_one] at h1
  rw [complexField_eq_sum_partialDeriv (smooth_of_contDiffOn (Ψ := fun x => (Hh x : ℂ)) (fun _ => rfl) (ofRealCLM.contDiff.comp contDiff_Hh).contDiffOn)] at h1
  simp only [pdV (fun x => (Hh x : ℂ))] at h1
  rw [complexField_eq_sum_partialDeriv (smooth_cutoff₂ h t)]
  unfold ct
  simp only [pdV (fun x => ρ (t * Hh x)), differential_operator_comp (ρ := fun r => ρ (t * r)) contDiff_Hh (h.comp (contDiff_const.mul contDiff_id)), deriv_comp_mul_left,
    mul_left_comm (cc _), ← Finset.mul_sum, h1, th]
  split_ifs <;> simp
  ring

theorem dE_mul_leibniz {F G : GL (Fin n) 𝕜 → ℂ} (hF : Sm F) (hG : Sm G) (a b : Fin n) (g : GL (Fin n) 𝕜) :
    elementaryLieDerivative (MonoidHom.id _) a b (fun y => F y * G y) g = elementaryLieDerivative (MonoidHom.id _) a b F g * G g + F g * elementaryLieDerivative (MonoidHom.id _) a b G g := by
  have h := (MatrixDerivatives.main 𝕜 n F hF).2.2.1 G hG
  rw [complexField_eq_sum_partialDeriv h.1, complexField_eq_sum_partialDeriv hF, complexField_eq_sum_partialDeriv hG, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [(h.2.2 k b g).1]; ring

theorem elementaryDerivative_add {F G : GL (Fin n) 𝕜 → ℂ} (hF : Sm F) (hG : Sm G) (a b : Fin n) (g : GL (Fin n) 𝕜) :
    elementaryLieDerivative (MonoidHom.id _) a b (fun y => F y + G y) g = elementaryLieDerivative (MonoidHom.id _) a b F g + elementaryLieDerivative (MonoidHom.id _) a b G g := by
  have h := (MatrixDerivatives.main 𝕜 n F hF).2.2.1 G hG
  rw [complexField_eq_sum_partialDeriv h.2.1, complexField_eq_sum_partialDeriv hF, complexField_eq_sum_partialDeriv hG, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [(h.2.2 k b g).2]; ring

def CutoffBall (n : ℕ) (𝕜 : Type) [RCLike 𝕜] : Set (Mx n 𝕜) := Metric.closedBall 0 (n + 1)
def Gd (f : GL (Fin n) 𝕜 → ℂ) : Prop := ∃ Φ, Good (CutoffBall n 𝕜) Φ ∧ f = fun g => Φ (vl g)
def op (a b : Fin n) (c : ℂ) (f : GL (Fin n) 𝕜 → ℂ) : GL (Fin n) 𝕜 → ℂ := fun x => elementaryLieDerivative (MonoidHom.id _) a b f x + if a = b then c * f x else 0

theorem Gd.sm {f : GL (Fin n) 𝕜 → ℂ} (h : Gd f) : Sm f := by
  obtain ⟨Φ, h, rfl⟩ := h
  exact smooth_of_contDiffOn (fun _ => rfl) h.1.contDiffOn
theorem Gd.mul {f : GL (Fin n) 𝕜 → ℂ} (h : Gd f) (c : ℂ) : Gd fun g => c * f g := by
  obtain ⟨Φ, h, rfl⟩ := h
  exact ⟨fun x => c * Φ x, ⟨contDiff_const.mul h.1, (tsupport_mul_subset_right (f := fun _ => c)).trans h.2⟩, rfl⟩
theorem Gd.add {f f' : GL (Fin n) 𝕜 → ℂ} (h : Gd f) (h' : Gd f') : Gd fun g => f g + f' g := by
  obtain ⟨Φ, h, rfl⟩ := h
  obtain ⟨Φ', h', rfl⟩ := h'
  exact ⟨_, h.add h', rfl⟩
theorem Gd.dE {f : GL (Fin n) 𝕜 → ℂ} (h : Gd f) (a b : Fin n) : Gd (elementaryLieDerivative (MonoidHom.id _) a b f) := by
  have hs := h.sm
  obtain ⟨Φ, h, rfl⟩ := h
  refine ⟨fun x => ∑ k, co k a x * P k b Φ x, ⟨ContDiff.sum fun k _ => (co (𝕜 := 𝕜) k a).contDiff.mul
    (((h.D _).1.sub (contDiff_const.mul (h.D _).1)).div_const _), (closure_minimal (fun x hx => ?_) (isClosed_tsupport Φ)).trans h.2⟩, funext fun g => ?_⟩
  · by_contra hn
    exact hx (by simp [P, D, fderiv_of_notMem_tsupport ℝ hn])
  · rw [complexField_eq_sum_partialDeriv hs]; simp only [pdV Φ]; rfl
theorem Gd.op {f : GL (Fin n) 𝕜 → ℂ} (h : Gd f) (a b : Fin n) (c : ℂ) : Gd (op a b c f) := by
  have := (h.dE a b).add (h.mul (if a = b then c else 0))
  simp only [ite_mul, zero_mul] at this
  exact this

theorem op_mul {ρ : ℝ → ℂ} (h : ContDiff ℝ ∞ ρ) (t : ℝ) {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (a b : Fin n) (c : ℂ) :
    op a b c (fun g => ct ρ t g * f g) = fun g => ct ρ t g * op a b c f g + ct (th ρ) t g * ((if a = b then 1 else 0) * f g) := by
  funext g
  rw [op, op, dE_mul_leibniz (smooth_cutoff₂ h t) hf, dE_ct_eq_ite_ct_th h]
  split_ifs <;> ring
theorem op_add {f f' : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (hf' : Sm f') (a b : Fin n) (c : ℂ) :
    op a b c (fun g => f g + f' g) = fun g => op a b c f g + op a b c f' g := by
  funext g
  rw [op, op, op, elementaryDerivative_add hf hf']
  split_ifs <;> ring

def Rho (ρ : ℝ → ℂ) : Prop := ContDiff ℝ ∞ ρ ∧ ∀ r, r < 1 ∨ 2 < r → ρ r = 0
theorem rho_th {ρ : ℝ → ℂ} {k : ℂ} (h : ContDiff ℝ ∞ ρ) (h0 : ∀ r, r < 1 → ρ r = 0) (h1 : ∀ r, 2 < r → ρ r = k) : Rho (th ρ) := by
  refine ⟨ofRealCLM.contDiff.mul (h.iterate_deriv 1), fun r hr => ?_⟩
  rcases hr with hr | hr
  · have : ρ =ᶠ[𝓝 r] fun _ => 0 := Filter.eventually_of_mem (Iio_mem_nhds hr) h0
    simp [th, this.deriv_eq]
  · have : ρ =ᶠ[𝓝 r] fun _ => k := Filter.eventually_of_mem (Ioi_mem_nhds hr) h1
    simp [th, this.deriv_eq]

inductive IsErrorTerm : (ℝ → GL (Fin n) 𝕜 → ℂ) → Prop
  | base {ρ f} : Rho ρ → Gd f → IsErrorTerm fun t g => ct ρ t g * f g
  | add {F G} : IsErrorTerm F → IsErrorTerm G → IsErrorTerm fun t g => F t g + G t g

theorem IsErrorTerm.sm {F : ℝ → GL (Fin n) 𝕜 → ℂ} (h : IsErrorTerm F) (t : ℝ) : Sm (F t) := by
  induction h with
  | base h1 h2 => exact ArchimedeanHaarMeasure.smooth_mul₂ (smooth_cutoff₂ h1.1 t) h2.sm
  | add _ _ h1 h2 => exact ((MatrixDerivatives.main 𝕜 n _ h1).2.2.1 _ h2).2.1
theorem IsErrorTerm.op {F : ℝ → GL (Fin n) 𝕜 → ℂ} (h : IsErrorTerm F) (a b : Fin n) (c : ℂ) : IsErrorTerm fun t => op a b c (F t) := by
  induction h with
  | base h1 h2 =>
    simp only [op_mul h1.1 _ h2.sm]
    exact (IsErrorTerm.base h1 (h2.op a b c)).add (IsErrorTerm.base (rho_th h1.1 (fun r hr => h1.2 r (Or.inl hr)) fun r hr => h1.2 r (Or.inr hr)) (h2.mul _))
  | add h1 h2 h3 h4 =>
    simp only [op_add (h1.sm _) (h2.sm _)]
    exact h3.add h4
theorem IsErrorTerm.mul {F : ℝ → GL (Fin n) 𝕜 → ℂ} (h : IsErrorTerm F) (c : ℂ) : IsErrorTerm fun t g => c * F t g := by
  induction h with
  | base h1 h2 => simp only [mul_left_comm c]; exact IsErrorTerm.base h1 (h2.mul c)
  | add _ _ h3 h4 => simp only [mul_add]; exact h3.add h4
theorem er0 : IsErrorTerm fun (_ : ℝ) (_ : GL (Fin n) 𝕜) => (0 : ℂ) := by
  have := IsErrorTerm.base (n := n) (𝕜 := 𝕜) (ρ := fun _ => 0) ⟨contDiff_const, fun _ _ => rfl⟩ ⟨_, good_zero _, rfl⟩
  simpa using this
theorem isErrorTerm_sum {ι : Type} (s : Finset ι) (F : ι → ℝ → GL (Fin n) 𝕜 → ℂ) (h : ∀ i, IsErrorTerm (F i)) : IsErrorTerm fun t g => ∑ i ∈ s, F i t g := by
  induction s using Finset.induction_on with
  | empty => simpa using er0
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem foldr_cutoff_mul_eq_add_error {ρ : ℝ → ℂ} (h : ContDiff ℝ ∞ ρ) (h' : Rho (th ρ)) {f : GL (Fin n) 𝕜 → ℂ} (hf : Gd f) (σ : Fin n → Fin n) (c : Fin n → ℂ) (L : List (Fin n)) :
    Gd (L.foldr (fun b => op (σ b) b (c b)) f) ∧ ∃ E, IsErrorTerm E ∧ ∀ t, L.foldr (fun b => op (σ b) b (c b)) (fun g => ct ρ t g * f g) =
      fun g => ct ρ t g * L.foldr (fun b => op (σ b) b (c b)) f g + E t g := by
  induction L with
  | nil => exact ⟨hf, _, er0, fun t => by simp⟩
  | cons b L ih =>
    obtain ⟨h1, E, h2, h3⟩ := ih
    refine ⟨h1.op _ _ _, _, (IsErrorTerm.base h' (h1.mul (if σ b = b then 1 else 0))).add (h2.op (σ b) b (c b)), fun t => ?_⟩
    rw [List.foldr_cons, h3, op_add (ArchimedeanHaarMeasure.smooth_mul₂ (smooth_cutoff₂ h t) h1.sm) (h2.sm t), op_mul h t h1.sm]
    funext g; simp only [List.foldr_cons]; ring

theorem capelli_cutoff_mul_eq_add_error {ρ : ℝ → ℂ} (h : ContDiff ℝ ∞ ρ) (h' : Rho (th ρ)) {f : GL (Fin n) 𝕜 → ℂ} (hf : Gd f) (u : ℂ) :
    ∃ E, IsErrorTerm E ∧ ∀ t g, capelli (MonoidHom.id _) u (fun g => ct ρ t g * f g) g = ct ρ t g * capelli (MonoidHom.id _) u f g + E t g := by
  choose E h1 h2 using fun σ : Equiv.Perm (Fin n) => (foldr_cutoff_mul_eq_add_error h h' hf σ (fun b => u + ((n : ℂ) - 1) / 2 - b.val) (List.finRange n)).2
  refine ⟨_, isErrorTerm_sum Finset.univ _ fun σ => (h1 σ).mul (σ.sign : ℤ), fun t g => ?_⟩
  rw [capelli, capelli, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have := congrFun (h2 σ t) g
  unfold op at this
  rw [this]; ring

end GeneralLinearForms.Proofs₂.TemperedSphericalParameters_loc
