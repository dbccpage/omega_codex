import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GodementJacquet.ComparisonNonvanishing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.GodementJacquetMeasurability

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem localTestFamily_self (v : Pl k) (T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ : Mx n (v.adicCompletion k) → ℂ) : PsW v T M N χ Ψ v = Ψ := by
  unfold PsW; exact Function.update_self _ _ _

theorem localTestFunction_of_ne (v : Pl k) (T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ : Mx n (v.adicCompletion k) → ℂ) {u : Pl k} (hu : u ≠ v) :
    PsW v T M N χ Ψ u = if u ∈ T then DetCharacterTestFunction χ u (pv u N.val) else IK u (pv u M.val) := by
  unfold PsW; exact Function.update_of_ne hu _ _

theorem productFunction_eq_local_mul (v : Pl k) (T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ : Mx n (v.adicCompletion k) → ℂ) (P : Finset (Pl k)) (hv : v ∈ P)
    (b : (Fin (n * n) → EE k) → ℂ) (x : Fin (n * n) → Ad k) : AdelicProductTestFunction P (PsW v T M N χ Ψ) b x = Ψ (mv v x) * AdelicProductTestFunction P (PsW v T M N χ fun _ => 1) b x := by
  unfold AdelicProductTestFunction
  split_ifs with h
  · rw [← Finset.mul_prod_erase P _ hv, ← Finset.mul_prod_erase P (fun u => PsW v T M N χ (fun _ => 1) u (mv u x)) hv, localTestFamily_self, localTestFamily_self]
    have e : ∏ u ∈ P.erase v, PsW v T M N χ Ψ u (mv u x) = ∏ u ∈ P.erase v, PsW v T M N χ (fun _ => 1) u (mv u x) :=
      Finset.prod_congr rfl fun u hu => by rw [localTestFunction_of_ne _ _ _ _ _ _ (Finset.ne_of_mem_erase hu), localTestFunction_of_ne _ _ _ _ _ _ (Finset.ne_of_mem_erase hu)]
    rw [e]; ring
  · rw [mul_zero]

theorem schwartzBruhat_vanishing_condition (v : Pl k) (T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (P : Finset (Pl k)) (hv : v ∈ P)
    (b : (Fin (n * n) → EE k) → ℂ) : Nov v (AdelicProductTestFunction P (PsW (n := n) v T M N χ fun _ => 1) b) := by
  intro x x' h1 h2
  unfold AdelicProductTestFunction
  have hc : (∀ u ∉ P, ∀ i, ‖pv u (x i)‖ ≤ 1) ↔ (∀ u ∉ P, ∀ i, ‖pv u (x' i)‖ ≤ 1) := by
    refine forall_congr' fun u => forall_congr' fun hu => forall_congr' fun i => ?_
    rw [h2 u (fun h => hu (h ▸ hv)) i]
  have hp : ∏ u ∈ P, PsW (n := n) v T M N χ (fun _ => 1) u (mv u x) = ∏ u ∈ P, PsW (n := n) v T M N χ (fun _ => 1) u (mv u x') := by
    refine Finset.prod_congr rfl fun u _ => ?_
    by_cases h : u = v
    · subst h; simp only [localTestFamily_self]
    · have : mv (n := n) u x = mv u x' := by funext a b; exact h2 u h _
      rw [this]
  rw [hp, h1]; simp only [hc]

theorem det_localMatrix_vec (l : Pl k) (x : Matrix (Fin n) (Fin n) (Ad k)) : (of (mv l (MatrixZetaIntegrals.vec x))).det = pv l x.det := by
  rw [RingHom.map_det]; congr 1; ext a b; simp [mv, vec_finProdFinEquiv]

theorem productFunction_eq_zero_of_det_eq_zero (v : Pl k) (T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ : Mx n (v.adicCompletion k) → ℂ) (P : Finset (Pl k))
    (b : (Fin (n * n) → EE k) → ℂ) (l : Pl k) (hl : l ∈ T) (hlP : l ∈ P) (hlv : l ≠ v) (x : Matrix (Fin n) (Fin n) (Ad k)) (hx : pv l x.det = 0) :
    AdelicProductTestFunction P (PsW v T M N χ Ψ) b (MatrixZetaIntegrals.vec x) = 0 := by
  unfold AdelicProductTestFunction
  split_ifs with h
  · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hlP ?_)
    rw [localTestFunction_of_ne _ _ _ _ _ _ hlv, if_pos hl]
    unfold DetCharacterTestFunction
    rw [dif_neg]
    intro hu
    have := (Matrix.isUnit_iff_isUnit_det _).1 hu
    rw [det_localMatrix_vec, hx] at this
    exact not_isUnit_zero this
  · rfl

theorem productFunction_scaled_eq_zero_of_det_eq_zero (P : Finset (Pl k)) (Ψ' : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (b' : (Fin (n * n) → EE k) → ℂ) (l : Pl k) (hlP : l ∈ P) (d : (Ad k)ˣ)
    (hd : pv l d.val = 1) (hsup : ∃ a : (l.adicCompletion k)ˣ, ∀ y, Ψ' l y ≠ 0 → ∃ κ : GL (Fin n) (l.adicCompletion k), ∀ i j, y i j = a.val * κ.val i j)
    (x : Matrix (Fin n) (Fin n) (Ad k)) (hx : pv l x.det = 0) : AdelicProductTestFunction P Ψ' b' (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec x i) = 0 := by
  unfold AdelicProductTestFunction
  split_ifs with h
  · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hlP ?_)
    have hd' : pv l (d⁻¹).val = 1 := by
      have : pv l (d⁻¹).val * pv l d.val = 1 := by rw [← map_mul, Units.inv_mul, map_one]
      rwa [hd, mul_one] at this
    have e : mv (n := n) l (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec x i) = mv l (MatrixZetaIntegrals.vec x) := by
      funext a b; simp only [mv, map_mul, hd', one_mul]
    rw [e]
    by_contra hne
    obtain ⟨a, ha⟩ := hsup
    obtain ⟨κ, hκ⟩ := ha _ hne
    have e2 : of (mv l (MatrixZetaIntegrals.vec x)) = a.val • κ.val := Matrix.ext fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact hκ i j
    have h3 := det_localMatrix_vec l x
    rw [e2, hx, Matrix.det_smul] at h3
    exact mul_ne_zero (pow_ne_zero _ a.ne_zero) ((Matrix.isUnit_iff_isUnit_det _).1 κ.isUnit).ne_zero h3
  · rfl

theorem Fv_PsW_eq_update (v : Pl k) (T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ : Mx n (v.adicCompletion k) → ℂ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) :
    (fun u => LocalMatrixFourierTransform₂ u (μ u) (PsW v T M N χ Ψ u)) = Function.update (fun u => LocalMatrixFourierTransform₂ u (μ u) (PsW v T M N χ (fun _ => 0) u)) v (LocalMatrixFourierTransform₂ v (μ v) Ψ) := by
  funext u
  by_cases h : u = v
  · subst h; rw [Function.update_self, localTestFamily_self]
  · rw [Function.update_of_ne h, localTestFunction_of_ne _ _ _ _ _ _ h, localTestFunction_of_ne _ _ _ _ _ _ h]

theorem norm_transpose_entries_le {K : Type} [NormedField K] (z : Mx n K) : ‖fun a b => z b a‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b =>
    (norm_le_pi_norm (z b) a).trans (norm_le_pi_norm z b)

theorem normT {K : Type} [NormedField K] (z : Mx n K) : ‖fun a b => z b a‖ = ‖z‖ := le_antisymm (norm_transpose_entries_le z) (norm_transpose_entries_le fun a b => z b a)

theorem fourier_eq_const_mul_congruenceIndicator (v : Pl k) (μ : Measure (v.adicCompletion k)) (Ψ : Mx n (v.adicCompletion k) → ℂ) (t : v.adicCompletion k) (c₂ : ℝ)
    (h : ConjTransposeFourierTransform v μ Ψ = fun y => if ‖y - of.symm 1‖ ≤ ‖t‖ then (c₂ : ℂ) else 0) : LocalMatrixFourierTransform₂ v μ Ψ = fun x => (c₂ : ℂ) * IK v t x := by
  funext x
  have h1 := congrFun h (fun a b => x b a)
  have e : (fun a b => x b a) - (of.symm 1 : Mx n (v.adicCompletion k)) = fun a b => (x - (of.symm 1 : Mx n (v.adicCompletion k))) b a := by
    funext a b; simp [Matrix.one_apply, eq_comm]
  simp only [ConjTransposeFourierTransform] at h1
  rw [e, normT] at h1
  have h2 := congrArg conj h1
  rw [Complex.conj_conj] at h2
  rw [h2]; unfold IK
  split_ifs <;> simp
