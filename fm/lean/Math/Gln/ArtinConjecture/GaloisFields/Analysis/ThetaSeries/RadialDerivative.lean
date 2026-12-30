import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.RayIntegralDerivative
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology Set
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaSmoothness
open ArtinGalois.Z
variable {J : Type} [Fintype J] [DecidableEq J]


theorem alg [Nonempty J] (D : (J → ℂ) →L[ℂ] ℂ) (RB : Matrix J J ℂ) (u : J → ℂ) (G rc : ℂ) (j0 : J) :
    (D (rc • RB j0) * ((rc • RB).updateRow j0 u).det + G * ((rc • RB).updateRow j0 (RB j0)).det) -
      ∑ j with j ≠ j0, (D (rc • RB j) * ((rc • RB.updateRow j (RB j0)).updateRow j0 u).det +
        G * ((rc • RB.updateRow j (RB j0)).updateRow j0 (RB j)).det) =
    (Fintype.card J : ℂ) * rc ^ (Fintype.card J - 1) * (G * RB.det) +
      rc ^ Fintype.card J * (D u * (RB.updateRow j0 (RB j0)).det + G * (RB.updateRow j0 0).det) := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card J = n + 1 :=
    ⟨Fintype.card J - 1, (Nat.sub_add_cancel Fintype.card_pos).symm⟩
  have hsw : ∀ j ∈ (Finset.univ.filter fun j => j ≠ j0),
      (D (rc • RB j) * ((rc • RB.updateRow j (RB j0)).updateRow j0 u).det +
        G * ((rc • RB.updateRow j (RB j0)).updateRow j0 (RB j)).det) =
      -(rc ^ (n + 1) * ((RB.updateRow j u).det * D (RB j))) - rc ^ n * (G * RB.det) := by
    intro j hj
    have hj' : j ≠ j0 := (Finset.mem_filter.1 hj).2
    rw [det_updateRow_smul_left, det_updateRow_smul_left, hn, Nat.add_sub_cancel,
      det_swap_rows RB hj' (RB j0) u, det_swap_rows RB hj' (RB j0) (RB j)]
    have e1 : (RB.updateRow j u).updateRow j0 (RB j0) = RB.updateRow j u := by
      have : (RB.updateRow j u) j0 = RB j0 := updateRow_ne hj'.symm
      rw [← this, updateRow_eq_self]
    have e2 : (RB.updateRow j (RB j)).updateRow j0 (RB j0) = RB := by
      rw [updateRow_eq_self, updateRow_eq_self]
    rw [e1, e2, map_smul, smul_eq_mul]; ring
  rw [Finset.sum_congr rfl hsw]
  have hcr := congrArg D (cramer_rows RB u)
  rw [map_sum] at hcr
  simp only [map_smul, smul_eq_mul] at hcr
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)] at hcr
  have hz : (RB.updateRow j0 0).det = 0 := by simpa using det_updateRow_smul RB j0 (0 : ℂ) u
  rw [Finset.filter_ne', Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hn,
    nsmul_eq_mul, det_updateRow_smul_left, det_updateRow_smul_left, hn, Nat.add_sub_cancel,
    updateRow_eq_self, hz, map_smul, smul_eq_mul]
  have hs : ∑ x ∈ Finset.univ.erase j0, (RB.updateRow x u).det * D (RB x) =
      RB.det * D u - (RB.updateRow j0 u).det * D (RB j0) := by rw [← hcr]; ring
  rw [hs]
  push_cast
  ring

theorem auxiliary_fact₃ (r : ℝ) (V : J → J → ℂ) (s : J → ℂ) :
    Matrix.of (r • V) *ᵥ s = (r : ℂ) • (Matrix.of V *ᵥ s) := by
  ext k; simp [mulVec, dotProduct, Finset.mul_sum, Complex.real_smul, mul_assoc]

theorem R_real_smul (l : J → ℂ) (r : ℝ) (A : J → J → J → ℂ) : R l (r • A) = (r : ℂ) • R l A := by
  rw [← R_smul, Complex.coe_smul]

theorem R_row (l : J → ℂ) (B : J → J → J → ℂ) (j : J) : Matrix.of (B j) *ᵥ star l = R l B j := rfl

theorem fderiv_line (h1a : T1a) [Nonempty J] {α : Frac J} (hα : Good α) (j0 : J) {r : ℝ} (hr : 0 < r)
    {H : J → J → ℂ} (hH : H ∈ Dom J) (A : J → J → J → ℂ) (v : J → J → ℂ) :
    fderiv ℂ (Fr j0 α r) (H, A) (v, 0) =
      deriv (fun w : ℂ => theta α (r • H + w • (r • v)) (Function.update (r • A) j0 (H + w • v))) 0 := by
  have hd := (Fr_diff h1a hα j0 hr (z := (H, A)) ⟨hH, mem_univ _⟩).hasFDerivAt
  have hl : HasDerivAt (fun w : ℂ => (H, A) + w • ((v, 0) : ThetaParameterSpace J)) (v, 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const ((v, 0) : ThetaParameterSpace J)).const_add (H, A)
  have hd' : HasFDerivAt (Fr j0 α r) (fderiv ℂ (Fr j0 α r) (H, A)) ((H, A) + (0 : ℂ) • ((v, 0) : ThetaParameterSpace J)) := by
    rw [zero_smul, add_zero]; exact hd
  have h2 := hd'.comp_hasDerivAt (0 : ℂ) hl
  rw [← h2.deriv]
  congr 1
  funext w
  simp only [Function.comp_apply, Fr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_zero, add_zero, smul_add]
  rw [smul_comm r w v]

theorem term_identity [Nonempty J] (α : Frac J) (l : J → ℂ) (j0 : J) (r : ℝ) (H : J → J → ℂ)
    (B : J → J → J → ℂ) :
    ThetaTermLineDerivative α l j0 (r • H) (r • B j0) (r • B) H (B j0) -
      ∑ j with j ≠ j0, ThetaTermLineDerivative α l j0 (r • H) (r • B j) (r • Function.update B j (B j0)) H (B j) =
    (Fintype.card J : ℂ) * (r : ℂ) ^ (Fintype.card J - 1) * term α l (r • H) B +
      (r : ℂ) ^ Fintype.card J * ThetaTermLineDerivative α l j0 (r • H) H B (B j0) 0 := by
  have h0 : Matrix.of (0 : J → J → ℂ) *ᵥ star l = 0 := by ext k; simp [mulVec, dotProduct]
  simp only [ThetaTermLineDerivative, term_eq, auxiliary_fact₃, R_real_smul, R_update, R_row, h0]
  exact alg _ (R l B) _ _ _ j0

theorem f_eq (α : Frac J) (H : J → J → ℂ) (B : J → J → J → ℂ) (t : ℝ) :
    theta α (t • H) (t • B) = (t : ℂ) ^ Fintype.card J * theta α (t • H) B := by
  rw [← Complex.coe_smul t B, theta_smul]

def fd (α : Frac J) (j0 : J) (H : J → J → ℂ) (B : J → J → J → ℂ) (r : ℝ) : ℂ :=
  (Fintype.card J : ℂ) * (r : ℂ) ^ (Fintype.card J - 1) * theta α (r • H) B +
    (r : ℂ) ^ Fintype.card J *
      deriv (fun w : ℂ => theta α (r • H + w • H) (Function.update B j0 (B j0 + w • 0))) 0

theorem f_hasDeriv (h1a : T1a) [Nonempty J] {α : Frac J} (hα : Good α) (j0 : J) {H : J → J → ℂ}
    (hH : H ∈ Dom J) (B : J → J → J → ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => theta α (t • H) (t • B)) (fd α j0 H B r) r := by
  let ec : ℂ → ℂ := fun w => theta α (w • H) B
  have hin : ((r : ℂ) • H, B) ∈ ThetaParameterDomain J := ⟨by rw [Complex.coe_smul]; exact dom_smul hH hr, mem_univ _⟩
  have hTh : DifferentiableAt ℂ (ThetaOnParameters α) ((r : ℂ) • H, B) :=
    (h1a J α hα).1.differentiableAt (isOpen_thetaParameterDomain.mem_nhds hin)
  have hdi : DifferentiableAt ℂ ec (r : ℂ) := by
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (w • H, B)) (r : ℂ) := by fun_prop
    exact hTh.comp (r : ℂ) h1
  have hshift : (fun w : ℂ => theta α (r • H + w • H) (Function.update B j0 (B j0 + w • 0))) =
      fun w => ec ((r : ℂ) + w) := by
    funext w
    simp only [ec, smul_zero, add_zero, Function.update_eq_self, add_smul, Complex.coe_smul]
  have hde : HasDerivAt (fun t : ℝ => ec (t : ℂ))
      (deriv (fun w : ℂ => theta α (r • H + w • H) (Function.update B j0 (B j0 + w • 0))) 0) r := by
    rw [hshift, deriv_comp_const_add, add_zero]
    exact hdi.hasDerivAt.comp_ofReal
  have hp : HasDerivAt (fun t : ℝ => (t : ℂ) ^ Fintype.card J)
      ((Fintype.card J : ℂ) * (r : ℂ) ^ (Fintype.card J - 1)) r :=
    (hasDerivAt_pow (Fintype.card J) (r : ℂ)).comp_ofReal
  have hm := hp.mul hde
  have e : (fun t : ℝ => theta α (t • H) (t • B)) = fun t : ℝ => (t : ℂ) ^ Fintype.card J * ec (t : ℂ) := by
    funext t; rw [f_eq]; simp only [ec, Complex.coe_smul]
  have hv : fd α j0 H B r = (Fintype.card J : ℂ) * (r : ℂ) ^ (Fintype.card J - 1) * ec (r : ℂ) +
      (r : ℂ) ^ Fintype.card J *
        deriv (fun w : ℂ => theta α (r • H + w • H) (Function.update B j0 (B j0 + w • 0))) 0 := by
    simp only [fd, ec, Complex.coe_smul]
  rw [e, hv]
  exact hm

theorem pointwise (h1a : T1a) [Nonempty J] {α : Frac J} (hα : Good α) (j0 : J) {H : J → J → ℂ}
    (hH : H ∈ Dom J) (B : J → J → J → ℂ) {r : ℝ} (hr : 0 < r) :
    fderiv ℂ (Fr j0 α r) (H, B) (B j0, 0) -
      ∑ j with j ≠ j0, fderiv ℂ (Fr j0 α r) (H, Function.update B j (B j0)) (B j, 0) = fd α j0 H B r := by
  have hrH := dom_smul hH hr
  rw [fderiv_line h1a hα j0 hr hH]
  rw [Finset.sum_congr rfl fun j _ => fderiv_line h1a hα j0 hr hH (Function.update B j (B j0)) (B j)]
  have hb := tw h1a hα j0 hrH (r • B j0) (r • B) H (B j0)
  have hc : ∀ j ∈ (Finset.univ.filter fun j => j ≠ j0), HasSum
      (fun l => ThetaTermLineDerivative α l j0 (r • H) (r • B j) (r • Function.update B j (B j0)) H (B j))
      (deriv (fun z : ℂ => theta α (r • H + z • (r • B j))
        (Function.update (r • Function.update B j (B j0)) j0 (H + z • B j))) 0) :=
    fun j _ => tw h1a hα j0 hrH (r • B j) (r • Function.update B j (B j0)) H (B j)
  have ha := tw h1a hα j0 hrH H B (B j0) 0
  have ht : HasSum (fun l => term α l (r • H) B) (theta α (r • H) B) :=
    (term_summable h1a hα hrH B).hasSum
  have hL := hb.sub (hasSum_sum hc)
  have hR := (ht.mul_left ((Fintype.card J : ℂ) * (r : ℂ) ^ (Fintype.card J - 1))).add
    (ha.mul_left ((r : ℂ) ^ Fintype.card J))
  have heq : (fun l => ThetaTermLineDerivative α l j0 (r • H) (r • B j0) (r • B) H (B j0) -
      ∑ j with j ≠ j0, ThetaTermLineDerivative α l j0 (r • H) (r • B j) (r • Function.update B j (B j0)) H (B j)) =
      (fun l => (Fintype.card J : ℂ) * (r : ℂ) ^ (Fintype.card J - 1) * term α l (r • H) B +
        (r : ℂ) ^ Fintype.card J * ThetaTermLineDerivative α l j0 (r • H) H B (B j0) 0) :=
    funext fun l => term_identity α l j0 r H B
  rw [heq] at hL
  exact hL.unique hR

end ArtinGaloisProofs.ThetaSmoothness
