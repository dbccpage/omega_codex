import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.CellBounds.BumpClosure

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CellWordDerivatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def bq (X : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (β : (Fin n → 𝕜) → ℂ) (q : Fin n × Fin n × Bool) (x : Fin n → 𝕜) : ℂ := (cf q (bk (ConjugatedByCellPoint X x)) : ℂ) * β x
def b0 (X : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (β : (Fin n → 𝕜) → ℂ) (x : Fin n → 𝕜) : ℂ :=
  ((1 / 2 * (dd 𝕜 : ℂ)) * (RCLike.re (bk (ConjugatedByCellPoint X x)).trace : ℝ) + (-(n : ℂ) / 2 * (dd 𝕜 : ℂ)) * (RCLike.re (ConjugatedByCellPoint X x (Fin.last n) (Fin.last n)) : ℝ)) * β x +
    fderiv ℝ β x (fun j => ConjugatedByCellPoint X x (Fin.last n) j.castSucc)
def b1 (X : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (β : (Fin n → 𝕜) → ℂ) (x : Fin n → 𝕜) : ℂ := ((dd 𝕜 : ℂ) * (RCLike.re (ConjugatedByCellPoint X x (Fin.last n) (Fin.last n)) : ℝ)) * β x
def b2 (X : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (β : (Fin n → 𝕜) → ℂ) (x : Fin n → 𝕜) : ℂ := ((RCLike.im (ConjugatedByCellPoint X x (Fin.last n) (Fin.last n)) : ℝ) * I) * β x

theorem Bp_bq_of_Bp (X : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) {β : (Fin n → 𝕜) → ℂ} (hβ : IsSmoothCompactlySupported β) (q) : IsSmoothCompactlySupported (bq X β q) := by
  refine Bp_contDiff_mul ?_ hβ
  unfold cf bk
  split_ifs
  · exact contDiff_ofReal_im_comp (contDiff_Zx_apply X _ _)
  · exact contDiff_ofReal_re_comp (contDiff_Zx_apply X _ _)
theorem Bp_b1_of_Bp (X : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) {β : (Fin n → 𝕜) → ℂ} (hβ : IsSmoothCompactlySupported β) : IsSmoothCompactlySupported (b1 X β) :=
  Bp_contDiff_mul (contDiff_const.mul (contDiff_ofReal_re_comp (contDiff_Zx_apply X _ _))) hβ
theorem Bp_b2_of_Bp (X : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) {β : (Fin n → 𝕜) → ℂ} (hβ : IsSmoothCompactlySupported β) : IsSmoothCompactlySupported (b2 X β) :=
  Bp_contDiff_mul ((contDiff_ofReal_im_comp (contDiff_Zx_apply X _ _)).mul contDiff_const) hβ
theorem Bp_b0_of_Bp (X : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) {β : (Fin n → 𝕜) → ℂ} (hβ : IsSmoothCompactlySupported β) : IsSmoothCompactlySupported (b0 X β) := by
  refine Bp_add_of_Bp (Bp_contDiff_mul ((contDiff_const.mul (contDiff_ofReal_re_comp ?_)).add (contDiff_const.mul (contDiff_ofReal_re_comp (contDiff_Zx_apply X _ _)))) hβ) (Bp_fderiv_apply (fun j => contDiff_Zx_apply X _ _) hβ)
  simp only [Matrix.trace, bk, Matrix.diag_apply, of_apply]
  exact ContDiff.sum fun i _ => contDiff_Zx_apply X _ _

theorem add_mem_inducedSpace (k1d : InducedSpaceStability) {m : ℕ} {M : List CharacterEntry} {f f' : GL (Fin m) 𝕜 → ℂ} (h : f ∈ NormalisedPrincipalSeries M) (h' : f' ∈ NormalisedPrincipalSeries M) : f + f' ∈ NormalisedPrincipalSeries M := by
  simpa using (k1d 𝕜 m M f f' h h').1 1
theorem smul_mem_inducedSpace₂ (k1d : InducedSpaceStability) {m : ℕ} {M : List CharacterEntry} {f : GL (Fin m) 𝕜 → ℂ} (h : f ∈ NormalisedPrincipalSeries M) (c : ℂ) : c • f ∈ NormalisedPrincipalSeries M := by
  have := (k1d 𝕜 m M f f h h).1 (c - 1)
  rwa [sub_smul, one_smul, sub_add_cancel] at this
theorem sum_mem_inducedSpace (k1d : InducedSpaceStability) {m : ℕ} {M : List CharacterEntry} {f0 : GL (Fin m) 𝕜 → ℂ} (h0 : f0 ∈ NormalisedPrincipalSeries M) {ι : Type} (s : Finset ι) (f : ι → GL (Fin m) 𝕜 → ℂ)
    (h : ∀ i ∈ s, f i ∈ NormalisedPrincipalSeries M) : ∑ i ∈ s, f i ∈ NormalisedPrincipalSeries M := by
  induction s using Finset.induction_on with
  | empty => simpa using smul_mem_inducedSpace₂ k1d h0 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_inducedSpace k1d (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem mp_inv (t : 𝕜) (s : ℂ) : mp t s * mp t (-s) = 1 := by
  rw [mp, mp, ← Complex.exp_add]; simp
theorem cc_zero {z : 𝕜} (h : cc z = 0) : z = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [cc] at h1 h2
  exact RCLike.ext (by simpa using h1) (by simpa using h2)
theorem TT_off (M : List CharacterEntry) (φ : GL (Fin n) 𝕜 → ℂ) (β : (Fin n → 𝕜) → ℂ) {g : GL (Fin (n + 1)) 𝕜} (h : vv 0 g = 0) : TT M φ β g = 0 := by
  rw [TT, dif_pos (cc_zero h)]

theorem section_restrict_cell (cell : St_cell) {M : List CharacterEntry} {φ : GL (Fin n) 𝕜 → ℂ} (hφ : φ ∈ NormalisedPrincipalSeries M) {β : (Fin n → 𝕜) → ℂ} (hβ : IsSmoothCompactlySupported β) (x h) :
    TT M φ β (up n.le_succ h * sg (n + 1) * ur x) * mp h.val.det (-1 / 2) = β x * φ h :=
  congrFun ((cell 𝕜 n M φ hφ β hβ).2.1 x) h

theorem step (k1b : LieDerivativeRules) (k1c : ChainRuleAlongCurve) (k1d : InducedSpaceStability) (cell : St_cell) (cel0 : CellSectionExtensionality) {M : List CharacterEntry} {φ : GL (Fin n) 𝕜 → ℂ} (hφ : φ ∈ NormalisedPrincipalSeries M)
    {β : (Fin n → 𝕜) → ℂ} (hβ : IsSmoothCompactlySupported β) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) :
    li X (TT M φ β) = ∑ q, TT M (fld q φ) (bq X β q) + TT M φ (b0 X β) + (M.getD n 0).2 • TT M φ (b1 X β) + ((M.getD n 0).1 : ℂ) • TT M φ (b2 X β) := by
  have hT := (cell 𝕜 n M φ hφ β hβ)
  have hq : ∀ q, fld q φ ∈ NormalisedPrincipalSeries M := fun q => (k1d 𝕜 n M φ φ hφ hφ).2.1 _
  refine cel0 𝕜 n M _ ((k1d 𝕜 (n + 1) M _ _ hT.1 hT.1).2.1 X) _ ?_ ?_ ?_
  · refine add_mem_inducedSpace k1d (add_mem_inducedSpace k1d (add_mem_inducedSpace k1d (sum_mem_inducedSpace k1d hT.1 _ _ fun q _ => ?_) ?_) (smul_mem_inducedSpace₂ k1d ?_ _)) (smul_mem_inducedSpace₂ k1d ?_ _)
    · exact (cell 𝕜 n M _ (hq q) _ (Bp_bq_of_Bp X hβ q)).1
    · exact (cell 𝕜 n M _ hφ _ (Bp_b0_of_Bp X hβ)).1
    · exact (cell 𝕜 n M _ hφ _ (Bp_b1_of_Bp X hβ)).1
    · exact (cell 𝕜 n M _ hφ _ (Bp_b2_of_Bp X hβ)).1
  · intro g hg
    refine ⟨hT.2.2.1 X g hg, ?_⟩
    simp [TT_off _ _ _ hg]
  · intro x
    ext h
    have hres : ∀ h x, TT M φ β (up n.le_succ h * sg (n + 1) * ur x) = β x * φ h * mp h.val.det (1 / 2) := by
      intro h x
      have m := mp_inv h.val.det (1 / 2)
      rw [← section_restrict_cell cell hφ hβ, neg_div]
      linear_combination (-TT M φ β (up n.le_succ h * sg (n + 1) * ur x)) * m
    simp only [JacquetFunctionals.res, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_mul, mul_assoc]
    rw [← mul_assoc (up n.le_succ h), section_restrict_cell cell hφ (Bp_b0_of_Bp X hβ), section_restrict_cell cell hφ (Bp_b1_of_Bp X hβ), section_restrict_cell cell hφ (Bp_b2_of_Bp X hβ)]
    simp only [fun q => section_restrict_cell cell (hq q) (Bp_bq_of_Bp X hβ q)]
    rw [lie_derivative_cell_formula k1b k1c hT.1 hφ.1 (hβ.1.differentiable (by simp)) hres, mul_assoc, neg_div, mp_inv, mul_one, li_eq_sum_cf_smul_fld k1b hφ.1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, bq, b0, b1, b2, kp]
    push_cast
    have : ∀ q : Fin n × Fin n × Bool, β x * ((cf q (bk (ConjugatedByCellPoint X x)) : ℂ) * fld q φ h) = (cf q (bk (ConjugatedByCellPoint X x)) : ℂ) * β x * fld q φ h := fun q => by ring
    simp only [this]
    ring

end GeneralLinearForms.Proofs₂.CellWordDerivatives
