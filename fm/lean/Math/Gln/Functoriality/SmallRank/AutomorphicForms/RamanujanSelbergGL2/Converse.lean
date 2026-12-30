import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.StatementComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.StandardModule
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.RealExistence
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open AdelicSymplecticBasics (Pl Fv)
def Bdd : Prop := ∀ (K : Type) [Field K] [NumberField K] (π : Cusp K (Fin 2)), π.Unitary → ∀ ψ ∈ π.fin, ψ ≠ 0 → IsAdelicCuspFormGLTwo ψ
def SmT : Prop := ∀ (K : Type) [Field K] [NumberField K] (π : Cusp K (Fin 2)) (𝕜 : Type) [RCLike 𝕜] (j : G2 𝕜 →* AdelicGLTwo₄ K) P T,
  Continuous j → IsGK P → IsGKModuleMap j P π.1 T → ∀ f ∈ P, SmoothAt j (T f)
def ConvF : Prop := IsoA → IsoB → IsoD → SanDom → LocF → Bdd → AutomorphicTensorProduct.In → ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], RamanujanAll k →
  ∀ π : Cusp k (Fin 2), π.Unitary → ∀ v, TensorProductLocalParameters.TpF (AutomorphicTensorProduct.cf π two_pos) v
def ConvI : Prop := IsoA → IsoB → IsoD → SanDom → Bdd → SmT → AlgC → AlgK → ∀ (K : Type) [Field K] [NumberField K],
  SelbergReal K → SelbergComplex K → ∀ π : Cusp K (Fin 2), π.Unitary → TotallyRealFunctoriality.TpA π
def Equiv : Prop := AutomorphicTensorProduct.In → ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k],
  (RamanujanAll k ∧ SelbergReal k ∧ SelbergComplex k) ↔ ∀ π : UC k, π.1.1 = 2 → TotallyRealAndCMFunctoriality.Tempered π
end GT
end
end
section
open Matrix Filter Topology
open scoped ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace GT.Bd
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
theorem radial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : E → ℂ} {L : E → E →L[ℝ] ℂ}
    (hw : ∀ Y s, HasDerivAt (fun s : ℝ => w (s • Y)) (L (s • Y) Y) s) (hL : ContinuousAt L 0) :
    HasFDerivAt w (L 0) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.1 hL c hc
  filter_upwards [Metric.ball_mem_nhds 0 δ0] with Y hY
  have d : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => w (s • Y) - (s : ℝ) • L 0 Y)
      (L (s • Y) Y - L 0 Y) (Set.Icc 0 1) s := fun s _ =>
    ((hw Y s).sub (by simpa using (hasDerivAt_id s).smul_const (L 0 Y))).hasDerivWithinAt
  have b : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖L (s • Y) Y - L 0 Y‖ ≤ c * ‖Y‖ := fun s hs => by
    have h1 : dist (s • Y) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
      have := mem_ball_zero_iff.1 hY
      nlinarith [norm_nonneg Y, hs.2]
    have h2 := hδ h1
    rw [dist_eq_norm] at h2
    rw [← _root_.sub_apply]
    exact ((L (s • Y) - L 0).le_opNorm Y).trans (mul_le_mul_of_nonneg_right h2.le (norm_nonneg _))
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le d b
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  simpa [sub_sub, add_comm] using this
variable {𝕜 : Type} [RCLike 𝕜]
abbrev MM (𝕜 : Type) := Fin 2 → Fin 2 → 𝕜
def MatrixExpUnit₃ (y : MM 𝕜) : G2 𝕜 := matrixExpGL (Matrix.of y) 1
theorem matrixExpUnit_smul (s : ℝ) (Y : MM 𝕜) : MatrixExpUnit₃ (s • Y) = matrixExpGL (Matrix.of Y) s := Units.ext (by
  simp only [MatrixExpUnit₃, expG_val]
  congr 1
  ext a b
  simp [RCLike.real_smul_eq_coe_mul])
theorem matrixExpUnit_zero : MatrixExpUnit₃ (0 : MM 𝕜) = 1 := by
  simpa using matrixExpUnit_smul (𝕜 := 𝕜) 0 0 |>.trans (expG_zero _)
def ex (y : MM 𝕜) : MM 𝕜 := fun a b => NormedSpace.exp (Matrix.of y) a b
theorem ex_val (y : MM 𝕜) : (MatrixExpUnit₃ y).val = Matrix.of (ex y) := by
  simp [MatrixExpUnit₃, expG_val]; rfl
set_option backward.isDefEq.respectTransparency false in
theorem ex_strict : HasStrictFDerivAt (ex : MM 𝕜 → MM 𝕜) ((ContinuousLinearEquiv.refl ℝ (MM 𝕜) : MM 𝕜 ≃L[ℝ] MM 𝕜) : MM 𝕜 →L[ℝ] MM 𝕜) 0 := by
  open scoped Matrix.Norms.Operator in
  have : CompleteSpace (M2 𝕜) := FiniteDimensional.complete ℝ _
  let oL : MM 𝕜 →L[ℝ] M2 𝕜 := LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  let mL : M2 𝕜 →L[ℝ] MM 𝕜 := LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).symm.toLinearMap
  have h := hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := M2 𝕜)
  have h1 : HasStrictFDerivAt NormedSpace.exp (1 : M2 𝕜 →L[ℝ] M2 𝕜) (oL 0) := by rw [map_zero]; exact h
  have h2 := h1.comp 0 oL.hasStrictFDerivAt
  have h3 := mL.hasStrictFDerivAt.comp 0 h2
  refine h3.congr_fderiv ?_
  ext x a b
  rfl
end GT.Bd
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace GT.HeckeCosetMatrices
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt IntegralGLSubgroup IsIntegralMatrix₃ mem_integralGL_iff_norm_det norm_add_le_of_le_local norm_sub_le_of_le_local integralGLSubgroup_open)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {ι : Type} [Fintype ι]
def al (ϖ : (Fv K v)ˣ) (b : ι → Fv K v) : Option ι → G2 (Fv K v) :=
  fun o => o.elim (diag 1 ϖ) fun i => n (b i) * diag ϖ 1
variable {ϖ : (Fv K v)ˣ} {b : ι → Fv K v}
theorem heckeMatrix_none : (al ϖ b none).val = !![1, 0; 0, (ϖ : Fv K v)] := by simp [al, diag]
theorem heckeMatrix_some (i : ι) : (al ϖ b (some i)).val = !![(ϖ : Fv K v), b i; 0, 1] := by
  simp [al, diag, n, Matrix.mul_fin_two]
theorem heckeMatrix_none_inv : ((al ϖ b none)⁻¹).val = !![1, 0; 0, (ϖ : Fv K v)⁻¹] := by
  show (diag 1 ϖ)⁻¹.val = _
  show !![((1 : (Fv K v)ˣ)⁻¹ : (Fv K v)ˣ).val, 0; 0, (ϖ⁻¹ : (Fv K v)ˣ).val] = _
  simp
theorem heckeMatrix_some_inv (i : ι) : ((al ϖ b (some i))⁻¹).val = !![(ϖ : Fv K v)⁻¹, -((ϖ : Fv K v)⁻¹ * b i); 0, 1] := by
  show (n (b i) * diag ϖ 1)⁻¹.val = _
  rw [_root_.mul_inv_rev, Units.val_mul]
  show !![(ϖ⁻¹ : (Fv K v)ˣ).val, 0; 0, ((1 : (Fv K v)ˣ)⁻¹ : (Fv K v)ˣ).val] * !![1, -b i; 0, 1] = _
  simp [Matrix.mul_fin_two]
theorem norm_det_heckeMatrix (o : Option ι) : ‖(al ϖ b o).val.det‖ = ‖(ϖ : Fv K v)‖ := by
  cases o with
  | none => rw [heckeMatrix_none]; simp [det_fin_two]
  | some i => rw [heckeMatrix_some]; simp [det_fin_two]
theorem int2 {a b c d : Fv K v} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    IsIntegralMatrix₃ v !![a, b; c, d] := fun i j => by
  fin_cases i <;> fin_cases j <;> simpa [-Valued.toNormedField.norm_le_one_iff]
theorem norm_le_uniformizer_or_norm_eq_one (hϖ : Unif ϖ) {x : Fv K v} (h : ‖x‖ ≤ 1) : ‖x‖ ≤ ‖(ϖ : Fv K v)‖ ∨ ‖x‖ = 1 :=
  h.lt_or_eq.imp (hϖ.2 x) id
theorem resid (hb : Reps b) (hϖ : Unif ϖ) {x : Fv K v} (h : ‖x‖ ≤ 1) : ∃ i, ‖x - b i‖ ≤ ‖(ϖ : Fv K v)‖ := by
  obtain ⟨i, hi, -⟩ := hb.2 x h
  exact ⟨i, hϖ.2 _ hi⟩
theorem div_le {x : Fv K v} (h : ‖x‖ ≤ ‖(ϖ : Fv K v)‖) : ‖(ϖ : Fv K v)⁻¹ * x‖ ≤ 1 := by
  have : 0 < ‖(ϖ : Fv K v)‖ := norm_pos_iff.2 ϖ.ne_zero
  rw [norm_mul, norm_inv]
  exact inv_mul_le_one_of_le₀ h this.le
theorem mul_le' {x y : Fv K v} {r : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ r) : ‖x * y‖ ≤ r := by
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
theorem mul2 {A : Type} [CommRing A] (a b c d : A) (M : Matrix (Fin 2) (Fin 2) A) : !![a, b; c, d] * M =
    !![a * M 0 0 + b * M 1 0, a * M 0 1 + b * M 1 1; c * M 0 0 + d * M 1 0, c * M 0 1 + d * M 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem al_none_inv_mul_val (m : G2 (Fv K v)) : ((al ϖ b none)⁻¹ * m).val =
    !![m.val 0 0, m.val 0 1; (ϖ : Fv K v)⁻¹ * m.val 1 0, (ϖ : Fv K v)⁻¹ * m.val 1 1] := by
  rw [Units.val_mul, heckeMatrix_none_inv, mul2]
  simp only [zero_mul, one_mul, zero_add, add_zero]
theorem al_some_inv_mul_val (i : ι) (m : G2 (Fv K v)) : ((al ϖ b (some i))⁻¹ * m).val =
    !![(ϖ : Fv K v)⁻¹ * (m.val 0 0 - b i * m.val 1 0), (ϖ : Fv K v)⁻¹ * (m.val 0 1 - b i * m.val 1 1);
      m.val 1 0, m.val 1 1] := by
  rw [Units.val_mul, heckeMatrix_some_inv, mul2]
  have h0 : (ϖ : Fv K v)⁻¹ * m.val 0 0 + -((ϖ : Fv K v)⁻¹ * b i) * m.val 1 0 = (ϖ : Fv K v)⁻¹ * (m.val 0 0 - b i * m.val 1 0) := by ring
  have h1 : (ϖ : Fv K v)⁻¹ * m.val 0 1 + -((ϖ : Fv K v)⁻¹ * b i) * m.val 1 1 = (ϖ : Fv K v)⁻¹ * (m.val 0 1 - b i * m.val 1 1) := by ring
  rw [h0, h1]
  simp only [zero_mul, one_mul, zero_add]
theorem cex (hb : Reps b) (hϖ : Unif ϖ) (m : G2 (Fv K v)) (hm : IsIntegralMatrix₃ v m.val)
    (hd : ‖m.val.det‖ = ‖(ϖ : Fv K v)‖) : ∃ o, (al ϖ b o)⁻¹ * m ∈ IntegralGLSubgroup v (Fin 2) := by
  have hr : ‖(ϖ : Fv K v)‖ ≠ 0 := norm_ne_zero_iff.2 ϖ.ne_zero
  have hdet : ∀ o, ‖((al ϖ b o)⁻¹ * m).val.det‖ = 1 := fun o => by
    have e : (al ϖ b o).val.det * ((al ϖ b o)⁻¹ * m).val.det = m.val.det := by
      rw [← det_mul, ← Units.val_mul, mul_inv_cancel_left]
    have : ‖(al ϖ b o).val.det * ((al ϖ b o)⁻¹ * m).val.det‖ = ‖m.val.det‖ := by rw [e]
    rw [norm_mul, norm_det_heckeMatrix, hd] at this
    exact mul_left_cancel₀ hr (this.trans (mul_one _).symm)
  have key : ∀ i, ‖m.val 0 0 - b i * m.val 1 0‖ ≤ ‖(ϖ : Fv K v)‖ → ‖m.val 0 1 - b i * m.val 1 1‖ ≤ ‖(ϖ : Fv K v)‖ →
      ∃ o, (al ϖ b o)⁻¹ * m ∈ IntegralGLSubgroup v (Fin 2) := fun i h0 h1 =>
    ⟨some i, mem_integralGL_iff_norm_det.2 ⟨by rw [al_some_inv_mul_val]; exact int2 (div_le h0) (div_le h1) (hm 1 0) (hm 1 1), hdet _⟩⟩
  rw [det_fin_two] at hd
  rcases norm_le_uniformizer_or_norm_eq_one hϖ (hm 1 0) with hc | hc
  · rcases norm_le_uniformizer_or_norm_eq_one hϖ (hm 1 1) with he | he
    · exact ⟨none, mem_integralGL_iff_norm_det.2 ⟨by rw [al_none_inv_mul_val]; exact int2 (hm 0 0) (hm 0 1) (div_le hc) (div_le he), hdet _⟩⟩
    · have e0 : m.val 1 1 ≠ 0 := norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)
      obtain ⟨i, hi⟩ := resid hb hϖ (x := m.val 0 1 / m.val 1 1) (by rw [norm_div, he, div_one]; exact hm 0 1)
      have h1 : ‖m.val 0 1 - b i * m.val 1 1‖ ≤ ‖(ϖ : Fv K v)‖ := by
        have := mul_le' (x := m.val 1 1) (by rw [he]) hi
        convert this using 2; field_simp
      refine key i ?_ h1
      have := norm_add_le_of_le_local hd.le (mul_le' (hm 1 0) h1)
      rw [← mul_one ‖_‖, ← he, ← norm_mul]
      convert this using 2; ring
  · have e0 : m.val 1 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
    obtain ⟨i, hi⟩ := resid hb hϖ (x := m.val 0 0 / m.val 1 0) (by rw [norm_div, hc, div_one]; exact hm 0 0)
    have h1 : ‖m.val 0 0 - b i * m.val 1 0‖ ≤ ‖(ϖ : Fv K v)‖ := by
      have := mul_le' (x := m.val 1 0) (by rw [hc]) hi
      convert this using 2; field_simp
    refine key i h1 ?_
    have := norm_sub_le_of_le_local (mul_le' (hm 1 1) h1) hd.le
    rw [← mul_one ‖_‖, ← hc, ← norm_mul]
    convert this using 2; ring
theorem eq_of_heckeMatrix_coset_eq (hb : Reps b) (hϖ : Unif ϖ) {o o' : Option ι} (h : (al ϖ b o)⁻¹ * al ϖ b o' ∈ IntegralGLSubgroup v (Fin 2)) : o = o' := by
  have h := (mem_integralGL_iff_norm_det.1 h).1
  have hr : 0 < ‖(ϖ : Fv K v)‖ := norm_pos_iff.2 ϖ.ne_zero
  have big : ¬ ‖(ϖ : Fv K v)⁻¹‖ ≤ 1 := by
    rw [norm_inv, not_le]; exact (one_lt_inv₀ hr).2 hϖ.1
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some j =>
      have := h 1 1
      rw [al_none_inv_mul_val, heckeMatrix_some] at this
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, mul_one] at this
      exact absurd this big
  | some i =>
    cases o' with
    | none =>
      have := h 0 0
      rw [al_some_inv_mul_val, heckeMatrix_none] at this
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, mul_zero, sub_zero] at this
      simp only [mul_one] at this
      exact absurd this big
    | some j =>
      have := h 0 1
      rw [al_some_inv_mul_val, heckeMatrix_some] at this
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, mul_one] at this
      rw [norm_mul, norm_inv, inv_mul_le_one₀ hr] at this
      obtain ⟨c, -, u⟩ := hb.2 (b j) (hb.1 j)
      have a1 := u j (by show ‖b j - b j‖ < 1; rw [sub_self, norm_zero]; exact one_pos)
      have a2 := u i (this.trans_lt hϖ.1)
      exact congrArg some (a2.trans a1.symm)
theorem exists_perm_hecke_cosets (hb : Reps b) (hϖ : Unif ϖ) {k : G2 (Fv K v)} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) :
    ∃ σ : Equiv.Perm (Option ι), ∀ o, (al ϖ b (σ o))⁻¹ * (k * al ϖ b o) ∈ IntegralGLSubgroup v (Fin 2) := by
  have ex : ∀ o, ∃ o', (al ϖ b o')⁻¹ * (k * al ϖ b o) ∈ IntegralGLSubgroup v (Fin 2) := fun o => by
    refine cex hb hϖ _ ?_ ?_
    · have hi : IsIntegralMatrix₃ v (al ϖ b o).val := by
        cases o with
        | none => rw [heckeMatrix_none]; exact int2 (by simp) (by simp) (by simp) hϖ.1.le
        | some c => rw [heckeMatrix_some]; exact int2 hϖ.1.le (hb.1 c) (by simp) (by simp)
      rw [Units.val_mul]; exact (mem_integralGL_iff_norm_det.1 hk).1.mul hi
    · rw [Units.val_mul, det_mul, norm_mul, (mem_integralGL_iff_norm_det.1 hk).2, norm_det_heckeMatrix, one_mul]
  choose σ hσ using ex
  have inj : Function.Injective σ := fun i j e => by
    have := mul_mem (inv_mem (hσ i)) (hσ j)
    rw [e] at this
    have e2 : ∀ a b c d : G2 (Fv K v), (a⁻¹ * (b * c))⁻¹ * (a⁻¹ * (b * d)) = c⁻¹ * d := fun a b c d => by group
    rw [e2] at this
    exact eq_of_heckeMatrix_coset_eq hb hϖ this
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 inj), hσ⟩
def TT (ρ : Rp (GLv (Fin 2) v)) (ϖ : (Fv K v)ˣ) (b : ι → Fv K v) : ρ.Y →ₗ[ℂ] ρ.Y := ∑ o, ρ.π (al ϖ b o)
theorem TT_fix (ρ : Rp (GLv (Fin 2) v)) (hb : Reps b) (hϖ : Unif ϖ) {y : ρ.Y} (hy : ∀ k ∈ IntegralGLSubgroup v (Fin 2), ρ.π k y = y)
    {k : G2 (Fv K v)} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) : ρ.π k (TT ρ ϖ b y) = TT ρ ϖ b y := by
  obtain ⟨σ, hσ⟩ := exists_perm_hecke_cosets hb hϖ hk
  simp only [TT, LinearMap.sum_apply, map_sum]
  rw [← Equiv.sum_comp σ (fun o => ρ.π (al ϖ b o) y)]
  refine Finset.sum_congr rfl fun o _ => ?_
  have e : k * al ϖ b o = al ϖ b (σ o) * ((al ϖ b (σ o))⁻¹ * (k * al ϖ b o)) := by group
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hy _ (hσ o)]
theorem eig (ρ : Rp (GLv (Fin 2) v)) (hb : Reps b) (hϖ : Unif ϖ) (ha : SymplecticTransfer.Admis ρ.π) (hs : ρ.Sph) :
    ∃ (y : ρ.Y) (a : ℂ), y ≠ 0 ∧ (∀ k ∈ IntegralGLSubgroup v (Fin 2), ρ.π k y = y) ∧ TT ρ ϖ b y = a • y := by
  let V : Submodule ℂ ρ.Y :=
    { carrier := {y | ∀ k ∈ IntegralGLSubgroup v (Fin 2), ρ.π k y = y}
      add_mem' := fun {x y} hx hy k hk => by rw [map_add, hx k hk, hy k hk]
      zero_mem' := fun k _ => map_zero _
      smul_mem' := fun c x hx k hk => by rw [map_smul, hx k hk] }
  obtain ⟨W, fW, hW⟩ := ha.2 (IntegralGLSubgroup v (Fin 2)) integralGLSubgroup_open
  have : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le (S₂ := W) fun x hx => hW x hx
  obtain ⟨y0, n0, f0⟩ := hs
  have : Nontrivial V := ⟨⟨⟨y0, f0⟩, 0, fun e => n0 (congrArg Subtype.val e)⟩⟩
  let T : Module.End ℂ V := (TT ρ ϖ b).restrict fun x hx k hk => TT_fix ρ hb hϖ hx hk
  obtain ⟨a, ha'⟩ := Module.End.exists_eigenvalue T
  obtain ⟨y, hy⟩ := ha'.exists_hasEigenvector
  exact ⟨y.1, a, fun e => hy.2 (Subtype.ext e), y.2, congrArg Subtype.val hy.apply_eq_smul⟩
end GT.HeckeCosetMatrices
end
end
section
open NumberField Matrix Complex
set_option linter.unusedVariables false
noncomputable section
namespace GT.PrincipalSeriesExponentVanishing
open AutomorphicRepresentationsGL hiding IsCusp
open AutomorphicRepresentationsGL.Loc
open SymplecticTransfer (rt)
section
variable {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H]
theorem core (j : G2 𝕜 →* H) (V : Submodule ℂ (H → ℂ)) {W : Set (H → ℂ)}
    {M P : Submodule ℂ (G2 𝕜 → ℂ)} (hM : IsIrreducibleAdmissibleLieKModule M) (hP : IsGK P) {ψ : H → ℂ}
    (hψ : ψ ∈ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap j M V T ∧ (∀ f ∈ M, T f ∈ W) ∧ φ ∈ M.map T})
    (h0 : ψ ≠ 0) (hm : Maps (MonoidHom.id _) P M) :
    ∃ T, IsGKModuleMap j P V T ∧ (∀ f ∈ P, T f ∈ W) ∧ ∃ f ∈ P, T f ≠ 0 := by
  have h1 : ∃ T₀, IsGKModuleMap j M V T₀ ∧ (∀ f ∈ M, T₀ f ∈ W) ∧ ∃ f₀ ∈ M, T₀ f₀ ≠ 0 := by
    by_contra hc
    refine h0 ((Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ hψ))
    rintro _ ⟨T, a, b, y, hy, rfl⟩
    exact (Submodule.mem_bot ℂ).2 (by_contra fun z => hc ⟨T, a, b, y, hy, z⟩)
  obtain ⟨T₀, hT, hW, f₀, hf₀, hl⟩ := h1
  obtain ⟨S, hS, f₁, hf₁, hne⟩ := hm
  have hd : ∀ f ∈ P, ∀ X, lieDerivativeAlong (MonoidHom.id _) X (S f) = S (lieDerivativeAlong (MonoidHom.id _) X f) :=
    fun f hf X => funext fun g => ((hS f hf).2.2 X g).deriv
  have hQ : IsGK (P.map S) := by
    rintro _ ⟨f, hf, rfl⟩
    have h := hM.1 (S f) (hS f hf).1
    exact ⟨h.1, h.2.1, fun k hk => ⟨rt k f, (hP f hf).2.2.1 k hk, (hS f hf).2.1 k hk⟩,
      fun X => ⟨_, (hP f hf).2.2.2 X, (hd f hf X).symm⟩⟩
  have hQM : P.map S ≤ M := Submodule.map_le_iff_le_comap.2 fun f hf => (hS f hf).1
  rcases hM.2.2.1 _ hQM hQ with h | h
  · exact absurd ((Submodule.mem_bot ℂ).1 (h ▸ Submodule.mem_map_of_mem hf₁)) hne
  obtain ⟨f₂, hf₂, rfl⟩ := h.symm ▸ hf₀
  refine ⟨T₀ ∘ₗ S, fun f hf => ⟨(hT _ (hS f hf).1).1, fun k hk => ?_, fun X g => ?_⟩,
    fun f hf => hW _ (hS f hf).1, f₂, hf₂, hl⟩
  · rw [LinearMap.comp_apply, (hS f hf).2.1 k hk]
    exact (hT _ (hS f hf).1).2.1 k hk
  · have h2 := (hT _ (hS f hf).1).2.2 X g
    rw [hd f hf X] at h2
    exact h2
theorem exp_val (t : ℝ) : (matrixExpGL (1 : M2 𝕜) t).val = ((Real.exp t : ℝ) : 𝕜) • (1 : M2 𝕜) := by
  have e : NormedSpace.exp ((t : ℝ) : 𝕜) = ((Real.exp t : ℝ) : 𝕜) := by
    rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.algebraMap_exp_comm t).symm
  rw [expG_val, ← diagonal_one, ← diagonal_smul, ← diagonal_smul, exp_diagonal]
  have s (r : ℝ) : r • (1 : 𝕜) = (r : 𝕜) := by rw [RCLike.real_smul_eq_coe_mul, mul_one]
  ext i k; simp [diagonal_apply, Pi.exp_def]
  simp only [s, e]
theorem cen_comm (t : ℝ) (g : G2 𝕜) : g * matrixExpGL (1 : M2 𝕜) t = matrixExpGL (1 : M2 𝕜) t * g :=
  Units.ext (by simp [Units.val_mul, exp_val])
theorem lie_one {f : G2 𝕜 → ℂ} {c : ℂ} (h : ∀ (t : ℝ) g, f (matrixExpGL (1 : M2 𝕜) t * g) = exp (c * t) * f g) :
    lieDerivativeAlong (MonoidHom.id _) (1 : M2 𝕜) f = c • f := funext fun g => by
  have e : (fun t : ℝ => f (g * MonoidHom.id _ (matrixExpGL (1 : M2 𝕜) t))) = fun t : ℝ => exp (c * t) * f g :=
    funext fun t => by rw [MonoidHom.id_apply, cen_comm, h]
  have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul c
  have d : HasDerivAt (fun t : ℝ => exp (c * t) * f g) (c * f g) 0 := by
    simpa using h1.cexp.mul_const (f g)
  show deriv _ 0 = _
  rw [e, d.deriv]; rfl
theorem cen_re {j : G2 𝕜 →* H} {V : Submodule ℂ (H → ℂ)} {P : Submodule ℂ (G2 𝕜 → ℂ)} {T} {c : ℂ}
    (hT : IsGKModuleMap j P V T) {f} (hf : f ∈ P) (hc : lieDerivativeAlong (MonoidHom.id _) (1 : M2 𝕜) f = c • f)
    (hb : ∃ C, ∀ g, ‖T f g‖ ≤ C) (h0 : T f ≠ 0) : c.re = 0 := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  obtain ⟨C, hC⟩ := hb
  let h : ℝ → ℂ := fun t => T f (y * j (matrixExpGL 1 t))
  have d : ∀ t, HasDerivAt h (c * h t) t := fun t => by
    have a := (hT f hf).2.2 1 (y * j (matrixExpGL 1 t))
    rw [hc, map_smul] at a
    have e : (fun s => T f (y * j (matrixExpGL 1 t) * j (matrixExpGL 1 s))) = fun s => h (t + s) :=
      funext fun s => by simp only [h, expG_add, map_mul, mul_assoc]
    rw [e] at a
    have b := HasDerivAt.comp_add_const (f := fun s => h (t + s)) t (-t) (by simpa using a)
    simpa [h] using b
  have k : ∀ t : ℝ, h t = exp (c * t) * h 0 := fun t => by
    let G : ℝ → ℂ := fun t => exp (-(c * t)) * h t
    have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -(c * (t : ℂ))) (-c) t := fun t => by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c).fun_neg
    have g : ∀ t, HasDerivAt G 0 t := fun t => by
      have := (h1 t).cexp.fun_mul (d t)
      rw [show exp (-(c * t)) * -c * h t + exp (-(c * t)) * (c * h t) = 0 by ring] at this
      exact this
    have := is_const_of_deriv_eq_zero (fun t => (g t).differentiableAt) (fun t => (g t).deriv) t 0
    simp only [G, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at this
    rw [← this, ← mul_assoc, ← Complex.exp_add]
    simp
  have h00 : h 0 = T f y := by simp [h, expG_zero]
  have δ : 0 < ‖T f y‖ := norm_pos_iff.2 hy
  have n : ∀ t : ℝ, Real.exp (c.re * t) * ‖T f y‖ ≤ C := fun t => by
    have := hC (y * j (matrixExpGL 1 t))
    rw [show T f (y * j (matrixExpGL 1 t)) = h t from rfl, k, h00, norm_mul, Complex.norm_exp, Complex.re_mul_ofReal] at this
    exact this
  by_contra hr
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  have := n (C / ‖T f y‖ / c.re)
  rw [mul_div_cancel₀ _ hr] at this
  have e2 := Real.add_one_le_exp (C / ‖T f y‖)
  have : (C / ‖T f y‖ + 1) * ‖T f y‖ ≤ C := (mul_le_mul_of_nonneg_right e2 δ.le).trans this
  rw [add_mul, div_mul_cancel₀ _ δ.ne', one_mul] at this
  linarith
theorem lie_T {j : G2 𝕜 →* H} {V : Submodule ℂ (H → ℂ)} {P : Submodule ℂ (G2 𝕜 → ℂ)} {T}
    (hT : IsGKModuleMap j P V T) {f} (hf : f ∈ P) (X : M2 𝕜) : lie j X (T f) = T (LR X f) :=
  funext fun g => ((hT f hf).2.2 X g).deriv
end
section cas
variable {𝕜 : Type} [RCLike 𝕜] {A B : Type}
theorem casimir_eq_sl2_basis (d : M2 𝕜 → (A → ℂ) → A → ℂ) (φ : A → ℂ) : casimir d φ =
    -((1 / 4 : ℂ) • d !![1, 0; 0, -1] (d !![1, 0; 0, -1] φ) + (1 / 2 : ℂ) •
      (d !![0, 1; 0, 0] (d !![0, 0; 1, 0] φ) + d !![0, 0; 1, 0] (d !![0, 1; 0, 0] φ))) :=
  funext fun g => by
    simp only [casimir, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
theorem casimir_T (d' : M2 𝕜 → (A → ℂ) → A → ℂ) (d : M2 𝕜 → (B → ℂ) → B → ℂ) (T : (A → ℂ) →ₗ[ℂ] (B → ℂ))
    (P : Submodule ℂ (A → ℂ)) (h : ∀ f ∈ P, ∀ X, d' X f ∈ P ∧ d X (T f) = T (d' X f)) {f} (hf : f ∈ P) :
    casimir d (T f) = T (casimir d' f) := by
  have a1 := h f hf !![1, 0; 0, -1]
  have a2 := h f hf !![0, 0; 1, 0]
  have a3 := h f hf !![0, 1; 0, 0]
  rw [casimir_eq_sl2_basis, casimir_eq_sl2_basis, a1.2, (h _ a1.1 _).2, a2.2, (h _ a2.1 _).2, a3.2, (h _ a3.1 _).2]
  simp only [map_neg, map_add, map_smul]
theorem casimir_comp_of_intertwines (e : A → B) (d : M2 𝕜 → (A → ℂ) → A → ℂ) (d' : M2 𝕜 → (B → ℂ) → B → ℂ)
    (h : ∀ (ψ : B → ℂ) X, d X (ψ ∘ e) = d' X ψ ∘ e) (ψ : B → ℂ) (g : A) :
    casimir d (ψ ∘ e) g = casimir d' ψ (e g) := by
  simp only [casimir, h, Function.comp_apply]
theorem lie_e {G G' : Type} [Group G] [Group G'] (e : G → G') (hm : ∀ x y, e (x * y) = e x * e y)
    (j : G2 𝕜 →* G) (j' : G2 𝕜 →* G') (h : ∀ x, e (j x) = j' x) (ψ : G' → ℂ) (X : M2 𝕜) :
    lie j X (ψ ∘ e) = lie j' X ψ ∘ e :=
  funext fun g => by simp only [lie, Function.comp_apply, hm, h]
theorem hol_e {G G' : Type} [Group G] [Group G'] (e : G → G') (hm : ∀ x y, e (x * y) = e x * e y)
    (j : G2 ℂ →* G) (j' : G2 ℂ →* G') (h : ∀ x, e (j x) = j' x) (ψ : G' → ℂ) (X : M2 ℂ) :
    lieHol j X (ψ ∘ e) = lieHol j' X ψ ∘ e :=
  funext fun g => by simp only [lieHol, lie_e e hm j j' h, Function.comp_apply]
theorem hol_lin (f : G2 ℂ → ℂ) (X : M2 ℂ) :
    lieHol (MonoidHom.id _) X f = (1 / 2 : ℂ) • LR X f + (-I / 2) • LR (I • X) f := funext fun g => by
  show (lie (.id _) X f g - I * lie (.id _) (I • X) f g) / 2 =
    (1 / 2) * lie (.id _) X f g + (-I / 2) * lie (.id _) (I • X) f g
  ring
end cas
end GT.PrincipalSeriesExponentVanishing
end
end
section
open NumberField Matrix Complex MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace GT.PrincipalSeriesExponentVanishing
open AutomorphicRepresentationsGL hiding IsCusp
open AutomorphicRepresentationsGL.Loc
open AutomorphicRepresentationsGL.CM (RotationGeneratorMatrix rot continuous_of_smoothG₃ exp_cont rightTranslate_mem_span_image)
open GT.RealLieAlgebraWeight (rot_mem rot_per avg)
open SymplecticTransfer (rt)
variable {K : Type} [Field K] [NumberField K]
theorem exR (π : Cusp K (Fin 2)) (w) : ∃ (β : SymplecticTransfer.Blocks 2) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) (T : _),
    (∀ i, Fintype.card (β.B i) = (a i).1.dim) ∧ HasRealParameter (jR w) π.1 (Finset.univ.val.map a) ∧ IsGK (AutomorphicRepresentationsGL.realStandardModule β a ε) ∧
    IsGKModuleMap (jR w) (AutomorphicRepresentationsGL.realStandardModule β a ε) π.1 T ∧ (∀ f ∈ AutomorphicRepresentationsGL.realStandardModule β a ε, T f ∈ π.fin) ∧ ∃ f ∈ AutomorphicRepresentationsGL.realStandardModule β a ε, T f ≠ 0 := by
  obtain ⟨ψ, hψ, h0⟩ := (LocalHarmonicAnalysis.flathAll K 2 π).ne
  obtain ⟨M, m0, m1, m2⟩ := LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors.flR π w
  obtain ⟨φ0, ⟨β, a, ε, hc, ha, -, hm⟩, -⟩ := LocalHarmonicAnalysis.Lr.G.twR LocalHarmonicAnalysis.langlandsUnitaryReal₂ m0
  have gk : IsGK (AutomorphicRepresentationsGL.realStandardModule β a ε) := realStandardModule_eq_span β a ε ▸ isLieKModule_span_standard
  obtain ⟨T, hT, hW, f, hf, hl⟩ := core (jR w) π.1 m1 gk (m2 hψ) h0 hm
  exact ⟨β, a, ε, T, hc, ⟨β, a, ε, hc, ha, rfl, T, hT, f, hf, hl⟩, gk, hT, hW, f, hf, hl⟩
theorem exC (π : Cusp K (Fin 2)) (w) : ∃ (a : Fin 2 → ℤ × ℂ) (T : _), HasComplexParameter (jC w) π.1 (Finset.univ.val.map a) ∧
    IsGK (stdC a) ∧ IsGKModuleMap (jC w) (stdC a) π.1 T ∧ (∀ f ∈ stdC a, T f ∈ π.fin) ∧ ∃ f ∈ stdC a, T f ≠ 0 := by
  obtain ⟨ψ, hψ, h0⟩ := (LocalHarmonicAnalysis.flathAll K 2 π).ne
  obtain ⟨M, m0, m1, m2⟩ := LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors.flC π w
  obtain ⟨φ0, ⟨a, ha, -, hm⟩, -⟩ := LocalHarmonicAnalysis.Lr.G.twC LocalHarmonicAnalysis.langlandsUnitaryComplex₂ m0
  have gk : IsGK (stdC a) := isGK_span_prin
  obtain ⟨T, hT, hW, f, hf, hl⟩ := core (jC w) π.1 m1 gk (m2 hψ) h0 hm
  exact ⟨a, T, ⟨a, ha, rfl, T, hT, f, hf, hl⟩, gk, hT, hW, f, hf, hl⟩
theorem bt {𝕜 : Type} [RCLike 𝕜] (t : ℝ) : (matrixExpGL (1 : M2 𝕜) t).val.BlockTriangular id := fun i j hij => by
  have : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
  rw [exp_val]; simp [this]
theorem cR {e : Fin 2 → ℕ} {u : Fin 2 → ℂ} {f} (h : f ∈ principalSeriesKFinite fun a => chR (e a) (u a)) (t : ℝ) (g) :
    f (matrixExpGL (1 : M2 ℝ) t * g) = exp ((u 0 + u 1) * t) * f g := by
  rw [h.2.2 _ g (bt t), Fin.prod_univ_two]
  congr 1
  have v : ∀ a, (matrixExpGL (1 : M2 ℝ) t).val a a = Real.exp t := fun a => by simp [exp_val]
  have c (k : ℕ) (u : ℂ) : chR k u (Real.exp t) = exp (t * u) := by
    rw [chR, sign_pos (Real.exp_pos t), abs_of_pos (Real.exp_pos t), ComplexLieAlgebraAction.pw]; simp
  have r (u : ℂ) : ((‖Real.exp t‖ : ℝ) : ℂ) ^ u = exp (t * u) := by
    rw [Real.norm_of_nonneg (Real.exp_pos t).le, ComplexLieAlgebraAction.pw]
  simp only [v, c, r, ← Complex.exp_add]
  congr 1
  simp [rhoB]
  ring
theorem cC {a : Fin 2 → ℤ × ℂ} {f} (h : f ∈ principalSeriesKFinite fun i => chC (a i).1 (a i).2) (t : ℝ) (g) :
    f (matrixExpGL (1 : M2 ℂ) t * g) = exp ((2 * ((a 0).2 + (a 1).2)) * t) * f g := by
  rw [h.2.2 _ g (bt t), Fin.prod_univ_two]
  congr 1
  have v : ∀ a, (matrixExpGL (1 : M2 ℂ) t).val a a = exp t := fun a => by simp [exp_val]
  have c (k : ℤ) (u : ℂ) : chC k u (exp t) = exp (t * (2 * u)) := by
    rw [ComplexLieAlgebraAction.chC_exp]; simp
  have r (u : ℂ) : ((‖exp (t : ℂ)‖ : ℝ) : ℂ) ^ u = exp (t * u) := by
    rw [Complex.norm_exp, ofReal_re, ComplexLieAlgebraAction.pw]
  simp only [v, c, r, ← Complex.exp_add]
  congr 1
  simp [rhoB, Complex.finrank_real_complex]
  ring
theorem weightAtPlace {H : Type} [Group H] {j : G2 ℝ →* H} {V : Submodule ℂ (H → ℂ)} {P : Submodule ℂ (G2 ℝ → ℂ)} {T}
    (hP : IsGK P) (hT : IsGKModuleMap j P V T) {f} (hf : f ∈ P) (y : H)
    (hc : Continuous fun θ : ℝ => T f (y * j (rot θ))) (h0 : T f y ≠ 0) :
    ∃ m : ℤ, ∃ w ∈ P, T w ≠ 0 ∧ ∀ (θ : ℝ) g, T w (g * j (rot θ)) = exp (m * θ * I) * T w g := by
  have per : Function.Periodic (fun θ : ℝ => T f (y * j (rot θ))) (2 * Real.pi) := fun θ => by
    simp only [rot_per]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, LocalHarmonicAnalysis.Lr.D.CircleFourierIntegral m (fun θ : ℝ => T f (y * j (rot θ))) ≠ 0 := by
    by_contra hn
    simp only [not_exists, not_not] at hn
    have := LocalHarmonicAnalysis.Lr.D.eq_sum_FI_mul_E hc per ∅ (fun m _ => hn m) 0
    simp [AutomorphicRepresentationsGL.CM.expG_zero] at this
    exact h0 this
  have hp := hP f hf
  have ct := continuous_of_smoothG₃ hp.1
  have cr := exp_cont RotationGeneratorMatrix
  have fd : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k f) '' (UnitaryMaximalCompact ℝ (Fin 2) : Set (G2 ℝ)))) := hp.2.1
  obtain ⟨w, wW, wp, wl⟩ := avg (volume.restrict (Set.Ioc 0 (2 * Real.pi))) _
    (fun θ : ℝ => exp (-(m * θ * I)) • rt (rot θ) f)
    (fun θ => Submodule.smul_mem _ _ (rightTranslate_mem_span_image f (rot_mem θ))) fun x => by
      have : Continuous fun θ : ℝ => exp (-(m * θ * I)) * f (x * rot θ) :=
        Continuous.mul (by fun_prop) (ct.comp (continuous_const.mul cr))
      exact this.integrableOn_Ioc
  have hw : w ∈ P := Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact hp.2.2.1 k hk) wW
  have wp' (y) : w y = ∫ θ in (0 : ℝ)..2 * Real.pi, f (y * rot θ) * exp (-(m * θ * I)) := by
    rw [wp, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact integral_congr_ae (.of_forall fun θ => mul_comm _ _)
  have hr (y) (φ : ℝ) : w (y * rot φ) = exp (m * φ * I) * w y := by
    let G : ℝ → ℂ := fun θ => f (y * rot θ) * exp (-(m * θ * I))
    have per : Function.Periodic G (2 * Real.pi) := fun θ => by
      simp only [G, rot_per]
      congr 1
      have : -((m : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * I) = -(m * θ * I) + ((-m : ℤ) : ℂ) * (2 * Real.pi * I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have e (θ : ℝ) : f (y * rot φ * rot θ) * exp (-(m * θ * I)) = exp (m * φ * I) * G (θ + φ) := by
      simp only [G]
      rw [mul_assoc y, ← expG_add, add_comm φ θ, mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [wp', wp' y]
    simp only [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right (fun θ => G θ) φ]
    congr 1
    have := per.intervalIntegral_add_eq φ 0
    rw [zero_add] at *
    rw [add_comm (2 * Real.pi) φ]
    exact this
  have ne : T w y ≠ 0 := fun z => hm (by
    have l := wl ((LinearMap.proj y) ∘ₗ T)
    have e2 (θ : ℝ) : T (rt (rot θ) f) y = T f (y * j (rot θ)) := congrFun ((hT f hf).2.1 _ (rot_mem θ)) y
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, map_smul, smul_eq_mul, e2] at l
    rw [LocalHarmonicAnalysis.Lr.D.CircleFourierIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le, ← z, l]
    exact integral_congr_ae (.of_forall fun θ => mul_comm _ _))
  refine ⟨m, w, hw, fun z => ne (by rw [z]; rfl), fun θ g => ?_⟩
  have e := congrFun ((hT w hw).2.1 _ (rot_mem θ)) g
  have r : rt (rot θ) w = exp (m * θ * I) • w := funext fun x => hr x θ
  rw [r, map_smul] at e
  exact e.symm
end GT.PrincipalSeriesExponentVanishing
end
end
section
open NumberField Matrix MeasureTheory Complex
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace GT.HeckeCosetMatrices
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.Lr.D (CircleFourierIntegral eq_sum_FI_mul_E FI_comp_add_right)
open AutomorphicRepresentationsGL.CM (rot RotationGeneratorMatrix exp_cont expG_add expG_zero std_le rightTranslate_mem_span_image)
open RealLieAlgebraWeight (rot_mem rot_per casimir_eq_smul_of_mem_prin avg)
theorem core' {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] (j : G2 𝕜 →* H) (V : Submodule ℂ (H → ℂ)) {W : Set (H → ℂ)}
    {M P : Submodule ℂ (G2 𝕜 → ℂ)} (hM : IsIrreducibleAdmissibleLieKModule M) (hP : IsGK P) {ψ : H → ℂ}
    (hψ : ψ ∈ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap j M V T ∧ (∀ f ∈ M, T f ∈ W) ∧ φ ∈ M.map T})
    (h0 : ψ ≠ 0) (hm : Maps (MonoidHom.id _) P M) : ∃ T, IsGKModuleMap j P V T ∧ (∀ f ∈ P, T f ∈ W) ∧ ∃ f ∈ P, T f ≠ 0 := by
  have h1 : ∃ T₀, IsGKModuleMap j M V T₀ ∧ (∀ f ∈ M, T₀ f ∈ W) ∧ ∃ f₀ ∈ M, T₀ f₀ ≠ 0 := by
    by_contra hc
    refine h0 ((Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ hψ))
    rintro _ ⟨T, a, b, y, hy, rfl⟩
    exact by_contra fun z => hc ⟨T, a, b, y, hy, z⟩
  obtain ⟨T₀, hT, hW, f₀, hf₀, hl⟩ := h1
  obtain ⟨S, hS, f₁, hf₁, hne⟩ := hm
  have hd : ∀ f ∈ P, ∀ X, lieDerivativeAlong (MonoidHom.id _) X (S f) = S (lieDerivativeAlong (MonoidHom.id _) X f) :=
    fun f hf X => funext fun g => ((hS f hf).2.2 X g).deriv
  have hQ : IsGK (P.map S) := by
    rintro _ ⟨f, hf, rfl⟩
    have h := hM.1 (S f) (hS f hf).1
    exact ⟨h.1, h.2.1, fun k hk => ⟨rt k f, (hP f hf).2.2.1 k hk, (hS f hf).2.1 k hk⟩,
      fun X => ⟨_, (hP f hf).2.2.2 X, (hd f hf X).symm⟩⟩
  have hQM : P.map S ≤ M := Submodule.map_le_iff_le_comap.2 fun f hf => (hS f hf).1
  rcases hM.2.2.1 _ hQM hQ with h | h
  · exact absurd ((Submodule.mem_bot ℂ).1 (h ▸ Submodule.mem_map_of_mem hf₁)) hne
  obtain ⟨f₂, hf₂, rfl⟩ := h.symm ▸ hf₀
  refine ⟨T₀ ∘ₗ S, fun f hf => ⟨(hT _ (hS f hf).1).1, fun k hk => ?_, fun X g => ?_⟩, fun f hf => hW _ (hS f hf).1, f₂, hf₂, hl⟩
  · rw [LinearMap.comp_apply, (hS f hf).2.1 k hk]
    exact (hT _ (hS f hf).1).2.1 k hk
  · have h2 := (hT _ (hS f hf).1).2.2 X g
    rw [hd f hf X] at h2
    exact h2
theorem casimir_T {𝕜 H : Type} [RCLike 𝕜] {P : Submodule ℂ (G2 𝕜 → ℂ)} {T : (G2 𝕜 → ℂ) →ₗ[ℂ] (H → ℂ)}
    {d : M2 𝕜 → (G2 𝕜 → ℂ) → G2 𝕜 → ℂ} {d' : M2 𝕜 → (H → ℂ) → H → ℂ} (hd : ∀ X, ∀ f ∈ P, d X f ∈ P)
    (h : ∀ X, ∀ f ∈ P, d' X (T f) = T (d X f)) {f : G2 𝕜 → ℂ} (hf : f ∈ P) {lam : ℂ} (he : casimir d f = lam • f)
    (g : H) : casimir d' (T f) g = lam * T f g := by
  have e : casimir d f = -((1 / 4 : ℂ) • d !![1, 0; 0, -1] (d !![1, 0; 0, -1] f) +
      (1 / 2 : ℂ) • (d !![0, 1; 0, 0] (d !![0, 0; 1, 0] f) + d !![0, 0; 1, 0] (d !![0, 1; 0, 0] f))) := by
    funext x
    simp only [casimir, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 := congrFun (congrArg T (e.symm.trans he)) g
  simp only [map_neg, map_add, map_smul, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
  simp only [casimir, h _ _ hf, h _ _ (hd _ _ hf)]
  linear_combination h2
theorem lie_T {𝕜 H : Type} [RCLike 𝕜] [Group H] {j : G2 𝕜 →* H} {P : Submodule ℂ (G2 𝕜 → ℂ)} {V : Submodule ℂ (H → ℂ)}
    {T : (G2 𝕜 → ℂ) →ₗ[ℂ] (H → ℂ)} (hT : IsGKModuleMap j P V T) (X : M2 𝕜) {f : G2 𝕜 → ℂ} (hf : f ∈ P) :
    lie j X (T f) = T (LR X f) := funext fun g => ((hT f hf).2.2 X g).deriv
theorem casimir_scalar_on_stdR (β : SymplecticTransfer.Blocks 2) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) :
    ∃ μ : ℂ, ∀ f ∈ AutomorphicRepresentationsGL.realStandardModule β a ε, casimir LR f = μ • f := by
  have : ∀ i, ∃ (e : ℕ) (u : ℂ), realInducingCharacter β a ε i = chR e u := fun i => by
    rcases hh : a (β.blk i) with ⟨c | c, x⟩
    · exact ⟨c.1.toNat, x + c.2 * I, by simp only [realInducingCharacter, hh]⟩
    · by_cases hb : ∃ b, i < b ∧ β.blk b = β.blk i
      · exact ⟨(c.1 : ℕ) + 1 + ε (β.blk i), x + c.2 * I + ((c.1 : ℕ) : ℂ) / 2, by simp only [realInducingCharacter, hh, if_pos hb]⟩
      · exact ⟨ε (β.blk i), x + c.2 * I - ((c.1 : ℕ) : ℂ) / 2, by simp only [realInducingCharacter, hh, if_neg hb]⟩
  choose e u h using this
  have ch : realInducingCharacter β a ε = fun i => chR (e i) (u i) := funext h
  refine ⟨1 / 4 - ((u 0 - u 1) / 2) ^ 2, fun f hf => ?_⟩
  have le := std_le β a ε hf
  rw [ch] at le
  exact casimir_eq_smul_of_mem_prin le
theorem wt_ex {H : Type} [Group H] (j : G2 ℝ →* H) {P : Submodule ℂ (G2 ℝ → ℂ)} {V : Submodule ℂ (H → ℂ)}
    {T : (G2 ℝ → ℂ) →ₗ[ℂ] (H → ℂ)} (hP : IsGK P) (hT : IsGKModuleMap j P V T) {f : G2 ℝ → ℂ} (hf : f ∈ P) (h0 : T f ≠ 0)
    (sm : SmoothAt j (T f)) :
    ∃ f' ∈ P, T f' ≠ 0 ∧ ∃ m : ℤ, ∀ (θ : ℝ) g, T f' (g * j (rot θ)) = exp (m * θ * I) * T f' g := by
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 h0
  have hc : Continuous fun θ : ℝ => T f (g₀ * j (rot θ)) := by
    obtain ⟨Φ, hΦ, e⟩ := sm g₀
    have : (fun θ : ℝ => T f (g₀ * j (rot θ))) = fun θ => Φ (rot θ).val := funext fun θ => e _
    rw [this]
    have c : Continuous fun θ : ℝ => (rot θ).val := Units.continuous_val.comp (exp_cont RotationGeneratorMatrix)
    exact hΦ.continuousOn.comp_continuous c fun θ => (Matrix.isUnits_det_units (rot θ)).ne_zero
  have hp : Function.Periodic (fun θ : ℝ => T f (g₀ * j (rot θ))) (2 * Real.pi) := fun θ => by
    simp only [rot_per]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, CircleFourierIntegral m (fun θ : ℝ => T f (g₀ * j (rot θ))) ≠ 0 := by
    by_contra hz
    push Not at hz
    have := eq_sum_FI_mul_E hc hp ∅ (fun m _ => hz m) 0
    simp only [Finset.sum_empty] at this
    rw [show rot 0 = 1 from expG_zero RotationGeneratorMatrix, map_one, mul_one] at this
    exact hg₀ (by simpa using this)
  have cf : Continuous f := AutomorphicRepresentationsGL.CM.continuous_of_smoothG₃ (hP f hf).1
  have fd : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k f) '' (UnitaryMaximalCompact ℝ (Fin 2) : Set (G2 ℝ)))) := (hP f hf).2.1
  have ci : ∀ x, Continuous fun θ : ℝ => f (x * rot θ) := fun x => cf.comp (continuous_const.mul (exp_cont RotationGeneratorMatrix))
  obtain ⟨w, hw, wp, wl⟩ := avg (volume.restrict (Set.Ioc 0 (2 * Real.pi))) _
    (fun θ : ℝ => exp (-(m * θ * I)) • rt (rot θ) f) (fun θ => Submodule.smul_mem _ _ (rightTranslate_mem_span_image f (rot_mem θ))) fun x => by
      show Integrable (fun θ : ℝ => exp (-(m * θ * I)) * f (x * rot θ)) _
      exact Continuous.integrableOn_Ioc ((by fun_prop : Continuous fun θ : ℝ => exp (-(m * θ * I))).mul (ci x))
  have wx : ∀ x, w x = CircleFourierIntegral m fun θ : ℝ => f (x * rot θ) := fun x => by
    rw [wp, CircleFourierIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact integral_congr_ae (ae_of_all _ fun θ => mul_comm _ _)
  have wP : w ∈ P := by
    refine (Submodule.span_le.2 ?_ : _ ≤ P) hw
    rintro _ ⟨k, hk, rfl⟩
    exact (hP f hf).2.2.1 k hk
  have hwl : T w g₀ = CircleFourierIntegral m fun θ : ℝ => T f (g₀ * j (rot θ)) := by
    have := wl ((LinearMap.proj g₀) ∘ₗ T)
    simp only [LinearMap.comp_apply, LinearMap.proj_apply] at this
    rw [this, CircleFourierIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    show T (exp (-(m * θ * I)) • rt (rot θ) f) g₀ = _
    rw [map_smul, (hT f hf).2.1 _ (rot_mem θ)]
    exact mul_comm _ _
  refine ⟨w, wP, fun e => hm (by rw [← hwl, e]; rfl), m, fun α g => ?_⟩
  have e1 : rt (rot α) w = exp (m * α * I) • w := funext fun x => by
    have hpx : Function.Periodic (fun θ : ℝ => f (x * rot θ)) (2 * Real.pi) := fun θ => by simp only [rot_per]
    show w (x * rot α) = exp (m * α * I) * w x
    rw [wx, wx, ← LocalHarmonicAnalysis.Lr.D.E, ← FI_comp_add_right hpx m α]
    refine congrArg _ (funext fun θ => ?_)
    show f (x * rot α * rot θ) = f (x * rot (θ + α))
    rw [add_comm, show rot (α + θ) = rot α * rot θ from expG_add RotationGeneratorMatrix α θ, mul_assoc]
  have h3 := (hT w wP).2.1 _ (rot_mem α)
  rw [e1, map_smul] at h3
  exact (congrFun h3 g).symm
end GT.HeckeCosetMatrices
end
end
