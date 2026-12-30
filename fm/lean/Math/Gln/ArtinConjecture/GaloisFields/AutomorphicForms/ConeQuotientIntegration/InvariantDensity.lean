import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ActionAndMeasure
import Mathlib.LinearAlgebra.Determinant
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z
open scoped ComplexOrder Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.z6quo
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

abbrev DensitySlots : Type := Unit ⊕ Fin X.q' ⊕ Fin X.q

theorem dlog_add (x v w : X.H) : X.dlog x (v + w) = X.dlog x v + X.dlog x w := by
  simp [Setup.dlog, hermitianMatrix_add₆, Matrix.mul_add, Finset.sum_add_distrib]

theorem dlog_smul (x : X.H) (r : ℝ) (v : X.H) : X.dlog x (r • v) = r • X.dlog x v := by
  simp [Setup.dlog, hermitianMatrix_smul₅, Finset.mul_sum, Complex.real_smul]

def M (x : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    MultilinearMap ℝ (fun _ : DensitySlots X => X.H) ℂ where
  toFun v := X.dlog x (v (.inl ())) * (α (fun i => v (.inr (.inl i))) ⬝ᵥ β fun i => v (.inr (.inr i)))
  map_update_add' {inst} m i a b := by
    cases Subsingleton.elim inst (Classical.decEq _)
    rcases i with ⟨⟩ | i | i
    · simp [dlog_add, add_mul]
    · have e : ∀ c, (fun j : Fin X.q' => Function.update m (.inr (.inl i)) c (.inr (.inl j))) =
          Function.update (fun j => m (.inr (.inl j))) i c :=
        fun c => Function.update_comp_eq_of_injective m (Sum.inr_injective.comp Sum.inl_injective) i c
      simp [e, α.map_update_add, add_dotProduct, mul_add]
    · have e : ∀ c, (fun j : Fin X.q => Function.update m (.inr (.inr i)) c (.inr (.inr j))) =
          Function.update (fun j => m (.inr (.inr j))) i c :=
        fun c => Function.update_comp_eq_of_injective m (Sum.inr_injective.comp Sum.inr_injective) i c
      simp [e, β.map_update_add, dotProduct_add, mul_add]
  map_update_smul' {inst} m i r a := by
    cases Subsingleton.elim inst (Classical.decEq _)
    rcases i with ⟨⟩ | i | i
    · simp [dlog_smul]; ring
    · have e : ∀ c, (fun j : Fin X.q' => Function.update m (.inr (.inl i)) c (.inr (.inl j))) =
          Function.update (fun j => m (.inr (.inl j))) i c :=
        fun c => Function.update_comp_eq_of_injective m (Sum.inr_injective.comp Sum.inl_injective) i c
      simp [e, α.map_update_smul, smul_dotProduct]; ring
    · have e : ∀ c, (fun j : Fin X.q => Function.update m (.inr (.inr i)) c (.inr (.inr j))) =
          Function.update (fun j => m (.inr (.inr j))) i c :=
        fun c => Function.update_comp_eq_of_injective m (Sum.inr_injective.comp Sum.inr_injective) i c
      simp [e, β.map_update_smul, dotProduct_smul]; ring

def entryCoordinatesEquiv : X.H ≃ₗ[ℝ] (X.ι → ℝ) where
  toFun x i := x i.1 i.2.1 i.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f σ a b := f (σ, a, b)
  left_inv _ := rfl
  right_inv _ := rfl

def bS : Module.Basis (DensitySlots X) ℝ X.H := (Module.Basis.ofEquivFun (entryCoordinatesEquiv X)).reindex X.b₀.symm

theorem bS_apply_eq_e (s : DensitySlots X) : bS X s = X.e (X.b₀ s) := by
  apply (entryCoordinatesEquiv X).injective
  funext i
  obtain ⟨a, b, c⟩ := i
  simp [bS, entryCoordinatesEquiv, Setup.e, Pi.single_apply]

theorem top_alt (x : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    X.top x α β = ((X.q'.factorial * X.q.factorial : ℕ) : ℂ)⁻¹ *
      MultilinearMap.alternatization (M X x α β) (bS X) := by
  rw [MultilinearMap.alternatization_apply, Setup.top]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [MultilinearMap.domDomCongr_apply, M, MultilinearMap.coe_mk, bS_apply_eq_e, Units.smul_def, zsmul_eq_mul]
  ring

theorem top_change (L : X.H →ₗ[ℝ] X.H) (x x' : X.H) (α α' : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β β' : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (hd : ∀ v, X.dlog x' (L v) = X.dlog x v)
    (hp : ∀ v w, α' (fun i => L (v i)) ⬝ᵥ β' (fun i => L (w i)) = α v ⬝ᵥ β w) :
    ((LinearMap.det L : ℝ) : ℂ) * X.top x' α' β' = X.top x α β := by
  rw [top_alt, top_alt, mul_left_comm]
  congr 1
  set f := MultilinearMap.alternatization (M X x' α' β')
  have h1 : f (L ∘ bS X) = MultilinearMap.alternatization (M X x α β) (bS X) := by
    simp only [f, MultilinearMap.alternatization_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    congr 1
    simp only [MultilinearMap.domDomCongr_apply, M, MultilinearMap.coe_mk, Function.comp, hd, hp]
  have h2 : ∀ g : X.H [⋀^DensitySlots X]→ₗ[ℝ] ℝ, g (L ∘ bS X) = LinearMap.det L * g (bS X) := fun g => by
    conv_lhs => rw [g.eq_smul_basis_det (bS X)]
    rw [AlternatingMap.smul_apply, Module.Basis.det_comp, Module.Basis.det_self, mul_one, smul_eq_mul, mul_comm]
  rw [← h1]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    exact (h2 (Complex.reLm.compAlternatingMap f)).symm
  · rw [Complex.im_ofReal_mul]
    exact (h2 (Complex.imLm.compAlternatingMap f)).symm

theorem ten_inv_mul_ten (g : GL (Fin N) K) :
    (X.tensorRepMatrix fun σ => g⁻¹.val.map σ) * (X.tensorRepMatrix fun σ => g.val.map σ) = 1 := by
  ext a c
  have hd : ∀ (h : GL (Fin N) K) (σ : K →+* ℂ), (h.val.map σ).det ≠ 0 := fun h σ =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (map_unit h σ)).ne_zero
  simp only [Matrix.mul_apply, Setup.tensorRepMatrix, Matrix.of_apply, dif_pos (hd _ _), ← Finset.prod_mul_distrib]
  refine (Fintype.prod_sum fun σ k => X.ξ σ (GeneralLinearGroup.mkOfDetNeZero _ (hd g⁻¹ σ)) (a σ) k *
    X.ξ σ (GeneralLinearGroup.mkOfDetNeZero _ (hd g σ)) k (c σ)).symm.trans ?_
  have e : ∀ σ : K →+* ℂ, ∀ i j, ∑ k, X.ξ σ (GeneralLinearGroup.mkOfDetNeZero _ (hd g⁻¹ σ)) i k *
      X.ξ σ (GeneralLinearGroup.mkOfDetNeZero _ (hd g σ)) k j = (1 : Matrix _ _ ℂ) i j := fun σ i j => by
    rw [← Matrix.mul_apply, ← map_mul]
    have : GeneralLinearGroup.mkOfDetNeZero _ (hd g⁻¹ σ) * GeneralLinearGroup.mkOfDetNeZero _ (hd g σ) = 1 := by
      apply Units.ext
      show σ.mapMatrix g⁻¹.val * σ.mapMatrix g.val = 1
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    rw [this, map_one]
  simp only [e, Matrix.one_apply]
  by_cases h : a = c
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨σ, hσ⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (if_neg hσ)

theorem rho_dot (g : GL (Fin N) K) (a b : X.δ → ℂ) : (X.ρ true g *ᵥ a) ⬝ᵥ (X.ρ false g *ᵥ b) = a ⬝ᵥ b := by
  simp only [Setup.ρ, Bool.false_eq_true, if_false, if_true]
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ten_inv_mul_ten, Matrix.vecMul_one]

theorem dlog_act (g : GL (Fin N) K) (x v : X.H) : X.dlog (X.act g x) (X.act g v) = X.dlog x v := by
  refine Finset.sum_congr rfl fun σ _ => ?_
  have u := map_unit g σ.1
  have u' : IsUnit (g.val.map σ.1)ᴴ.det := by
    rw [det_conjTranspose]; exact ((Matrix.isUnit_iff_isUnit_det _).1 u).star
  rw [hermitianMatrix_act₄, hermitianMatrix_act₄, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv _ u', Matrix.mul_one, ← Matrix.mul_assoc (g.val.map σ.1)⁻¹,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 u), Matrix.one_mul]

def G (A : X.ValuedDifferentialForm X.q') (B : X.ValuedDifferentialForm X.q) (z : X.Z) : ℂ := X.top z.1 (A z.1 z.2.out) (B z.1 z.2.out)

theorem G_T {A : X.ValuedDifferentialForm X.q'} {B : X.ValuedDifferentialForm X.q} (hA : X.Eqv true A) (hB : X.Eqv false B) (g : GL (Fin N) K) {z : X.Z}
    (hz : z.1 ∈ X.cone) : (cc g : ℂ) * G X A B (T X g z) = G X A B z := by
  obtain ⟨u, hu, e⟩ := out_smul X (iK K N g) z.2
  have hx := act_cone X g hz
  show (cc g : ℂ) * X.top (X.act g z.1) (A (X.act g z.1) (iK K N g • z.2).out) (B (X.act g z.1) (iK K N g • z.2).out) = _
  rw [e, hA.lev u hu _ hx, hB.lev u hu _ hx, ← det_coneActionLinear X]
  refine top_change X (coneActionLinear₂ X g) _ _ _ _ _ _ (dlog_act X g z.1) fun v w => ?_
  simp only [coneActionLinear_apply]
  rw [hA.eqv g _ hz, hB.eqv g _ hz, rho_dot]

theorem cont_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : E → E [⋀^Fin n]→L[ℝ] F} {s : Set E} (hf : ContinuousOn f s) (v : Fin n → E) :
    ContinuousOn (fun x => f x v) s :=
  (ContinuousAlternatingMap.apply ℝ E F v).continuous.comp_continuousOn hf

theorem G_cont {A : X.ValuedDifferentialForm X.q'} {B : X.ValuedDifferentialForm X.q} (hA : X.Eqv true A) (hB : X.Eqv false B) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    ContinuousOn (fun x => G X A B (x, q)) X.cone := by
  unfold G Setup.top
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun τ _ => ?_)
  refine (continuousOn_const.mul ?_).mul ?_
  · refine continuousOn_finsetSum _ fun σ _ x hx => ContinuousAt.continuousWithinAt ?_
    have hc : Continuous fun y : X.H => hm (y σ) := continuous_hermitianMatrix₂.comp (continuous_apply σ)
    have hi : ContinuousAt (fun y : X.H => (hm (y σ))⁻¹) x := by
      refine ContinuousAt.comp (g := fun M : Matrix (Fin N) (Fin N) ℂ => M⁻¹) ?_ hc.continuousAt
      refine continuousAt_matrix_inv _ ?_
      rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ (hx σ).det_pos.ne'
    exact (continuous_id.matrix_trace.continuousAt).comp (hi.mul continuousAt_const)
  · refine continuousOn_finsetSum _ fun d _ => ContinuousOn.mul ?_ ?_
    · exact (continuous_apply d).comp_continuousOn (cont_apply (hA.smooth q.out).continuousOn _)
    · exact (continuous_apply d).comp_continuousOn (cont_apply (hB.smooth q.out).continuousOn _)

theorem G_meas {A : X.ValuedDifferentialForm X.q'} {B : X.ValuedDifferentialForm X.q} (hA : X.Eqv true A) (hB : X.Eqv false B) :
    Measurable ((coneCylinder X).indicator (G X A B)) := by
  refine measurable_from_prod_countable_left fun q => ?_
  have e : (fun x => (coneCylinder X).indicator (G X A B) (x, q)) = X.cone.piecewise (fun x => G X A B (x, q)) 0 := by
    funext x; simp only [coneCylinder, Set.indicator, Set.piecewise, Set.mem_ofPred_eq]; rfl
  rw [e]
  exact (G_cont X hA hB q).measurable_piecewise continuousOn_const (cone_meas X)

end ArtinGaloisProofs.z6quo
