import Gln.ArtinConjecture.GaloisFields.Analysis.RayForm.EquivarianceReduction
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGalois.RayForm
open ArtinGalois.Z
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma sum_mv (X : Setup K N) (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (g : GL (Fin N) K)
    {x y : X.H} (hx : x ∈ X.cone) (hy : y ∈ X.cone) (W : X.ι → X.H × X.H) (v' w : X.δ → ℂ) (l : GL (Fin N) K) :
    φ (a⁻¹ * iK K N (l * g⁻¹) * (iK K N g * a')).val *
      cexp (-∑ σ : X.Φ, (X.u x (X.act g y) (l * g⁻¹) σ * (l * g⁻¹).val.map σ.1).trace) *
      (Matrix.of fun i j : X.ι => X.du x (X.act g y) (l * g⁻¹) ((W i).1, X.act g (W i).2) j.1 j.2.1 j.2.2).det *
      (v' ⬝ᵥ X.Q x (X.act g y) (l * g⁻¹) *ᵥ w) =
    φ (a⁻¹ * iK K N l * a').val * cexp (-∑ σ : X.Φ, (X.u x y l σ * l.val.map σ.1).trace) *
      (Matrix.of fun i j : X.ι => X.du x y l (W i) j.1 j.2.1 j.2.2).det *
      (v' ⬝ᵥ X.Q x y l *ᵥ (X.tensorRepMatrix (fun σ => (g⁻¹).val.map σ) *ᵥ w)) := by
  have hφ' : φ (a⁻¹ * iK K N (l * g⁻¹) * (iK K N g * a')).val = φ (a⁻¹ * iK K N l * a').val := by
    have e : a⁻¹ * iK K N (l * g⁻¹) * (iK K N g * a') = a⁻¹ * iK K N l * a' := by
      simp only [map_mul, map_inv]; group
    rw [e]
  have htr : ∀ σ : X.Φ, (X.u x (X.act g y) (l * g⁻¹) σ * (l * g⁻¹).val.map σ.1).trace =
      (X.u x y l σ * l.val.map σ.1).trace := fun σ => by
    rw [ArtinGaloisProofs.ThetaIntegralHolomorphy.u_mv2, ArtinGaloisProofs.ThetaIntegralHolomorphy.map_mul', show g.val.map σ.1 * X.u x y l σ * (l.val.map σ.1 * (g⁻¹).val.map σ.1) =
      (g.val.map σ.1 * (X.u x y l σ * l.val.map σ.1)) * (g⁻¹).val.map σ.1 by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ArtinGaloisProofs.ThetaIntegralHolomorphy.map_inv_mul_map_eq_one₂, Matrix.one_mul]
  have hdet := ArtinGaloisProofs.ThetaIntegralHolomorphy.det_left X (fun i σ => X.du x y l (W i) σ) (fun σ => g.val.map σ.1)
  have hps : (∏ σ : X.Φ, (g.val.map σ.1).det ^ N) * ∏ σ : X.Φ, (g.val.map σ.1).det ^ (-(N : ℤ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun σ _ => ?_
    rw [_root_.zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ (ArtinGaloisProofs.ThetaIntegralHolomorphy.det_map_ne g σ.1))]
  simp only [hφ', htr, ArtinGaloisProofs.ThetaIntegralHolomorphy.du_act_right, hdet, ArtinGaloisProofs.ThetaIntegralHolomorphy.Q_mv2 X hx hy]
  rw [Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, smul_eq_mul]
  linear_combination (φ (a⁻¹ * iK K N l * a').val * cexp (-∑ σ : X.Φ, (X.u x y l σ * l.val.map σ.1).trace) *
    (Matrix.of fun i j : X.ι => X.du x y l (W i) j.1 j.2.1 j.2.2).det *
    (v' ⬝ᵥ X.Q x y l *ᵥ (X.tensorRepMatrix (fun σ => (g⁻¹).val.map σ) *ᵥ w))) * hps

lemma kerI_mv (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (φ : Setup.Test (K := K) (N := N))
    (a a' : FiniteAdelicGeneralLinear₂ K N) (g : GL (Fin N) K) (e' : Fin X.q → X.H) {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone)
    (u : Fin X.q' → X.H) (v' w : X.δ → ℂ) {r : ℝ} (hr : 0 < r) :
    rayIntegrand X b φ a (iK K N g * a') e' x (X.act g x') (fun j => X.act g (u j)) v' w r =
      rayIntegrand X b φ a a' e' x x' u v' (X.tensorRepMatrix (fun σ => (g⁻¹).val.map σ) *ᵥ w) r := by
  have hy : r • x' ∈ X.cone := ArtinGaloisProofs.ThetaIntegralHolomorphy.smul_cone X hr hx'
  have ey : r • X.act g x' = X.act g (r • x') := ((ArtinGaloisProofs.ThetaIntegralHolomorphy.actLinearMap₃ X g).map_smul r x').symm
  have ew : ∀ i, Sum.elim (fun j => (e' j, (0 : X.H))) (Sum.elim (fun j => ((0 : X.H), r • X.act g (u j)))
      fun _ => ((0 : X.H), X.act g x')) (b i) =
      ((Sum.elim (fun j => (e' j, (0 : X.H))) (Sum.elim (fun j => ((0 : X.H), r • u j)) fun _ => ((0 : X.H), x'))
        (b i)).1, X.act g (Sum.elim (fun j => (e' j, (0 : X.H))) (Sum.elim (fun j => ((0 : X.H), r • u j))
        fun _ => ((0 : X.H), x')) (b i)).2) := by
    intro i
    rcases b i with j | j | _
    · simp only [Sum.elim_inl]
      rw [show X.act g 0 = 0 from (ArtinGaloisProofs.ThetaIntegralHolomorphy.actLinearMap₃ X g).map_zero]
    · simp only [Sum.elim_inr, Sum.elim_inl]
      rw [show X.act g (r • u j) = r • X.act g (u j) from (ArtinGaloisProofs.ThetaIntegralHolomorphy.actLinearMap₃ X g).map_smul r (u j)]
    · simp only [Sum.elim_inr]
  unfold rayIntegrand
  rw [← (Equiv.mulRight g⁻¹).tsum_eq]
  refine tsum_congr fun l => ?_
  simp only [Equiv.coe_mulRight]
  rw [ey]
  simp only [ew]
  exact sum_mv X φ a a' g hx hy _ v' w l

theorem beEqvG : RayFormEquivariant := by
  intro h1a h1b h2 hP K _ _ N X b φ z' β hφ hz' hs hv g x hx a v
  refine vec_ext X _ _ fun w => ?_
  have et : ∀ (A : Matrix X.δ X.δ ℂ) (p q : X.δ → ℂ), (A *ᵥ p) ⬝ᵥ q = p ⬝ᵥ (Aᵀ *ᵥ q) := by
    intro A p q
    rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [hv _ (ArtinGaloisProofs.StabilizerFiniteness.act_cone X g hx), et, hv x hx]
  have eρ : (X.ρ true g)ᵀ = X.tensorRepMatrix (fun σ => (g⁻¹).val.map σ) := by
    simp only [Setup.ρ, if_true, Matrix.transpose_transpose]
  rw [eρ, rayForm_eq, rayForm_eq]
  refine Finsupp.sum_congr fun c' hc' => ?_
  refine setIntegral_congr_fun (simp_compact _).measurableSet fun t ht => ?_
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr =>
    kerI_mv X b φ c'.1 a g _ (pt_mem X _ (hz'.1 c' hc') t ht) hx _ _ _ hr

theorem beEqv : RayFormEquivariantBasic := beEqv_of beEqvG

end ArtinGalois.RayForm
