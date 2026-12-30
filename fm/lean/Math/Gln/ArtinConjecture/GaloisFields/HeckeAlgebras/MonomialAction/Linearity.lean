import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MonomialAction.Convolution
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialActionDictionary
open ArtinGalois.Fam ArtinGalois.BlockPermutationLemmas MvPolynomial

variable {P : Type} {b : ℕ} {R : Type} [CommRing R]

theorem reorder4 {M α β γ δ : Type} [AddCommMonoid M] (s : Finset α) (t : Finset β) (u : Finset γ) (v : Finset δ)
    (g : α → β → γ → δ → M) :
    ∑ x ∈ s, ∑ σ ∈ t, ∑ e ∈ u, ∑ τ ∈ v, g x σ e τ = ∑ e ∈ u, ∑ τ ∈ v, ∑ σ ∈ t, ∑ x ∈ s, g x σ e τ := by
  calc _ = ∑ x ∈ s, ∑ e ∈ u, ∑ τ ∈ v, ∑ σ ∈ t, g x σ e τ :=
        Finset.sum_congr rfl fun x _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun τ _ => Finset.sum_comm

theorem nn_of_box [Fintype P] {D : ℤ} {e : P → Fin (2 * b + 1) → ℤ} (h : e ∈ exponentBoxFinset D) : NN e :=
  fun w a => ((mem_exponentBoxFinset D e).1 h w a).1

theorem act_conv [Fintype P] {T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))} (hT : IsTr T) {φ ψ : MWt P b → R}
    (hbψ : BiInv ψ) {D1 D2 : ℤ} (h1 : Sup φ D1) (h2 : Sup ψ D2) {y : MvPolynomial (P × Fin (2 * b + 1)) R}
    (hy : IsBlockWeylInvariant y) : affineWeylPolynomialAction T (affineWeylConvolution T φ ψ) y = affineWeylPolynomialAction T φ (affineWeylPolynomialAction T ψ y) := by
  calc affineWeylPolynomialAction T (affineWeylConvolution T φ ψ) y
      = ∑ x ∈ exponentBoxFinset (D1 + D2), ∑ σ ∈ T, ∑ e ∈ exponentBoxFinset D1, ∑ τ ∈ T,
          (φ (affineWeylElementOf e τ) * ψ (affineWeylElementOf (fx x e τ) (τ⁻¹ * σ))) • opL x σ y := by
        rw [act_box T (conv_sup T h1 h2)]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [conv_box' T ψ h1, Finset.sum_smul]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_smul
    _ = ∑ e ∈ exponentBoxFinset D1, ∑ τ ∈ T, ∑ σ ∈ T, ∑ x ∈ exponentBoxFinset (D1 + D2),
          (φ (affineWeylElementOf e τ) * ψ (affineWeylElementOf (fx x e τ) (τ⁻¹ * σ))) • opL x σ y :=
        reorder4 _ _ _ _ (fun x σ e τ => (φ (affineWeylElementOf e τ) * ψ (affineWeylElementOf (fx x e τ) (τ⁻¹ * σ))) • opL x σ y)
    _ = ∑ e ∈ exponentBoxFinset D1, ∑ τ ∈ T, ∑ σ ∈ T, ∑ e' ∈ exponentBoxFinset D2,
          (φ (affineWeylElementOf e τ) * ψ (affineWeylElementOf e' (τ⁻¹ * σ))) • opL (e + pe e' τ) σ y := by
        refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
        exact shift_sum h2 ((mem_exponentBoxFinset _ _).1 he) _ τ _ σ y
    _ = ∑ e ∈ exponentBoxFinset D1, ∑ τ ∈ T, ∑ e' ∈ exponentBoxFinset D2, ∑ σ ∈ T,
          (φ (affineWeylElementOf e τ) * ψ (affineWeylElementOf e' (τ⁻¹ * σ))) • opL (e + pe e' τ) σ y :=
        Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun τ _ => Finset.sum_comm
    _ = ∑ e ∈ exponentBoxFinset D1, ∑ τ ∈ T, ∑ e' ∈ exponentBoxFinset D2, ∑ τ' ∈ T,
          (φ (affineWeylElementOf e τ) * ψ (affineWeylElementOf e' τ')) • opL (e + pe e' τ) (τ * τ') y := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun e' _ => ?_
        rw [← tr_sum hT (fun π => (φ (affineWeylElementOf e τ) * ψ (affineWeylElementOf e' (τ⁻¹ * π))) • opL (e + pe e' τ) π y) ?_ τ]
        · simp only [inv_mul_cancel_left]
        intro π u hu
        have := hbψ e' (τ⁻¹ * π) 1 u (ProductParabolicWeylGroup P b).one_mem hu
        rw [permuteExponent_one, one_mul] at this
        simp only [← mul_assoc]
        rw [this, monomialOperator_mul_right_of_invariant hy _ _ _ hu]
    _ = affineWeylPolynomialAction T φ (affineWeylPolynomialAction T ψ y) := by
        rw [act_box T h1, act_box T h2]
        refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun τ _ => ?_
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun e' he' => ?_
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun τ' _ => ?_
        rw [map_smul, smul_smul, monomialOperator_comp (nn_of_box he) (nn_of_box he')]

theorem biInvariant_affineWeylConvolution [Fintype P] {T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))} (hT : IsTr T) {φ ψ : MWt P b → R}
    (hbφ : BiInv φ) (hbψ : BiInv ψ) {D1 : ℤ} (h1 : Sup φ D1) : BiInv (affineWeylConvolution T φ ψ) := by
  intro x σ v v' hv hv'
  rw [conv_box' T ψ h1, conv_box' T ψ h1]
  calc ∑ e ∈ exponentBoxFinset D1, ∑ τ ∈ T, φ (affineWeylElementOf e τ) * ψ (affineWeylElementOf (fx (pe x v) e τ) (τ⁻¹ * (v * σ * v')))
      = ∑ e ∈ exponentBoxFinset D1, ∑ τ ∈ T, φ (affineWeylElementOf e τ) * ψ (affineWeylElementOf (fx (pe x v) e τ) (τ⁻¹ * (v * σ))) := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun τ _ => ?_
        have := hbψ (fx (pe x v) e τ) (τ⁻¹ * (v * σ)) 1 v' (ProductParabolicWeylGroup P b).one_mem hv'
        rw [permuteExponent_one, one_mul] at this
        rw [← this]; simp only [mul_assoc]
    _ = ∑ e ∈ exponentBoxFinset D1, ∑ τ ∈ T, φ (affineWeylElementOf (pe e v) τ) * ψ (affineWeylElementOf (fx (pe x v) (pe e v) τ) (τ⁻¹ * (v * σ))) :=
        (box_reindex D1 (fun e => ∑ τ ∈ T, φ (affineWeylElementOf e τ) * ψ (affineWeylElementOf (fx (pe x v) e τ) (τ⁻¹ * (v * σ)))) v).symm
    _ = ∑ e ∈ exponentBoxFinset D1, ∑ τ ∈ T, (fun π => φ (affineWeylElementOf e π) * ψ (affineWeylElementOf (fx x e π) (π⁻¹ * σ))) (v⁻¹ * τ) := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun τ _ => ?_
        have h3 := hbφ e (v⁻¹ * τ) v 1 hv (ProductParabolicWeylGroup P b).one_mem
        rw [mul_one, mul_inv_cancel_left] at h3
        have h4 : fx (pe x v) (pe e v) τ = fx x e (v⁻¹ * τ) := by
          funext w a; simp [fx, pe, Pi.mul_apply, Equiv.Perm.mul_apply]
        have h5 : τ⁻¹ * (v * σ) = (v⁻¹ * τ)⁻¹ * σ := by group
        simp only [h3, h4, h5]
    _ = ∑ e ∈ exponentBoxFinset D1, ∑ τ ∈ T, φ (affineWeylElementOf e τ) * ψ (affineWeylElementOf (fx x e τ) (τ⁻¹ * σ)) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        refine tr_sum hT (fun π => φ (affineWeylElementOf e π) * ψ (affineWeylElementOf (fx x e π) (π⁻¹ * σ))) ?_ v⁻¹
        intro π u hu
        have h3 := hbφ e π 1 u (ProductParabolicWeylGroup P b).one_mem hu
        rw [permuteExponent_one, one_mul] at h3
        have h4 : fx x e (π * u) = pe (fx x e π) u⁻¹ := by
          funext w a; simp [fx, pe, Pi.mul_apply, Equiv.Perm.mul_apply]
        have h5 : (π * u)⁻¹ * σ = u⁻¹ * (π⁻¹ * σ) * 1 := by group
        have h6 := hbψ (fx x e π) (π⁻¹ * σ) u⁻¹ 1 ((ProductParabolicWeylGroup P b).inv_mem hu) (ProductParabolicWeylGroup P b).one_mem
        simp only [h3, h4, h5, h6]

theorem sup_add {φ ψ : MWt P b → R} {D : ℤ} (h1 : Sup φ D) (h2 : Sup ψ D) : Sup (φ + ψ) D := by
  intro e σ h
  by_cases hφ : φ (affineWeylElementOf e σ) = 0
  · exact h2 e σ (by simpa [hφ] using h)
  · exact h1 e σ hφ

theorem sup_smul (z : ℤ) {φ : MWt P b → R} {D : ℤ} (h : Sup φ D) : Sup (z • φ) D := by
  intro e σ h'
  exact h e σ (fun h0 => h' (by simp [h0]))

theorem act_add [Fintype P] (T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))) {φ ψ : MWt P b → R} {D1 D2 : ℤ}
    (h1 : Sup φ D1) (h2 : Sup ψ D2) (y : MvPolynomial (P × Fin (2 * b + 1)) R) :
    affineWeylPolynomialAction T (φ + ψ) y = affineWeylPolynomialAction T φ y + affineWeylPolynomialAction T ψ y := by
  have g1 := sup_mono h1 (le_max_left D1 D2)
  have g2 := sup_mono h2 (le_max_right D1 D2)
  rw [act_box T (sup_add g1 g2), act_box T g1, act_box T g2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Pi.add_apply, add_smul]

theorem act_smul [Fintype P] (T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))) (z : ℤ) {φ : MWt P b → R} {D : ℤ}
    (h : Sup φ D) (y : MvPolynomial (P × Fin (2 * b + 1)) R) : affineWeylPolynomialAction T (z • φ) y = z • affineWeylPolynomialAction T φ y := by
  rw [act_box T (sup_smul z h), act_box T h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Pi.smul_apply, smul_assoc]

theorem biInvariant_add {φ ψ : MWt P b → R} (h1 : BiInv φ) (h2 : BiInv ψ) : BiInv (φ + ψ) := by
  intro e σ v v' hv hv'
  simp only [Pi.add_apply, h1 e σ v v' hv hv', h2 e σ v v' hv hv']

theorem biInvariant_zsmul (z : ℤ) {φ : MWt P b → R} (h : BiInv φ) : BiInv (z • φ) := by
  intro e σ v v' hv hv'
  simp only [Pi.smul_apply, h e σ v v' hv hv']

end ArtinGaloisProofs.MonomialActionDictionary
