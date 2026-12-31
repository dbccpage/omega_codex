import Gln.Functoriality.Statements.CentreFiniteness.PlaceLocalGroups
open NumberField Matrix MvPolynomial
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped ContDiff Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.Z.P
open AutomorphicRepresentation
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
abbrev TT (F : Type) [Field F] := RealPlace₂ F ⊕ ComplexPlace₄ F ⊕ ComplexPlace₄ F
def chi : TT F → InfiniteAdeleSpace F →ₐ[ℝ] ℂ
  | .inl w => Complex.ofRealAm.comp ((Pi.evalAlgHom ℝ (fun _ : RealPlace₂ F => ℝ) w).comp (AlgHom.fst ℝ _ _))
  | .inr (.inl w) => (Pi.evalAlgHom ℝ (fun _ : ComplexPlace₄ F => ℂ) w).comp (AlgHom.snd ℝ _ _)
  | .inr (.inr w) => Complex.conjAe.toAlgHom.comp ((Pi.evalAlgHom ℝ (fun _ : ComplexPlace₄ F => ℂ) w).comp (AlgHom.snd ℝ _ _))
theorem chi_l (w : RealPlace₂ F) (x : InfiniteAdeleSpace F) : chi (.inl w) x = (x.1 w : ℂ) := rfl
theorem chi_m (w : ComplexPlace₄ F) (x : InfiniteAdeleSpace F) : chi (.inr (.inl w)) x = x.2 w := rfl
theorem chi_r (w : ComplexPlace₄ F) (x : InfiniteAdeleSpace F) : chi (.inr (.inr w)) x = conj (x.2 w) := rfl
def vec (x : InfiniteAdeleSpace F) (τ : TT F) : ℂ := chi τ x
theorem vec_R (w : RealPlace₂ F) : vec (iR w 1) = Pi.single (.inl w) 1 := by
  funext τ
  rcases τ with v | v | v
  · by_cases c : v = w
    · subst c; simp [vec, chi_l, realPlaceInclusion_apply₂]
    · simp [vec, chi_l, realPlaceInclusion_apply₂, c]
  · simp [vec, chi_m, realPlaceInclusion_apply₂]
  · simp [vec, chi_r, realPlaceInclusion_apply₂]
theorem vec_C1 (w : ComplexPlace₄ F) : (2⁻¹ : ℂ) • (vec (iC w 1) - Complex.I • vec (iC w Complex.I)) = Pi.single (.inr (.inl w)) 1 := by
  funext τ
  rcases τ with v | v | v
  · simp [vec, chi_l, iC_eq_zero_single]
  · by_cases c : v = w
    · subst c; simp [vec, chi_m, iC_eq_zero_single]; norm_num
    · simp [vec, chi_m, iC_eq_zero_single, c]
  · by_cases c : v = w
    · subst c; simp [vec, chi_r, iC_eq_zero_single]
    · simp [vec, chi_r, iC_eq_zero_single, c]
theorem vec_C2 (w : ComplexPlace₄ F) : (2⁻¹ : ℂ) • (vec (iC w 1) + Complex.I • vec (iC w Complex.I)) = Pi.single (.inr (.inr w)) 1 := by
  funext τ
  rcases τ with v | v | v
  · simp [vec, chi_l, iC_eq_zero_single]
  · by_cases c : v = w
    · subst c; simp [vec, chi_m, iC_eq_zero_single]
    · simp [vec, chi_m, iC_eq_zero_single, c]
  · by_cases c : v = w
    · subst c; simp [vec, chi_r, iC_eq_zero_single]; norm_num
    · simp [vec, chi_r, iC_eq_zero_single, c]
theorem split : Split (chi (F := F)) := by
  refine ⟨?_, fun x hx => ?_⟩
  · set S := Submodule.span ℂ (Set.range fun (x : InfiniteAdeleSpace F) (τ : TT F) => chi τ x) with hS
    have m : ∀ x : InfiniteAdeleSpace F, vec x ∈ S := fun x => Submodule.subset_span ⟨x, rfl⟩
    have s : ∀ τ : TT F, (Pi.single τ 1 : TT F → ℂ) ∈ S := by
      intro τ
      rcases τ with w | w | w
      · rw [← vec_R]; exact m _
      · rw [← vec_C1]
        exact S.smul_mem _ (S.sub_mem (m _) (S.smul_mem _ (m _)))
      · rw [← vec_C2]
        exact S.smul_mem _ (S.add_mem (m _) (S.smul_mem _ (m _)))
    refine (Submodule.eq_top_iff').2 fun v => ?_
    have e : v = ∑ τ, v τ • (Pi.single τ 1 : TT F → ℂ) := by
      funext t
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    exact S.sum_mem fun τ _ => S.smul_mem _ (s τ)
  · refine Prod.isUnit_iff.2 ⟨Pi.isUnit_iff.2 fun w => isUnit_iff_ne_zero.2 fun h => hx (.inl w) ?_,
      Pi.isUnit_iff.2 fun w => isUnit_iff_ne_zero.2 fun h => hx (.inr (.inl w)) ?_⟩
    · rw [chi_l, h]; simp
    · rw [chi_m, h]
theorem x_expand (x : InfiniteAdeleSpace F) : x = ∑ w, x.1 w • iR w 1 + ∑ w, ((x.2 w).re • iC w 1 + (x.2 w).im • iC w Complex.I) := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · simp [Prod.fst_sum, Finset.sum_apply, realPlaceInclusion_apply₂, iC_eq_zero_single, Pi.single_apply]
  · simp [Prod.snd_sum, Finset.sum_apply, realPlaceInclusion_apply₂, iC_eq_zero_single, Pi.single_apply, Finset.sum_add_distrib]
theorem lin_expand {M : Type} [AddCommMonoid M] [Module ℝ M] (S : InfiniteAdeleSpace F →ₗ[ℝ] M) (x : InfiniteAdeleSpace F) :
    S x = ∑ w, x.1 w • S (iR w 1) + ∑ w, ((x.2 w).re • S (iC w 1) + (x.2 w).im • S (iC w Complex.I)) := by
  conv_lhs => rw [x_expand x]
  simp only [map_add, map_sum, map_smul]
theorem cplx {M : Type} [AddCommGroup M] [Module ℂ M] (z : ℂ) (A B : M) :
    (z.re : ℂ) • A + (z.im : ℂ) • B = z • (2⁻¹ : ℂ) • (A - Complex.I • B) + conj z • (2⁻¹ : ℂ) • (A + Complex.I • B) := by
  have hc : conj z = (z.re : ℂ) - z.im * Complex.I := by
    apply Complex.ext <;> simp
  have hz : z = (z.re : ℂ) + z.im * Complex.I := (Complex.re_add_im z).symm
  rw [hc]
  nth_rw 3 [hz]
  generalize (z.re : ℂ) = p
  generalize (z.im : ℂ) = q
  match_scalars
  · ring
  · linear_combination q * Complex.I_sq
theorem rs (r : ℝ) (e : SmoothFunctionEnd₂ F n) : r • e = (r : ℂ) • e := (Complex.coe_smul r e).symm
variable (L : InfiniteAdeleMatrix F n →ₗ[ℝ] SmoothFunctionEnd₂ F n)
def EmbeddingOperator : TT F → Fin n → Fin n → SmoothFunctionEnd₂ F n
  | .inl w, a, b => L (single a b (iR w 1))
  | .inr (.inl w), a, b => (2⁻¹ : ℂ) • (L (single a b (iC w 1)) - Complex.I • L (single a b (iC w Complex.I)))
  | .inr (.inr w), a, b => (2⁻¹ : ℂ) • (L (single a b (iC w 1)) + Complex.I • L (single a b (iC w Complex.I)))
theorem L_single (a b : Fin n) (x : InfiniteAdeleSpace F) : L (single a b x) = ∑ τ, chi τ x • EmbeddingOperator L τ a b := by
  have h := lin_expand (L ∘ₗ singleLinearMap ℝ a b) x
  simp only [LinearMap.comp_apply, singleLinearMap_apply] at h
  rw [h, Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun w _ => ?_) (Finset.sum_congr rfl fun w _ => ?_)
  · rw [rs]; rfl
  · rw [rs, rs]
    exact cplx (M := SmoothFunctionEnd₂ F n) (x.2 w) _ _
theorem L_expand (Y : InfiniteAdeleMatrix F n) : L Y = ∑ τ, ∑ a, ∑ b, chi τ (Y a b) • EmbeddingOperator L τ a b := by
  conv_lhs => rw [Y.matrix_eq_sum_single]
  simp only [map_sum, L_single]
  exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
section dE
variable {L} (h0 : LieDerivInCoordinates) (hL : ∀ Y f, (L Y f).1 = D Y f.1)
include h0 hL
theorem elementaryDeriv_eq_div_finrank {𝕜 : Type} [RCLike 𝕜] (ι : 𝕜 →ₙ+* InfiniteAdeleSpace F) (hι : ∀ (r : ℝ) x, ι (r • x) = r • ι x)
    (hc : Continuous ι) (j : GL (Fin n) 𝕜 →* RamanujanSelberg.G F n) (hj : ∀ x, j x = jArch (RamanujanSelberg.emb ι x))
    (a b : Fin n) (f : SmoothFunctionAlgebra₂ F n) (g : RamanujanSelberg.G F n) :
    RamanujanSelberg.elementaryLieDerivative j a b f.1 g = ((L (single a b (ι 1)) f).1 g - Complex.I * (L (single a b (ι RCLike.I)) f).1 g) /
      Module.finrank ℝ 𝕜 := by
  unfold RamanujanSelberg.elementaryLieDerivative
  rw [lie_eq h0 ι hι hc j hj f.1 f.2, lie_eq h0 ι hι hc j hj f.1 f.2, Matrix.map_single, Matrix.map_single, hL, hL]
theorem embeddingOperator_realPlace (w : RealPlace₂ F) (a b : Fin n) (f : SmoothFunctionAlgebra₂ F n) :
    (EmbeddingOperator L (.inl w) a b f).1 = RamanujanSelberg.elementaryLieDerivative (RamanujanSelberg.infinitePlaceEmbedding w.1 (ringEquivRealOfIsReal w.2)) a b f.1 := by
  funext g
  rw [elementaryDeriv_eq_div_finrank h0 hL (iR w) (iR_map_smul w) (continuous_realPlaceInclusion₂ w) _ (fun x => jInf_eq w.1 _ _ (single_real_place_eq w) x)]
  have i0 : (RCLike.I : ℝ) = 0 := rfl
  rw [i0, map_zero, Matrix.single_zero, map_zero, Module.finrank_self]
  simp [EmbeddingOperator]
theorem embeddingOperator_complex_place (w : ComplexPlace₄ F) (a b : Fin n) (f : SmoothFunctionAlgebra₂ F n) :
    (EmbeddingOperator L (.inr (.inl w)) a b f).1 = RamanujanSelberg.elementaryLieDerivative (RamanujanSelberg.infinitePlaceEmbedding w.1 (ringEquivComplexOfIsComplex w.2)) a b f.1 := by
  funext g
  rw [elementaryDeriv_eq_div_finrank h0 hL (iC w) (iC_map_smul w) (continuous_complexPlaceInclusion₂ w) _ (fun x => jInf_eq w.1 _ _ (single_complex_place_eq w) x), Complex.finrank_real_complex]
  have i0 : (RCLike.I : ℂ) = Complex.I := rfl
  rw [i0]
  simp [EmbeddingOperator, div_eq_mul_inv, mul_comm]
theorem embeddingOperator_conj_complexPlace (w : ComplexPlace₄ F) (a b : Fin n) (f : SmoothFunctionAlgebra₂ F n) :
    (EmbeddingOperator L (.inr (.inr w)) a b f).1 =
      RamanujanSelberg.elementaryLieDerivative (RamanujanSelberg.infinitePlaceEmbedding w.1 ((ringEquivComplexOfIsComplex w.2).trans starRingAut)) a b f.1 := by
  funext g
  rw [elementaryDeriv_eq_div_finrank h0 hL (iJ w) (iJ_map_smul w) (continuous_iJ w) _ (fun x => jInf_eq w.1 _ _ (single_complex_conj_place_eq w) x), Complex.finrank_real_complex]
  have i0 : (RCLike.I : ℂ) = Complex.I := rfl
  have i1 : iJ w 1 = iC w 1 := by simp [iJ_eq_zero_single_conj, iC_eq_zero_single]
  have i2 : iJ w Complex.I = - iC w Complex.I := by
    have t : iJ w Complex.I = iC w (starRingEnd ℂ Complex.I) := rfl
    rw [t, Complex.conj_I, map_neg]
  have i3 : single a b (- iC w Complex.I) = - single a b (iC w Complex.I) := by
    have t := (singleLinearMap ℝ a b).map_neg (iC w Complex.I)
    exact t
  rw [i0, i1, i2, i3, map_neg]
  simp [EmbeddingOperator, div_eq_mul_inv, mul_comm]
  ring
end dE
end AutomorphicRepComparison.Z.P
