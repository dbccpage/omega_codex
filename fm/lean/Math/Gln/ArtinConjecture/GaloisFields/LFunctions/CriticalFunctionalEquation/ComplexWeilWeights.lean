import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.LocalDuality
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelberg.ArchimedeanExponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.ArchimedeanCharacters
import Mathlib
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField Complex
open scoped Classical Quaternion
noncomputable section
namespace ArtinGaloisProofs.CriticalFormFunctionalEquation₂
variable {F : Type} [Field F] [NumberField F] {τ : F →+* ℂ} {n : ℕ}
  {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)}

def Diag (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (l : Fin n → ℤ)
    (u : Fin n → ℂ) : Prop :=
  ∀ (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ) i, x.1.val = (z : ℍ[ℝ]) → a x (b i) = ArchimedeanLanglandsParameter.complexQuasiCharacter (l i) (u i) z • b i

variable {b : Module.Basis (Fin n) ℂ (Fin n → ℂ)} {l : Fin n → ℤ} {u : Fin n → ℂ}

theorem repr_eig (h : Diag a b l u) (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ) (hx : x.1.val = (z : ℍ[ℝ])) (y : Fin n → ℂ) (i : Fin n) :
    b.repr (a x y) i = ArchimedeanLanglandsParameter.complexQuasiCharacter (l i) (u i) z * b.repr y i := by
  conv_lhs => rw [← b.sum_repr y]
  simp only [map_sum, map_smul, h x z _ hx, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
  simp [mul_comm]

theorem wt_span (h : Diag a b l u) (L : ℤ) (U : ℂ) :
    CompletedLFunctionResults.wt a L U = Submodule.span ℂ (b '' {i | l i = L ∧ u i = U}) := by
  refine le_antisymm (fun y hy => ?_) (Submodule.span_le.2 ?_)
  · rw [Module.Basis.mem_span_image]
    intro i hi
    have hi' : b.repr y i ≠ 0 := by simpa using hi
    have hc : ∀ z : ℂ, z ≠ 0 → ArchimedeanLanglandsParameter.complexQuasiCharacter (l i) (u i) z = ArchimedeanLanglandsParameter.complexQuasiCharacter L U z := fun z hz => by
      obtain ⟨x, hx⟩ := ArtinGaloisProofs.RankinSelbergFunctionalEquation₃.ex_W (τ := τ) z hz
      have h1 := repr_eig h x z hx y i
      rw [ArtinGaloisProofs.RankinSelbergFunctionalEquation₃.wt_eig hy x z hx, map_smul] at h1
      simp only [Finsupp.smul_apply, smul_eq_mul] at h1
      exact (mul_right_cancel₀ hi' h1).symm
    exact Prod.mk.inj (ArtinGaloisProofs.e_comp.complexCharacter_parameter_injective (p := (l i, u i)) (q := (L, U)) hc)
  · rintro _ ⟨i, ⟨rfl, rfl⟩, rfl⟩
    simp only [CompletedLFunctionResults.wt, SetLike.mem_coe, Submodule.mem_iInf]
    exact fun x z hx => Module.End.mem_eigenspace_iff.2 (h x z i hx)

theorem finrank_wt (h : Diag a b l u) (L : ℤ) (U : ℂ) :
    Module.finrank ℂ (CompletedLFunctionResults.wt a L U) = {i | l i = L ∧ u i = U}.ncard := by
  rw [wt_span h, Set.image_eq_range]
  exact (finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)).trans
    (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])

theorem overIrr_complex {f : ℕ → ℂ → ℂ} {g h : ℤ → ℂ → ℂ} (hd : Diag a b l u) :
    CompletedLFunctionResults.overIrr a False f g h = ∏ i, h (l i) (u i) := by
  rw [CompletedLFunctionResults.overIrr, if_neg id]
  have e : ∀ p : ℤ × ℂ, h p.1 p.2 ^ Module.finrank ℂ (CompletedLFunctionResults.wt a p.1 p.2) =
      ∏ i ∈ Finset.univ.filter (fun i => (l i, u i) = p), h (l i) (u i) := by
    intro p
    rw [Finset.prod_congr rfl (fun i hi => show h (l i) (u i) = h p.1 p.2 by rw [← (Finset.mem_filter.1 hi).2]),
      Finset.prod_const, finrank_wt hd, Set.ncard_eq_toFinset_card']
    congr 1
    refine congrArg Finset.card ?_
    ext i; simp [Prod.ext_iff]
  rw [finprod_congr e, finprod_eq_prod_of_mulSupport_subset _ (s := Finset.univ.image fun i => (l i, u i)) ?_]
  · exact Finset.prod_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)) _
  · intro p hp
    by_contra hc
    refine hp (Finset.prod_eq_one fun i hi => absurd ?_ hc)
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩

theorem archLocalLFactorInv_eq_prod_inv_GammaComplex (hd : Diag a b l u) (s : ℂ) :
    CompletedLFunctionResults.ArchLocalLFactorInv a False s = ∏ i, (Gammaℂ (s + u i + |l i| / 2))⁻¹ := by
  rw [CompletedLFunctionResults.ArchLocalLFactorInv, overIrr_complex hd]

theorem archimedean_epsilon_one (hd : Diag a b l u) (s : ℂ) : CompletedLFunctionResults.archimedeanEpsilon a False 1 s = ∏ i, I ^ |l i| := by
  rw [CompletedLFunctionResults.archimedeanEpsilon, overIrr_complex hd]
  exact Finset.prod_congr rfl fun i _ => by simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]

theorem complexCharacter_inv₄ (L : ℤ) (U z : ℂ) (hz : z ≠ 0) : ArchimedeanLanglandsParameter.complexQuasiCharacter L U z⁻¹ = ArchimedeanLanglandsParameter.complexQuasiCharacter (-L) (-U) z := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have hp : (‖z‖ : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (norm_nonneg z)]; exact Real.pi_ne_zero.symm
  simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, norm_inv, ofReal_inv]
  rw [inv_cpow _ _ hp, mul_neg, cpow_neg, inv_div_inv, ← inv_div z, inv_zpow, zpow_neg]

theorem dual_diag (hd : Diag a b l u) {a' : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} (e : a'.Equiv a.dual) :
    Diag a' (b.dualBasis.map e.toLinearEquiv.symm) (fun i => -l i) (fun i => -u i) := by
  intro x z i hx
  have hz : z ≠ 0 := by
    rintro rfl
    exact x.1.ne_zero (hx.trans (by ext <;> rfl))
  have hxi : (x⁻¹).1.val = ((z⁻¹ : ℂ) : ℍ[ℝ]) := by
    have h2 : ((z⁻¹ : ℂ) : ℍ[ℝ]) * x.1.val = 1 := by
      rw [hx, ← Quaternion.coeComplex_mul, inv_mul_cancel₀ hz, Quaternion.coeComplex_one]
    have h3 : (x⁻¹).1 = (x.1)⁻¹ := rfl
    rw [h3]
    exact Units.inv_eq_of_mul_eq_one_left h2
  have key : a.dual x (b.dualBasis i) = ArchimedeanLanglandsParameter.complexQuasiCharacter (-l i) (-u i) z • b.dualBasis i := by
    refine b.ext fun j => ?_
    rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply, hd _ _ j hxi, map_smul,
      LinearMap.smul_apply, Module.Basis.dualBasis_apply, Module.Basis.repr_self, complexCharacter_inv₄ _ _ z hz]
    rcases eq_or_ne j i with rfl | hji
    · rfl
    · simp [Finsupp.single_apply, hji]
  apply e.toLinearEquiv.injective
  simp only [Module.Basis.map_apply, map_smul, LinearEquiv.apply_symm_apply]
  rw [← key]
  exact (Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap x _).trans (congrArg (a.dual x) (e.toLinearEquiv.apply_symm_apply _))

end ArtinGaloisProofs.CriticalFormFunctionalEquation₂
