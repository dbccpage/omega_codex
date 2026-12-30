import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.OpenStabilizers
import Gln.AnabelianGeometry.Foundations.Valuations.KummerRamification.MinimalPolynomial
import Gln.AnabelianGeometry.Foundations.Valuations.KummerRamification.PowerBasis
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.ResiduesOfRoots
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.KummerCharacterContinuity
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open Polynomial

variable {k' : Type} [Field k']

theorem isGalois_ratFunc_towerField (l : ℕ) {n : ℕ} (a : Fin n → Option k') :
    IsGalois (RatFunc k') (HR.MarkedLineTower l a) := by
  unfold HR.MarkedLineTower twT
  have hN : ∀ E : {E : IntermediateField (RatFunc k') (AlgebraicClosure (RatFunc k')) //
      FiniteDimensional (RatFunc k') E ∧ IsGalois (RatFunc k') E ∧
      (∃ e : ℕ, Module.finrank (RatFunc k') E = l ^ e) ∧
      twUnramOff k' (RatFunc k') (AlgebraicClosure (RatFunc k')) (HR.ptS a) E},
      Normal (RatFunc k') E.1 := fun E => E.2.2.1.to_normal
  have hS : ∀ E : {E : IntermediateField (RatFunc k') (AlgebraicClosure (RatFunc k')) //
      FiniteDimensional (RatFunc k') E ∧ IsGalois (RatFunc k') E ∧
      (∃ e : ℕ, Module.finrank (RatFunc k') E = l ^ e) ∧
      twUnramOff k' (RatFunc k') (AlgebraicClosure (RatFunc k')) (HR.ptS a) E},
      Algebra.IsSeparable (RatFunc k') E.1 := fun E => E.2.2.1.to_isSeparable
  exact { to_isSeparable := IntermediateField.isSeparable_iSup _ _ (t := Subtype.val) (h := hS),
          to_normal := IntermediateField.normal_iSup _ _ (t := Subtype.val) (h := hN) }

theorem exists_algEquiv_mem_iff_of_places_agree (l : ℕ) {n : ℕ} (a : Fin n → Option k')
    (E : IntermediateField (RatFunc k') (HR.MarkedLineTower l a)) (W₁ W₂ : ValuationSubring (HR.MarkedLineTower l a))
    (h : ∀ x : E, (x : HR.MarkedLineTower l a) ∈ W₁ ↔ (x : HR.MarkedLineTower l a) ∈ W₂) :
    ∃ σ : HR.MarkedLineTower l a ≃ₐ[E] HR.MarkedLineTower l a, ∀ x, σ x ∈ W₂ ↔ x ∈ W₁ := by
  have := isGalois_ratFunc_towerField l a
  have : IsGalois E (HR.MarkedLineTower l a) := IsGalois.tower_top_of_isGalois (RatFunc k') E (HR.MarkedLineTower l a)
  exact PadicSections.K.S3ValT.main E (HR.MarkedLineTower l a) inferInstance W₁ W₂ h

theorem towerConstant_eq_algebraMap (l : ℕ) {n : ℕ} (a : Fin n → Option k') (c : k') :
    HR.cM l a c = algebraMap k' (HR.MarkedLineTower l a) c := by
  rw [HR.cM, ← IsScalarTower.algebraMap_apply]

theorem algebraMap_ratFunc_mem_adjoin_parameter (l : ℕ) {n : ℕ} (a : Fin n → Option k') (r : RatFunc k') :
    algebraMap (RatFunc k') (HR.MarkedLineTower l a) r ∈ IntermediateField.adjoin k' {HR.tM l a} := by
  set K := IntermediateField.adjoin k' {HR.tM l a} with hK
  have htK : HR.tM l a ∈ K := IntermediateField.mem_adjoin_simple_self k' _
  have polarization_condition : ∀ P : k'[X], algebraMap (RatFunc k') (HR.MarkedLineTower l a) (algebraMap k'[X] (RatFunc k') P) ∈ K := by
    intro P
    induction P using Polynomial.induction_on with
    | C c =>
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
      exact K.algebraMap_mem c
    | add P Q hP hQ => rw [map_add, map_add]; exact K.add_mem hP hQ
    | monomial m c _ =>
      rw [map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
        ← IsScalarTower.algebraMap_apply, RatFunc.algebraMap_X]
      exact K.mul_mem (K.algebraMap_mem c)
        (pow_mem (show algebraMap (RatFunc k') (HR.MarkedLineTower l a) RatFunc.X ∈ K from htK) _)
  rw [← RatFunc.num_div_denom r, map_div₀]
  exact K.div_mem (polarization_condition _) (polarization_condition _)

theorem mem_adjoin_parameter_of_mem_adjoin_ratFunc (l : ℕ) {n : ℕ} (a : Fin n → Option k') (x : HR.MarkedLineTower l a)
    (hx : x ∈ IntermediateField.adjoin (RatFunc k') {HR.tM l a}) :
    x ∈ IntermediateField.adjoin k' {HR.tM l a} := by
  set T : IntermediateField (RatFunc k') (HR.MarkedLineTower l a) :=
    (IntermediateField.adjoin k' {HR.tM l a}).toSubfield.toIntermediateField
      (algebraMap_ratFunc_mem_adjoin_parameter l a) with hT
  have hle : IntermediateField.adjoin (RatFunc k') {HR.tM l a} ≤ T := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.mem_adjoin_simple_self k' (HR.tM l a)
  exact hle hx

theorem exists_inertia_apply_root_eq_rootOfUnity_mul (l : ℕ) {n : ℕ} (a : Fin n → Option k')
    (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS a)) (M : ℕ) (hM : 0 < M)
    (y : HR.MarkedLineTower l a) (ρ : k') (hy : y ^ M = HR.tM l a - HR.cM l a ρ)
    (hW : W.1.valuation (HR.tM l a - HR.cM l a ρ) < 1) (ζ : k') (hζ : ζ ^ M = 1) :
    ∃ σ ∈ twStab W, σ y = HR.cM l a ζ * y := by
  set z := HR.tM l a with hzdef
  have hk : ∀ c : k', algebraMap k' (HR.MarkedLineTower l a) c ∈ W.1 := fun c => by
    rw [← towerConstant_eq_algebraMap]; exact W.2.2 c
  have hne : z - algebraMap k' (HR.MarkedLineTower l a) ρ ≠ 0 := by
    rw [← towerConstant_eq_algebraMap]; exact KummerCharacterContinuity.tsub_ne ρ
  rw [towerConstant_eq_algebraMap] at hy hW
  rw [towerConstant_eq_algebraMap]
  set E : IntermediateField (RatFunc k') (HR.MarkedLineTower l a) := IntermediateField.adjoin (RatFunc k') {z}
    with hEdef
  have hzE : z ∈ E := IntermediateField.mem_adjoin_simple_self _ z
  have hE : ∀ x ∈ E, x ∈ IntermediateField.adjoin k' {z} := mem_adjoin_parameter_of_mem_adjoin_ratFunc l a
  have hG := isGalois_ratFunc_towerField l a
  have hN : Normal E (HR.MarkedLineTower l a) := Normal.tower_top_of_normal (RatFunc k') E (HR.MarkedLineTower l a)
  have hζ0 : ζ ≠ 0 := by
    rintro rfl; rw [zero_pow hM.ne'] at hζ; exact zero_ne_one hζ
  obtain ⟨τ, hτ⟩ := exists_algEquiv_root_eq_rootOfUnity_mul₂ W.1 hk z y ρ hW hne M hM hy E hzE hE hN ζ⁻¹
    (by rw [inv_pow, hζ, inv_one])
  set E2 : IntermediateField (RatFunc k') (HR.MarkedLineTower l a) :=
    (IntermediateField.adjoin E {y}).restrictScalars (RatFunc k') with hE2
  have hyE2 : y ∈ E2 := (IntermediateField.mem_restrictScalars _).2
    (IntermediateField.mem_adjoin_simple_self E y)
  obtain ⟨σ₁, hσ₁⟩ := exists_algEquiv_mem_iff_of_places_agree l a E2 (W.1.comap (τ : HR.MarkedLineTower l a →+* HR.MarkedLineTower l a)) W.1
    (fun x => by
      rw [ValuationSubring.mem_comap]
      exact algEquiv_mem_valuationSubring_iff_of_scales_root W.1 hk z y ρ hW hne M hM hy E hzE hE ζ⁻¹ (inv_ne_zero hζ0) τ hτ x
        ((IntermediateField.mem_restrictScalars _).1 x.2))
  have hc : ∀ c : k', τ.symm (algebraMap k' (HR.MarkedLineTower l a) c) = algebraMap k' (HR.MarkedLineTower l a) c := fun c => by
    rw [IsScalarTower.algebraMap_apply k' (RatFunc k') (HR.MarkedLineTower l a)]
    exact (τ.symm.restrictScalars (RatFunc k')).commutes _
  have hc1 : ∀ c : k', σ₁ (algebraMap k' (HR.MarkedLineTower l a) c) = algebraMap k' (HR.MarkedLineTower l a) c := fun c => by
    rw [IsScalarTower.algebraMap_apply k' (RatFunc k') (HR.MarkedLineTower l a)]
    exact (σ₁.restrictScalars (RatFunc k')).commutes _
  have hτy : τ.symm y = algebraMap k' (HR.MarkedLineTower l a) ζ * y := by
    have h1 : τ.symm (τ y) = y := τ.symm_apply_apply y
    rw [hτ, map_mul, hc, map_inv₀] at h1
    have hz0 : algebraMap k' (HR.MarkedLineTower l a) ζ ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap k' (HR.MarkedLineTower l a)).injective]; exact hζ0
    have h2 := congrArg (fun w => algebraMap k' (HR.MarkedLineTower l a) ζ * w) h1
    rwa [← mul_assoc, mul_inv_cancel₀ hz0, one_mul] at h2
  have hσ₁y : σ₁ y = y := σ₁.commutes ⟨y, hyE2⟩
  let σ : HR.MarkedLineGaloisGroup l a := (τ.symm.restrictScalars (RatFunc k')).trans (σ₁.restrictScalars (RatFunc k'))
  have hσ : ∀ x, σ x = σ₁ (τ.symm x) := fun x => rfl
  refine ⟨σ, fun x => ?_, ?_⟩
  · rw [hσ, hσ₁, ValuationSubring.mem_comap]
    change τ (τ.symm x) ∈ W.1 ↔ x ∈ W.1
    rw [τ.apply_symm_apply]
  · rw [hσ, hτy, map_mul, hc1, hσ₁y]

theorem inertiaMovesKummerRootPrimitively_holds : InertiaMovesKummerRootPrimitively := by
  intro K _ l n a hl hl0 ha i ai hai c y hy W hW
  rw [hai] at hW
  have hN : 0 < l ^ c := pow_pos hl.pos c
  have : NeZero (l : HE.Cl K) := ⟨hl0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.Cl K) (l ^ c)
  obtain ⟨σ, hσ, hσy⟩ := exists_inertia_apply_root_eq_rootOfUnity_mul l a W (l ^ c) hN y ai hy (CrossRatioResidues.over_lt W hW) ζ
    hζ.pow_eq_one
  exact ⟨σ, hσ, ζ, hζ, hσy⟩

end GenusZeroPrimeToP
end G
end PadicSections
