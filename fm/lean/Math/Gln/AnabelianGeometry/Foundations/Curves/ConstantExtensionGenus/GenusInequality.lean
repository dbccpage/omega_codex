import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtensionGenus.PullbackDivisorSpace
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtensionGenus.FrobeniusSemilinearDescent

noncomputable section

namespace PadicSections
namespace G

open B ConstantElementsSubfield ConstantsAlgebraicClosure

attribute [local instance] constantExtensionAlgebra

section
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

def ConormSpaceAut (hP : ConstExtPlacesCard) (hK : IsFunField ka K) (D : HDiv ka K)
    (φ : ConstantFieldCompositum₃ ka K ≃ₐ[K] ConstantFieldCompositum₃ ka K) :
    LSp (ConormDivisor ka K hP hK D) ≃+ LSp (ConormDivisor ka K hP hK D) where
  toFun f := ⟨φ f, algEquiv_mem_LSp_conormDivisor hP hK D φ f f.2⟩
  invFun f := ⟨φ.symm f, algEquiv_mem_LSp_conormDivisor hP hK D φ.symm f f.2⟩
  left_inv f := Subtype.ext (φ.symm_apply_apply f)
  right_inv f := Subtype.ext (φ.apply_symm_apply f)
  map_add' f g := Subtype.ext (map_add φ (f : ConstantFieldCompositum₃ ka K) (g : ConstantFieldCompositum₃ ka K))

theorem algebraMap_mem_constants (c : ka) : algebraMap ka (AlgebraicClosure K) c ∈ closureConstantSubfield ka K := by
  apply Subfield.subset_closure
  refine ⟨1, le_rfl, ?_⟩
  letI := Fintype.ofFinite ka
  rw [pow_one, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

def BaseToConstants : ka →+* closureConstantSubfield ka K :=
  (algebraMap ka (AlgebraicClosure K)).codRestrict (closureConstantSubfield ka K) algebraMap_mem_constants

theorem baseToConstants_coe (c : ka) :
    algebraMap (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) (BaseToConstants c) = algebraMap K (ConstantFieldCompositum₃ ka K) (algebraMap ka K c) :=
  Subtype.ext (IsScalarTower.algebraMap_apply ka K (AlgebraicClosure K) c)

theorem finrank_LSp_conormDivisor_le (hP : ConstExtPlacesCard) (hPl : ConstExtPlaceOverUnramified) (hK : IsFunField ka K)
    (D : HDiv ka K) [FiniteDimensional (closureConstantSubfield ka K) (LSp (ConormDivisor ka K hP hK D))]
    [FiniteDimensional ka (LSp D)] :
    Module.finrank (closureConstantSubfield ka K) (LSp (ConormDivisor ka K hP hK D)) ≤ Module.finrank ka (LSp D) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_frobenius_constantFieldCompositum ka K hK.2.2
  letI := Fintype.ofFinite ka
  have : CharP ka (ringChar ka) := ringChar.charP ka
  have hp : (ringChar ka).Prime := CharP.char_is_prime ka _
  obtain ⟨n, -, hcard⟩ := FiniteField.card ka (ringChar ka)
  have hq : Nat.card ka = ringChar ka ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
  have : CharP (closureConstantSubfield ka K) (ringChar ka) :=
    charP_of_injective_ringHom (BaseToConstants (K := K)).injective _
  have := isAlgClosed_closureConstantSubfield ka K
  have hspan := span_fixedPoints_frobeniusSemilinear_eq_top (k := closureConstantSubfield ka K) (W := LSp (ConormDivisor ka K hP hK D))
    (ringChar ka) n hp n.pos (ConormSpaceAut hP hK D φ) (fun c v => by
      apply Subtype.ext
      show φ (c • (v : ConstantFieldCompositum₃ ka K)) = c ^ (ringChar ka ^ (n : ℕ)) • φ v
      rw [← hq]
      exact constExt_frobenius_map_smul φ hφ c v)
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent (closureConstantSubfield ka K)
    {v : LSp (ConormDivisor ka K hP hK D) | ConormSpaceAut hP hK D φ v = v}
  have : Finite b := hbli.finite
  letI : Fintype b := Fintype.ofFinite b
  have hsp : ⊤ ≤ Submodule.span (closureConstantSubfield ka K)
      (Set.range ((↑) : b → LSp (ConormDivisor ka K hP hK D))) := by
    rw [Subtype.range_coe, hbspan, hspan]
  have hrank : Module.finrank (closureConstantSubfield ka K) (LSp (ConormDivisor ka K hP hK D)) = Fintype.card b :=
    Module.finrank_eq_card_basis (Module.Basis.mk hbli hsp)
  have hfix : ∀ x : b, ((x : LSp (ConormDivisor ka K hP hK D)) : ConstantFieldCompositum₃ ka K) ∈
      Set.range (algebraMap K (ConstantFieldCompositum₃ ka K)) := by
    intro x
    apply mem_range_algebraMap_of_frobenius_fixed φ hφ
    have h1 : ConormSpaceAut hP hK D φ x = x := hbsub x.2
    exact congrArg Subtype.val h1
  choose a ha using hfix
  have haL : ∀ x, a x ∈ LSp D := fun x =>
    mem_LSp_of_algebraMap_mem_conormDivisor hP hPl hK D (a x) (by rw [ha x]; exact (x : LSp (ConormDivisor ka K hP hK D)).2)
  let e : b → LSp D := fun x => ⟨a x, haL x⟩
  have hli : LinearIndependent ka e := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hgK : ∑ j ∈ s, g j • a j = 0 := by
      have := congrArg Subtype.val hg
      rw [Submodule.coe_sum] at this
      exact this
    have e1 : ∀ j : b, BaseToConstants (K := K) (g j) • ((j : LSp (ConormDivisor ka K hP hK D)) : ConstantFieldCompositum₃ ka K) =
        algebraMap K (ConstantFieldCompositum₃ ka K) (g j • a j) := by
      intro j
      rw [Algebra.smul_def, baseToConstants_coe, ← ha j, Algebra.smul_def (R := ka) (A := K) (g j) (a j), map_mul]
    have h3 : BaseToConstants (K := K) (g i) = 0 := by
      refine (linearIndependent_iff'.1 hbli) s (fun j => BaseToConstants (K := K) (g j)) ?_ i hi
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      simp only [Submodule.coe_smul]
      rw [Finset.sum_congr rfl (fun j _ => e1 j), ← map_sum, hgK, map_zero]
    have h4 : algebraMap ka (AlgebraicClosure K) (g i) = 0 := congrArg Subtype.val h3
    exact (map_eq_zero_iff _ (algebraMap ka (AlgebraicClosure K)).injective).1 h4
  have := hli.fintype_card_le_finrank
  omega

theorem constExtGenusGe_of_places (hPl : ConstExtPlaceOverUnramified) (hP : ConstExtPlacesCard) : ConstExtGenusGe := by
  intro ka K _ _ _ _ g g' hK hg hg'
  obtain ⟨D, hD⟩ := hg.2
  have hfD := (hg.1 D).1
  obtain ⟨hfE, hE⟩ := hg'.1 (ConormDivisor ka K hP hK D)
  have hr := finrank_LSp_conormDivisor_le hP hPl hK D
  rw [deg_conormDivisor] at hE
  have h2 : (Module.finrank (closureConstantSubfield ka K) (LSp (ConormDivisor ka K hP hK D)) : ℤ) ≤
      (Module.finrank ka (LSp D) : ℤ) := by exact_mod_cast hr
  omega

end

end G
end PadicSections

end
