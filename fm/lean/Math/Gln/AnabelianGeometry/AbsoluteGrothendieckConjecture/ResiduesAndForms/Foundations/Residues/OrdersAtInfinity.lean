import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.InversionAutomorphism

noncomputable section

open Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section RatFun

variable {k : Type*} [Field k] [CharZero k]

theorem twist_ordAt_div (p : k[X]) {A B : k[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    ordAt p (algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B) =
      ((normalizedFactors A).count p : ℤ) - (normalizedFactors B).count p := by
  set g : RatFunc k := algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B with hg
  have hB' : algebraMap k[X] (RatFunc k) B ≠ 0 := RatFunc.algebraMap_ne_zero hB
  have hA' : algebraMap k[X] (RatFunc k) A ≠ 0 := RatFunc.algebraMap_ne_zero hA
  have hg0 : g ≠ 0 := div_ne_zero hA' hB'
  have hd' : algebraMap k[X] (RatFunc k) g.denom ≠ 0 := RatFunc.algebraMap_ne_zero g.denom_ne_zero
  have key : g.num * B = A * g.denom := by
    have h1 : algebraMap k[X] (RatFunc k) g.num / algebraMap k[X] (RatFunc k) g.denom =
        algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B := by
      rw [RatFunc.num_div_denom]
    rw [div_eq_div_iff hd' hB'] at h1
    exact IsFractionRing.injective k[X] (RatFunc k) (by simpa [map_mul] using h1)
  have hn0 : g.num ≠ 0 := RatFunc.num_ne_zero hg0
  have hc := congrArg (fun q : k[X] => (normalizedFactors q).count p) key
  simp only [normalizedFactors_mul hn0 hB, normalizedFactors_mul hA g.denom_ne_zero,
    Multiset.count_add] at hc
  unfold ordAt
  omega

theorem twist_aeval_X (f : k[X]) :
    aeval (RatFunc.X : RatFunc k) f = algebraMap k[X] (RatFunc k) f := by
  have h : (aeval (RatFunc.X : RatFunc k) : k[X] →ₐ[k] RatFunc k) =
      IsScalarTower.toAlgHom k k[X] (RatFunc k) := by
    ext
    simp [RatFunc.algebraMap_X]
  exact DFunLike.congr_fun h f

theorem twist_fin_inv_alg (f : k[X]) :
    fin_inv k (algebraMap k[X] (RatFunc k) f) =
      algebraMap k[X] (RatFunc k) f.reverse * (RatFunc.X⁻¹) ^ f.natDegree := by
  rw [fin_inv_alg]
  let _ : Invertible (RatFunc.X⁻¹ : RatFunc k) := invertibleOfNonzero (inv_ne_zero RatFunc.X_ne_zero)
  have h := eval₂_reverse_mul_pow (algebraMap k (RatFunc k)) (RatFunc.X⁻¹ : RatFunc k) f
  rw [invOf_eq_inv, inv_inv] at h
  rw [aeval_def, ← h, ← aeval_def, twist_aeval_X]

theorem twist_count_mul_pow {f : k[X]} (hf : f ≠ 0) (hX : ¬ X ∣ f) (n : ℕ) :
    ((normalizedFactors (f * X ^ n)).count X : ℤ) = n := by
  rw [normalizedFactors_mul hf (pow_ne_zero _ X_ne_zero), Multiset.count_add, normalizedFactors_pow,
    Multiset.count_nsmul, normalizedFactors_irreducible irreducible_X, monic_X.normalize_eq_self,
    Multiset.count_singleton_self,
    Multiset.count_eq_zero.mpr (fun h => hX (dvd_of_mem_normalizedFactors h))]
  simp

theorem twist_reverse_ne_zero {f : k[X]} (hf : f ≠ 0) : f.reverse ≠ 0 := by
  intro h
  have := coeff_zero_reverse f
  rw [h, coeff_zero] at this
  exact leadingCoeff_ne_zero.mpr hf this.symm

theorem twist_not_dvd_reverse {f : k[X]} (hf : f ≠ 0) : ¬ X ∣ f.reverse := by
  rw [X_dvd_iff, coeff_zero_reverse]
  exact leadingCoeff_ne_zero.mpr hf

theorem twist_ordAt_fin_inv {g : RatFunc k} (hg : g ≠ 0) :
    ordAt X (fin_inv k g) = (g.denom.natDegree : ℤ) - g.num.natDegree := by
  have hA : g.num ≠ 0 := RatFunc.num_ne_zero hg
  have hB : g.denom ≠ 0 := g.denom_ne_zero
  have hAr := twist_reverse_ne_zero hA
  have hBr := twist_reverse_ne_zero hB
  have key : fin_inv k g =
      algebraMap k[X] (RatFunc k) (g.num.reverse * X ^ g.denom.natDegree) /
        algebraMap k[X] (RatFunc k) (g.denom.reverse * X ^ g.num.natDegree) := by
    conv_lhs => rw [← RatFunc.num_div_denom g]
    rw [map_div₀, twist_fin_inv_alg, twist_fin_inv_alg]
    simp only [map_mul, map_pow, RatFunc.algebraMap_X]
    have h1 : algebraMap k[X] (RatFunc k) g.num.reverse ≠ 0 := by simpa using hAr
    have h2 : algebraMap k[X] (RatFunc k) g.denom.reverse ≠ 0 := by simpa using hBr
    have h3 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    field_simp
    rw [← mul_pow, ← mul_pow, one_div, inv_mul_cancel₀ h3, one_pow, one_pow]
  rw [key, twist_ordAt_div X (mul_ne_zero hAr (pow_ne_zero _ X_ne_zero))
      (mul_ne_zero hBr (pow_ne_zero _ X_ne_zero)),
    twist_count_mul_pow hAr (twist_not_dvd_reverse hA),
    twist_count_mul_pow hBr (twist_not_dvd_reverse hB)]

end RatFun

section FunField

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]

theorem twist_norm (t : F) :
    @Algebra.norm (RatFunc k) F _ _
        (((algebraMap (RatFunc k) F).comp (fin_inv k).toRingHom).toAlgebra) t =
      fin_inv k (Algebra.norm (RatFunc k) t) := by
  have h := @Algebra.norm_eq_of_ringEquiv (RatFunc k) (RatFunc k) F _ _ _
    (((algebraMap (RatFunc k) F).comp (fin_inv k).toRingHom).toAlgebra) _ (fin_inv k) rfl t
  rw [← h, fin_inv_inv]

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
