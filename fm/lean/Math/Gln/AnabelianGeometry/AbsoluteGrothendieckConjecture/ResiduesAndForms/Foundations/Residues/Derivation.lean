import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.RationalPointResidues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.DiscretePlaces

noncomputable section

open Polynomial
open scoped Classical Differential

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section RatFun

variable {k : Type*} [Field k] [CharZero k]

theorem ratDeriv_intCast_eq_zero (n : ℤ) : ratDeriv (n : RatFunc k) = 0 := by
  rw [← map_intCast (algebraMap k[X] (RatFunc k)), ratDeriv_algebraMap_thm, derivative_intCast,
    map_zero]

theorem ratDeriv_zero_eq_zero : ratDeriv (0 : RatFunc k) = 0 := by
  rw [← map_zero (algebraMap k[X] (RatFunc k)), ratDeriv_algebraMap_thm, derivative_zero, map_zero]

theorem ratDeriv_one_eq_zero : ratDeriv (1 : RatFunc k) = 0 := by
  rw [← map_one (algebraMap k[X] (RatFunc k)), ratDeriv_algebraMap_thm, derivative_one, map_zero]

def ratFuncIntDerivation : @Derivation ℤ (RatFunc k) (RatFunc k) _ _ _ (Ring.toIntAlgebra _) _ _ :=
  letI : Algebra ℤ (RatFunc k) := Ring.toIntAlgebra _
  { toFun := ratDeriv
    map_add' := ratDeriv_add_thm
    map_smul' := fun n g => by
      rw [RingHom.id_apply, zsmul_eq_mul, zsmul_eq_mul, ratDeriv_mul_thm, ratDeriv_intCast_eq_zero]
      ring
    map_one_eq_zero' := ratDeriv_one_eq_zero
    leibniz' := fun a b => by
      change ratDeriv (a * b) = a * ratDeriv b + b * ratDeriv a
      rw [ratDeriv_mul_thm]
      ring }

@[instance_reducible]
def ratFuncDifferential : Differential (RatFunc k) := ⟨ratFuncIntDerivation⟩

theorem ratDeriv_algebraMap_const (c : k) : ratDeriv (algebraMap k (RatFunc k) c) = 0 := by
  rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k), ratDeriv_algebraMap_thm]
  simp

theorem exists_eq_algebraMap_of_ratDeriv_eq_zero {g : RatFunc k} (h : ratDeriv g = 0) :
    ∃ c : k, g = algebraMap k (RatFunc k) c := by
  have hco := g.isCoprime_num_denom
  have hD0 := g.denom_ne_zero
  have hmon : g.denom.Monic := g.monic_denom
  unfold ratDeriv at h
  rw [div_eq_zero_iff] at h
  rcases h with h | h
  · have h1 : derivative g.num * g.denom - g.num * derivative g.denom = 0 :=
      (map_eq_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).1 h
    have h2 : g.denom ∣ g.num * derivative g.denom :=
      ⟨derivative g.num, by linear_combination -h1⟩
    have h3 : g.denom ∣ derivative g.denom := hco.symm.dvd_of_dvd_mul_left h2
    have h4 : derivative g.denom = 0 := by
      by_contra hne
      have h5 := natDegree_le_of_dvd h3 hne
      by_cases h6 : g.denom.natDegree = 0
      · have : derivative g.denom = 0 := by
          rw [eq_C_of_natDegree_eq_zero h6, derivative_C]
        exact hne this
      · have h7 := natDegree_derivative_lt h6
        omega
    have h8 : g.denom = 1 := (Polynomial.Monic.natDegree_eq_zero hmon).1
      (derivative_eq_zero.1 h4)
    rw [h4, h8, mul_one, mul_zero, sub_zero] at h1
    have h9 := derivative_eq_zero.1 h1
    refine ⟨g.num.coeff 0, ?_⟩
    rw [← RatFunc.num_div_denom g, h8, eq_C_of_natDegree_eq_zero h9, map_one, div_one,
      IsScalarTower.algebraMap_apply k k[X] (RatFunc k), Polynomial.algebraMap_apply]
    simp
  · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h)
      ((map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).2 hD0)

end RatFun

section FunField

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

def derivationOverConstants (D0 : Derivation ℤ F F)
    (hD : ∀ g : RatFunc k, D0 (algebraMap (RatFunc k) F g) =
      algebraMap (RatFunc k) F (ratDeriv g)) : Derivation k F F :=
  Derivation.mk'
    { toFun := D0
      map_add' := D0.map_add
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Algebra.smul_def, D0.leibniz,
          IsScalarTower.algebraMap_apply k (RatFunc k) F, hD, ratDeriv_algebraMap_const, map_zero,
          smul_zero, add_zero, smul_eq_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def] }
    (fun a b => D0.leibniz a b)

theorem existsUniqueExtendsRatFuncDeriv_thm : ∃! D : Derivation k F F, ExtendsRatFuncDeriv D := by
  let _ : Differential (RatFunc k) := ratFuncDifferential
  let d := Differential.differentialFiniteDimensional (RatFunc k) F
  have hd : DifferentialAlgebra (RatFunc k) F := Differential.differentialAlgebraFiniteDimensional
  have hD : ∀ g : RatFunc k, d.deriv (algebraMap (RatFunc k) F g) =
      algebraMap (RatFunc k) F (ratDeriv g) := fun g => hd.deriv_algebraMap g
  refine ⟨derivationOverConstants d.deriv hD, fun g => hD g, ?_⟩
  intro D hDx
  let U := Differential.uniqueDifferentialAlgebraFiniteDimensional (F := RatFunc k) (K := F)
  have hDA : @DifferentialAlgebra (RatFunc k) F _ _ _ _ ⟨D.restrictScalars ℤ⟩ :=
    @DifferentialAlgebra.mk (RatFunc k) F _ _ _ _ ⟨D.restrictScalars ℤ⟩ (fun g => hDx g)
  have e3 := (U.uniq ⟨⟨D.restrictScalars ℤ⟩, hDA⟩).trans (U.uniq ⟨d, hd⟩).symm
  have e4 := congrArg (fun s => s.1.deriv) e3
  ext f
  have e5 := congrArg (fun D' : Derivation ℤ F F => D' f) e4
  exact e5

theorem extendsRatFuncDeriv_dx : ExtendsRatFuncDeriv (dx k F) := by
  have h : ∃ D : Derivation k F F, ExtendsRatFuncDeriv D := (existsUniqueExtendsRatFuncDeriv_thm (k := k) (F := F)).exists
  unfold dx
  rw [dif_pos h]
  exact h.choose_spec

theorem isAlgebraic_of_dx_eq_zero {t : F} (h : dx k F t = 0) : IsAlgebraic k t := by
  let _ : Differential (RatFunc k) := ratFuncDifferential
  let _ : Differential F := ⟨(dx k F).restrictScalars ℤ⟩
  have : DifferentialAlgebra (RatFunc k) F := ⟨fun g => extendsRatFuncDeriv_dx g⟩
  have hint : IsIntegral (RatFunc k) t := Algebra.IsIntegral.isIntegral t
  set m := minpoly (RatFunc k) t with hm
  have hmon : m.Monic := minpoly.monic hint
  have hder := Differential.deriv_aeval_eq t m
  have ht' : t′ = 0 := h
  rw [minpoly.aeval, ht', mul_zero, add_zero] at hder
  have hz : aeval t (Differential.mapCoeffs m) = 0 := by
    rw [← hder]; exact Derivation.map_zero _
  have hcoef : ∀ i, (m.coeff i)′ = 0 := by
    have hlt : (Differential.mapCoeffs m).degree < m.degree := by
      rw [degree_eq_natDegree hmon.ne_zero, degree_lt_iff_coeff_zero]
      intro i hi
      rw [Differential.coeff_mapCoeffs]
      rcases eq_or_lt_of_le hi with hi | hi
      · rw [← hi, ← leadingCoeff, hmon.leadingCoeff]
        exact ratDeriv_one_eq_zero
      · rw [coeff_eq_zero_of_natDegree_lt hi]
        exact ratDeriv_zero_eq_zero
    have h0 := eq_zero_of_dvd_of_degree_lt (minpoly.dvd (RatFunc k) t hz) hlt
    intro i
    have := congrArg (fun p => p.coeff i) h0
    simpa using this
  have hlift : m ∈ lifts (algebraMap k (RatFunc k)) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_ratDeriv_eq_zero (hcoef i)
    exact ⟨c, hc.symm⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hlift hmon
  refine ⟨q, hqm.ne_zero, ?_⟩
  rw [← aeval_map_algebraMap (RatFunc k), hq]
  exact minpoly.aeval _ _

theorem not_valuation_lt_one_of_isAlgebraic (V : Place k F) {t : F} (ht0 : t ≠ 0)
    (halg : IsAlgebraic k t) : ¬ V.1.valuation t < 1 := by
  intro hlt
  have hint : IsIntegral k t := halg.isIntegral
  set q := minpoly k t with hq
  have hq0 : q.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint ht0
  have hev : aeval t q = 0 := minpoly.aeval k t
  rw [aeval_eq_sum_range, Finset.sum_range_succ'] at hev
  have hsum : V.1.valuation (∑ i ∈ Finset.range q.natDegree, q.coeff (i + 1) • t ^ (i + 1)) < 1 := by
    apply Valuation.map_sum_lt _ one_ne_zero
    intro i _
    rw [Algebra.smul_def, map_mul, map_pow]
    have h1 : V.1.valuation (algebraMap k F (q.coeff (i + 1))) ≤ 1 :=
      (V.1.valuation_le_one_iff _).2 (V.2.1 _)
    have h2 : V.1.valuation t ^ (i + 1) < 1 := pow_lt_one₀ zero_le hlt (by omega)
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) h2
  have hc : algebraMap k F (q.coeff 0) = -(∑ i ∈ Finset.range q.natDegree,
      q.coeff (i + 1) • t ^ (i + 1)) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa [Algebra.smul_def] using hev
  have hc1 : V.1.valuation (algebraMap k F (q.coeff 0)) < 1 := by
    rw [hc, Valuation.map_neg]; exact hsum
  have hinv : V.1.valuation (algebraMap k F (q.coeff 0)⁻¹) ≤ 1 :=
    (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h1 : V.1.valuation (algebraMap k F (q.coeff 0) * algebraMap k F (q.coeff 0)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hq0, map_one, map_one]
  rw [map_mul] at h1
  have := lt_of_le_of_lt (mul_le_of_le_one_right' hinv) hc1
  rw [h1] at this
  exact lt_irrefl _ this

theorem exists_isUnif_thm (V : Place k F) : ∃ t : F, IsUnif V t :=
  cutex_exists_isUnif V

theorem dx_ne_zero_of_uniformiser (V : Place k F) {t : F} (ht : IsUnif V t) : dx k F t ≠ 0 :=
  fun h => not_valuation_lt_one_of_isAlgebraic V ht.1 (isAlgebraic_of_dx_eq_zero h) ht.2.1

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
