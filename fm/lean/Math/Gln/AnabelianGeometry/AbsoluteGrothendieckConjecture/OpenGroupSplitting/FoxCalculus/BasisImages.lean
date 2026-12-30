import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Statement

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}
variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {b : Fin R → V}
  {ab : F → Fin h → ℤ_[p]}

def basisAbelianImages (ab : F → Fin h → ℤ_[p]) (b : Fin R → V) : Fin R → Fin h → ℤ_[p] := fun r => ab (b r)

def pushedUniversalDerivation (hb : IsFreeProPBasis p V R b) (ab : F → Fin h → ℤ_[p]) (v : V) (r : Fin R) : padicIntMvPowerSeries p h :=
  binomialSubstRingHom (basisAbelianImages ab b) (padicFoxDerivative hb v r)

theorem ab_expand (hb : IsFreeProPBasis p V R b) (hab : ∀ i, IsHom p V fun y => ab y i) (v : V) :
    ab (v : F) = ∑ r, padicAbelianization hb v r • basisAbelianImages ab b r := by
  funext i
  rw [Finset.sum_apply]
  have := hom_eq_sum_mul_padicAbelianization hb (fun v : V => ab (v : F) i) (fun v w => (hab i).2 _ v.2 _ w.2)
    (fun k => (isLocallyConstant_toZModPow₃ k).comp_continuous (hab i).1.domRestrict) v
  rw [this]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem phi_θ (hb : IsFreeProPBasis p V R b) (hab : ∀ i, IsHom p V fun y => ab y i) (v : V) :
    binomialSubstRingHom (basisAbelianImages ab b) (binomialAbelianization hb v) = th p (ab (v : F)) := by
  rw [binomialAbelianization_apply, map_prod, ab_expand hb hab v, binomialMonomial_sum]
  exact Finset.prod_congr rfl fun r _ => substitution_onePlusXPow_eq_th_smul _ r _

theorem foxDerivativeVector_mul (hb : IsFreeProPBasis p V R b) (hab : ∀ i, IsHom p V fun y => ab y i) (v w : V) :
    pushedUniversalDerivation hb ab (v * w) = pushedUniversalDerivation hb ab v + th p (ab (v : F)) • pushedUniversalDerivation hb ab w := by
  funext r
  rw [pushedUniversalDerivation, padicFoxDerivative_crossed, map_add, map_mul, phi_θ hb hab]
  rfl

theorem foxDerivativeVector_basis (hb : IsFreeProPBasis p V R b) (j : Fin R) : pushedUniversalDerivation hb ab (b j) = Pi.single j 1 := by
  funext r
  rw [pushedUniversalDerivation, padicFoxDerivative_gen]
  rcases eq_or_ne r j with rfl | hr
  · simp
  · simp [Pi.single_eq_of_ne hr]

theorem foxDerivativeVector_one (hb : IsFreeProPBasis p V R b) : pushedUniversalDerivation hb ab 1 = 0 := by
  funext r
  rw [pushedUniversalDerivation, padicFoxDerivative_one]
  exact map_zero _

theorem isLocallyConstant_foxDerivativeVector_mod_pow (hb : IsFreeProPBasis p V R b) (k : ℕ) (r : Fin R) :
    IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (pushedUniversalDerivation hb ab v r) := by
  have hsub : padicSeriesMaximalIdeal p R ^ k ≤ (padicSeriesMaximalIdeal p h ^ k).comap (binomialSubstRingHom (basisAbelianImages ab b)) :=
    fun f hf => binomialSubstRingHom_mem_pow _ k hf
  have e : (fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (pushedUniversalDerivation hb ab v r)) =
      Ideal.quotientMap (padicSeriesMaximalIdeal p h ^ k) (binomialSubstRingHom (basisAbelianImages ab b)) hsub ∘
        fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p R ^ k) (padicFoxDerivative hb v r) := by
    funext v
    rw [Function.comp_apply, Ideal.quotientMap_mk]
    rfl
  rw [e]
  exact (padicFoxDerivative_lc hb k r).comp _

theorem abelianCoords_mul (hab : ∀ i, IsHom p V fun y => ab y i) {x y : F} (hx : x ∈ V) (hy : y ∈ V) :
    ab (x * y) = ab x + ab y := funext fun i => (hab i).2 x hx y hy

theorem abelianCoords_one (hab : ∀ i, IsHom p V fun y => ab y i) : ab (1 : F) = 0 := by
  have := abelianCoords_mul hab V.one_mem V.one_mem
  rw [mul_one] at this
  exact add_eq_left.mp this.symm

theorem isLocallyConstant_mk_binomialMonomial (hab : ∀ i, IsHom p V fun y => ab y i) (k : ℕ) :
    IsLocallyConstant fun v : V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (th p (ab (v : F))) := by
  simp only [mk_binomialMonomial]
  exact (isLocallyConstant_pi_fin (f := fun v : V => fun j => PadicInt.toZModPow k (ab (v : F) j))
    fun j => (isLocallyConstant_toZModPow₃ k).comp_continuous (hab j).1.domRestrict).comp (truncatedBinomialMonomial p h k)

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
