import Gln.ForMathlib.CatZeroCone.FiniteSum
import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Main
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.HarderNarasimhan.Defs
later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone EuclideanCone.Ultralimit ModP Filter Topology
  ParabolicBundle
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FastGrowingBounds

def dyadicScale (k : ℕ) : ℝ≥0 := 2 ^ k

theorem one_le_dyadicScale (k : ℕ) : 1 ≤ dyadicScale k := one_le_pow₀ one_le_two

theorem dyadicScale_pos (k : ℕ) : 0 < dyadicScale k := pow_pos two_pos k

instance (k : ℕ) : NeZero (dyadicScale k) := ⟨(dyadicScale_pos k).ne'⟩

theorem tendsto_dyadicScale_hyperfilter : Tendsto (fun k => (dyadicScale k : ℝ)) (hyperfilter ℕ) atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).mono_left Nat.hyperfilter_le_atTop

end FastGrowingBounds

open FastGrowingBounds

namespace ParabolicBundle

variable {K : Type} [Field K] {M : RankModule K} {ι : Type} {ν : ι ↪ OnePoint K}
  {ξ : ι → FiltrationUltralimit M} {D : ℕ → ParabolicStructure M ι}

instance : WeightCone K M (FiltrationUltralimit M) where
  scale := dyadicScale
  scale_pos := dyadicScale_pos
  tendsto_scale := tendsto_dyadicScale_hyperfilter
  toUltralimit := id
  isConeEmbedding_toUltralimit := ⟨fun _ _ => rfl⟩

variable [Infinite K]

theorem LimitBundleFiltration.fibre_eq_limitFibre
    (ω : LimitBundleFiltration (FiltrationUltralimit M)) (s : OnePoint K) :
    ω.fibre s = ω.limitFibre s :=
  LimitBundleFiltration.fibre_eq_of_limitFibre_eq rfl

theorem IsIntegralApproximation.represents_harderNarasimhanAt [Fintype ι]
    (h : IsIntegralApproximation ν ξ D) (s : OnePoint K) :
    Represents (fun k => (dyadicScale k)⁻¹ • (D k).harderNarasimhanAt s) (harderNarasimhanFibre ν ξ s) := by
  simpa only [harderNarasimhanFibre, LimitBundleFiltration.fibre_eq_limitFibre] using!
    h.represents_limitFibre s

end ParabolicBundle

variable {F : Type} [Field F] [NumberField F]

variable (F) in
structure FiltrationCone extends AdelicModel F

instance : CoeSort (FiltrationCone F) (Type 1) := ⟨(FiltrationUltralimit ·.M)⟩
