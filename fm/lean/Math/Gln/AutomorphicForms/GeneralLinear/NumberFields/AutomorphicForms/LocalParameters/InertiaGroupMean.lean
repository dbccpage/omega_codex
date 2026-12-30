import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.StepStatements
import Gln.GaussianModel.QuaternionForms.LocalFactors.NewtonPotentialPoles
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Characters

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations QuaternionForms
open Automorphic (IsChar isChar_iff)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top

namespace Well
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

theorem deg_pos (v : Pl K) : 0 < primeDegreeK v := ArithmeticFunction.cardFactors_pos_iff_one_lt.2 (by
  have := (numberFieldPlaces_residueCard_holds K).1 v
  rw [q] at this
  exact_mod_cast this)

abbrev I (t : K →+* PadicAlgCl p) : Type := {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t}
def ι {t : K →+* PadicAlgCl p} (τ : I t) : CompletionLanglandsSubgroup t := ⟨(τ.1.1, 1), τ.2⟩
@[fun_prop] theorem continuous_ι {t : K →+* PadicAlgCl p} : Continuous (ι (t := t)) := by unfold ι; fun_prop
theorem deg_ι {t : K →+* PadicAlgCl p} (g : CompletionLanglandsSubgroup t) (τ : I t) : WeilGroup.deg (g * ι τ).1.1 = WeilGroup.deg g.1.1 :=
  (congrArg (WeilGroup.deg g.1.1 + ·) (Local.Fields.mem_inertia.1 τ.1.2)).trans (add_zero _)

theorem exists_mean {t : K →+* PadicAlgCl p} (o : IsOpen (CompletionLanglandsSubgroup t : Set (LG p))) : CompactSpace (I t) ∧ ∃ ν : Measure (I t), IsProbabilityMeasure ν ∧ ν.IsOpenPosMeasure ∧
    ∀ v F β, HasArtinLFactor t v F β → ∀ (g : CompletionLanglandsSubgroup t) (j : ℕ+), WeilGroup.deg g.1.1 = primeDegreeK v * j → ∫ τ, F (g * ι τ : CompletionLanglandsSubgroup t) ∂ν = (β.map (sp (q v) j g.1.2)).sum := by
  set S := {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t}
  have c : Continuous fun τ : WeilGroup.inertia p => ((τ.1, 1) : LG p) := by fun_prop
  have so : IsOpen S := o.preimage c
  have n : Measure.haar S ≠ 0 := so.measure_ne_zero _ ⟨1, (CompletionLanglandsSubgroup t).one_mem⟩
  have e := MeasurableEmbedding.subtype_coe so.measurableSet
  have := Measure.IsOpenPosMeasure.comap Measure.haar so.isOpenEmbedding_subtypeVal
  refine ⟨isCompact_iff_compactSpace.1 (((CompletionLanglandsSubgroup t).isClosed_of_isOpen o).preimage c).isCompact, (Measure.haar S)⁻¹ • Measure.haar.comap Subtype.val, ⟨?_⟩,
    Measure.isOpenPosMeasure_smul _ (by simp), fun v F β h g j hj => ?_⟩
  · rw [Measure.smul_apply, e.comap_apply, Subtype.coe_image_univ]
    exact ENNReal.inv_mul_cancel n (measure_ne_top _ _)
  · rw [← h.2 g g.2 j hj, setAverage_eq, integral_smul_measure, ← integral_subtype_comap so.measurableSet, ENNReal.toReal_inv]
    rfl

theorem re_eq_zero {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
    {f : X → ℂ} (c : Continuous f) (h : ∀ x, 0 ≤ (f x).re) (e : ∫ x, f x ∂ν = 0) (x : X) : (f x).re = 0 := by
  have c' := continuous_re.comp c
  have : ∫ x, (f x).re ∂ν = 0 := (integral_re (Factors.integrable ν c)).trans (by rw [e]; rfl)
  rw [integral_eq_zero_iff_of_nonneg h (Factors.integrable ν c')] at this
  exact congrFun ((c'.ae_eq_iff_eq ν continuous_zero).1 this) x

theorem exists_mul {t : K →+* PadicAlgCl p} {v : Pl K} (h : Deg t v) (g : CompletionLanglandsSubgroup t) (hg : 0 < WeilGroup.deg g.1.1) : ∃ j : ℕ+, WeilGroup.deg g.1.1 = primeDegreeK v * j := by
  obtain ⟨j, hj⟩ := h.1 g g.2
  have : 0 < j := pos_of_mul_pos_right (hj ▸ hg :) (by positivity)
  lift j to ℕ+ using this
  exact ⟨j, hj⟩

theorem isChar {M : Model} (L : M.LocRules K p) (t : K →+* PadicAlgCl p) {φ : M.H K → ℂ} {d : ℕ} (h : IsChar d φ) : IsChar d fun g : CompletionLanglandsSubgroup t => M.loc t φ g := by
  obtain ⟨J, hJ⟩ := L.hom t
  simp only [hJ]
  exact h.comp J.toMonoidHom J.continuous

end Well
end GeneralLinearForms.Local
