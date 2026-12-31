import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.MaximalCompactSubgroups
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
namespace ExistsKTypeSpace
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G GF)
open AutomorphicRepComparison (Fa)
open LocalHarmonicAnalysis.NumberFieldFlath (cA cA_jF_eq_self cA_jF_eq_one_of_ne mem_adelicCompact_iff_components jF_mem_KA_of_integral adelicGL_ext₃ ev_J)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem conj_finitePlaceInclusion (v : Pl K) (k₀ : G K n) (hk : k₀ ∈ StandardMaximalCompactAdelic K n) (k : GL (Fin n) (AdelicSymplecticBasics.Fv K v)) :
    k₀⁻¹ * finitePlaceEmbeddingGL v k * k₀ = finitePlaceEmbeddingGL v ((cA v k₀)⁻¹ * k * cA v k₀) := by
  refine adelicGL_ext₃ ?_ fun w => ?_
  · simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]
  · by_cases e : w = v
    · subst e; simp [cA_jF_eq_self]
    · simp [cA_jF_eq_one_of_ne e]
theorem sph_gen (v : Pl K) (f : Fa K n) (hf : IsSphericalAtPlace v f) (k₀ : G K n) (hk₀ : k₀ ∈ StandardMaximalCompactAdelic K n) (x y : G K n)
    (k : GL (Fin n) (AdelicSymplecticBasics.Fv K v)) (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) : f (x * (y * finitePlaceEmbeddingGL v k) * k₀) = f (x * y * k₀) := by
  have m := (mem_adelicCompact_iff_components.1 hk₀).2 v
  have e := congrFun (hf _ (mul_mem (mul_mem (inv_mem m) hk) m)) (x * y * k₀)
  rw [← conj_finitePlaceInclusion v k₀ hk₀ k] at e
  simp only [SymplecticTransfer.rt] at e
  rw [← e]
  congr 1
  group
theorem cont_gen (f : Fa K n) (hf : Continuous f) (F) (hF : F ∈ UnitaryWhittaker.CuspidalAdmissibility.CompactRestrictionSpan (StandardMaximalCompactAdelic K n) f) : Continuous F := by
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨⟨x, k⟩, rfl⟩ := h
    change Continuous fun κ : StandardMaximalCompactAdelic K n => f (x * κ.1 * k.1)
    exact hf.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  | zero => exact continuous_zero
  | add a b _ _ ha hb => exact ha.add hb
  | smul c a _ ha => exact ha.const_smul c
theorem left_gen (f : Fa K n) (F) (hF : F ∈ UnitaryWhittaker.CuspidalAdmissibility.CompactRestrictionSpan (StandardMaximalCompactAdelic K n) f) (k : StandardMaximalCompactAdelic K n) :
    (fun κ => F (k * κ)) ∈ UnitaryWhittaker.CuspidalAdmissibility.CompactRestrictionSpan (StandardMaximalCompactAdelic K n) f := by
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨⟨x, k₀⟩, rfl⟩ := h
    refine Submodule.subset_span ⟨(x * k.1, k₀), funext fun κ => ?_⟩
    simp [UnitaryWhittaker.CuspidalAdmissibility.translateOnCompact, mul_assoc]
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha
theorem right_gen (f : Fa K n) (F) (hF : F ∈ UnitaryWhittaker.CuspidalAdmissibility.CompactRestrictionSpan (StandardMaximalCompactAdelic K n) f) (k : StandardMaximalCompactAdelic K n) :
    (fun κ => F (κ * k)) ∈ UnitaryWhittaker.CuspidalAdmissibility.CompactRestrictionSpan (StandardMaximalCompactAdelic K n) f := by
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨⟨x, k₀⟩, rfl⟩ := h
    refine Submodule.subset_span ⟨(x, k * k₀), funext fun κ => ?_⟩
    simp [UnitaryWhittaker.CuspidalAdmissibility.translateOnCompact, SymplecticTransfer.rt, mul_assoc]
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha
theorem isSphericalKTypeSpace_of_isSphericalAtPlace (f : Fa K n) (v : Pl K) (hf : IsSphericalAtPlace v f) : IsSphericalKTypeSpace (UnitaryWhittaker.CuspidalAdmissibility.CompactRestrictionSpan (StandardMaximalCompactAdelic K n) f) v := by
  intro F hF κ κ' k hk e
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨⟨x, k₀⟩, rfl⟩ := h
    simp only [UnitaryWhittaker.CuspidalAdmissibility.translateOnCompact, SymplecticTransfer.rt, e]
    exact sph_gen v f hf k₀.1 k₀.2 x κ.1 k hk
  | zero => rfl
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]
theorem part1 (f : Fa K n) (hc : Continuous f) (hf : IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (G K n)) f) :
    ∃ T, GoodT T ∧ HasKTypesIn T f ∧ ∀ v, IsSphericalAtPlace v f → IsSphericalKTypeSpace T v := by
  refine ⟨UnitaryWhittaker.CuspidalAdmissibility.CompactRestrictionSpan (StandardMaximalCompactAdelic K n) f, ⟨UnitaryWhittaker.CuspidalAdmissibility.T_fd hf, cont_gen f hc, fun F hF k => left_gen f F hF k,
    fun F hF k => right_gen f F hF k⟩, fun a => Submodule.subset_span ⟨(a, 1), funext fun κ => ?_⟩,
    fun v h => isSphericalKTypeSpace_of_isSphericalAtPlace f v h⟩
  simp [UnitaryWhittaker.CuspidalAdmissibility.translateOnCompact, SymplecticTransfer.rt]
theorem coords {X Y : Type} (T : Submodule ℂ (Y → ℂ)) (hT : FiniteDimensional ℂ T) (F : X → Y → ℂ)
    (h : ∀ a, F a ∈ T) : ∃ (m : ℕ) (c : Fin m → X → ℂ) (e : Fin m → Y → ℂ), ∀ a y, F a y = ∑ j, e j y * c j a := by
  let b := Module.finBasis ℂ T
  refine ⟨_, fun j a => b.repr ⟨_, h a⟩ j, fun j => (b j).1, fun a y => ?_⟩
  have := congrArg (fun z : T => z.1 y) (b.sum_repr ⟨_, h a⟩)
  simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at this
  rw [← this]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _
theorem fin_of (T : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ)) (f : Fa K n) (hT : FiniteDimensional ℂ T) (h : HasKTypesIn T f) :
    IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (G K n)) f := by
  obtain ⟨m, c, e, H⟩ := coords T hT (fun (a : G K n) (κ : StandardMaximalCompactAdelic K n) => f (a * κ.1)) h
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range c)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range c)
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ : _ ≤ Submodule.span ℂ (Set.range c))
  rintro _ ⟨k, hk, rfl⟩
  have e' : SymplecticTransfer.rt k f = ∑ j, e j ⟨k, hk⟩ • c j := funext fun a => by
    rw [Finset.sum_apply]
    exact H a ⟨k, hk⟩
  change SymplecticTransfer.rt k f ∈ _
  rw [e']
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
theorem fix_of (T : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ)) (f : Fa K n) (h : HasKTypesIn T f) (v : Pl K) (hv : IsSphericalKTypeSpace T v) : IsSphericalAtPlace v f := by
  intro k hk
  funext g
  have := hv _ (h g) 1 ⟨finitePlaceEmbeddingGL v k, jF_mem_KA_of_integral hk⟩ k hk (by simp)
  simpa [SymplecticTransfer.rt] using this
theorem part3 (f : Fa K n) (U : Subgroup (GF K n)) (hU : IsOpen (U : Set (GF K n))) (hf : RankinSelbergTheory.Fix U f) :
    ∃ v, IsSphericalAtPlace v f := by
  obtain ⟨v, hv⟩ := (ev_J (K := K) (n := n) hU).exists
  refine ⟨v, fun k hk => funext fun g => ?_⟩
  have := hf _ (hv k hk) g
  rw [SymplecticTransfer.rt]
  exact this
end ExistsKTypeSpace
theorem exists_kType_space : ExistsKTypeSpace := fun _ K _ _ n =>
  ⟨fun f hc hf => ExistsKTypeSpace.part1 f hc hf, fun T f hT h => ⟨ExistsKTypeSpace.fin_of T f hT h, fun v hv => ExistsKTypeSpace.fix_of T f h v hv⟩,
    fun f U hU hf => ExistsKTypeSpace.part3 f U hU hf⟩
end IsobaricSumTheory
end
