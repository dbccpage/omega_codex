import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Part08
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TestFunctions.RankOneSystem
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.IntegralFunctionsConstant
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.NormReciprocity.NormUnit
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.NormReciprocity.InverseCongruence
import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.PositiveOrder
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
open FunctionFieldLFunctionRoots₂ FunctionFieldLFunctionRoots
theorem exists_place_mem₂ {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} (h : IsAdmissibleCurveCoordinates C ka S)
    (x : B.HPlace ka K) : ∃ m : B.HPlace ka K, m.1 ∈ S := by
  obtain ⟨-, -, _, hK, -, h1, -⟩ := h
  by_contra h0
  push Not at h0
  have h2 : Algebra.adjoin ka (Set.range C.t) ≤ ⊥ := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    exact asCst_holds ka K hK _ fun V => (h1 V.1 (h0 V)).1 i)
  obtain ⟨t, ht⟩ := (base_holds ka K hK).1 x
  obtain ⟨b, hb, c, -, hc, e⟩ := (h1 x.1 (h0 x)).2 t ((x.1.valuation_le_one_iff _).1 ht.1.le)
  obtain ⟨k, rfl⟩ := Algebra.mem_bot.1 (h2 hb)
  have e1 := congrArg x.1.valuation e
  rw [map_mul, hc, mul_one] at e1
  by_cases hk : k = 0
  · exact ne_zero_of_isUnif₂ x t ht (by simpa [hk] using e1)
  · exact ht.1.ne (e1.trans (valuation_algebraMap_const_eq_one₄ x k hk))
theorem productFormula_mu_implication_holds : MuOf := by
  intro h7 l _ ka K _ _ _ C hp S _ _ ok hl _ T j ze hze
  have ⟨_, hq, _, hK, hS, _⟩ := ok
  have hc : CharP ka C.p := charP_of_card_eq_prime_pow₂ (ka := ka) C.p C.f hp.out hq
  have hN : C.p ^ j ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  let M : Finset (B.HPlace ka K) := (hS.preimage Subtype.val_injective.injOn).toFinset
  have hM : ∀ x, x ∈ M ↔ x.1 ∈ S := fun x => Set.Finite.mem_toFinset _
  choose! u hu using fun x (hx : x ∈ T) => IsUnit.of_pow_eq_one (hze x hx).2 hN
  choose! et ho hj hI hF using fun x (hx : x ∈ T) => h7 l C.p ka K ⟨hp.out, hl, ‹_›, hc, hK⟩ M T x j (u x)⁻¹
    ((exists_place_mem₂ ok x).imp fun m hm => (hM m).2 hm) (Finset.disjoint_left.2 fun z hz h => (hze z hz).1 ((hM z).1 h)) hx
    (by rw [inv_pow, inv_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, hu x hx]; exact (hze x hx).2)
  let E : GK K →* (PadicAlgCl l)ˣ := ∏ x ∈ T, et x
  have hE : ∀ g, E g = ∏ x ∈ T, et x g := fun g => MonoidHom.finsetProd_apply _ _ _
  have hEj : ∀ g, E g ^ C.p ^ j = 1 := fun g => by
    rw [hE, ← Finset.prod_pow]; exact Finset.prod_eq_one fun x hx => hj x hx g
  have hct : ∀ x ∈ T, Continuous (et x) := fun x hx => continuous_of_continuousAt_one _
    ((continuousAt_const (y := (1 : (PadicAlgCl l)ˣ))).congr
      (Filter.mem_of_superset ((ho x hx).mem_nhds (one_mem _)) fun g hg => (MonoidHom.mem_ker.1 hg).symm))
  have hEc : Continuous E := (continuous_finsetProd T hct).congr fun g => (hE g).symm
  let ρ : ConstantExtensionFixingSubgroup C 1 →* GL (Fin 1) (PadicAlgCl l) := (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp (E.comp (ConstantExtensionFixingSubgroup C 1).subtype)
  have hρ : ∀ g a b, (ρ g).val a b = E g := fun g a b => by
    rw [Subsingleton.elim a b]; simp [ρ, Matrix.GeneralLinearGroup.scalar]
  have hfin : {x : PadicAlgCl l | x ^ C.p ^ j = 1}.Finite := by
    simpa [Polynomial.IsRoot, sub_eq_zero] using
      Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hN) (1 : PadicAlgCl l))
  have := hfin.to_subtype
  refine ⟨⟨1, 1, le_rfl, ρ, fun a b => ?_, ⟨IntermediateField.adjoin _ {x : PadicAlgCl l | x ^ C.p ^ j = 1},
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun g a b => ?_⟩,
    fun s hs hb g hg => ?_⟩, rfl, rfl, fun g => ?_, fun x hx => ?_⟩
  · simp only [hρ]
    exact Units.continuous_val.comp (hEc.comp continuous_subtype_val)
  · rw [hρ]
    exact IntermediateField.subset_adjoin _ _ (by simpa using congrArg Units.val (hEj g))
  · show Matrix.GeneralLinearGroup.scalar (Fin 1) (E g) = 1
    rw [hE, Finset.prod_eq_one fun x hx => hI x hx g ⟨s, ⟨hs, fun ⟨z, hz, e⟩ => hb (e ▸ (hM z).1 hz)⟩, hg⟩, map_one]
  · show Matrix.GeneralLinearGroup.scalar (Fin 1) (E g) ^ _ = 1
    rw [← map_pow, hEj, map_one]
  · have h : ∃ g : ConstantExtensionFixingSubgroup C 1, ∃ s, below s = x.1 ∧ FrobAt (g : GK K) s := ⟨⟨_, TestFunctionLocalConstancy.gc_one ok _⟩, isFrobeniusOverPlace_chosenFrobenius hp.out hK x⟩
    refine (dif_pos h).trans ?_
    have e : (E (h.choose⁻¹ : ConstantExtensionFixingSubgroup C 1) : PadicAlgCl l) = ze x := by
      rw [Subgroup.coe_inv, map_inv, hE, Finset.prod_eq_single_of_mem x hx fun z hz hzx => by
        rw [hF z hz x hx _ h.choose_spec, if_neg hzx.symm], hF x hx x hx _ h.choose_spec, if_pos rfl, inv_inv, hu x hx]
    show (ρ h.choose⁻¹).val.charpoly.roots = _
    rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, hρ, e, roots_X_sub_C]

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
