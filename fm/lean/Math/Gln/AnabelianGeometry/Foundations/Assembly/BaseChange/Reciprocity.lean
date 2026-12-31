import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.SumsInFreeVariables
import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Basic
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.CuspFormsGL1
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.IdeleRayGroup.Main
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.ComapNeTop
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open HE B2 Cv
theorem mem_galoisSubgroup_level_one {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} (h : IsAdmissibleCurveCoordinates C ka S) (g : GK K) : g ∈ ConstantExtensionFixingSubgroup C 1 := by
  have := h.2.2.1
  have := Fintype.ofFinite ka
  rw [ConstantExtensionFixingSubgroup, mem_fixingSubgroup_iff]
  intro x hx
  have hq : Fintype.card ka = C.p ^ (C.f * 1) := by rw [← Nat.card_eq_fintype_card, h.2.1, mul_one]
  have hne := FiniteField.X_pow_card_sub_X_ne_zero ka (Fintype.one_lt_card (α := ka))
  have hs : (Polynomial.X ^ Fintype.card ka - Polynomial.X : Polynomial ka).Splits := by
    rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq ka Fintype.one_lt_card]; rfl
  obtain ⟨c, rfl⟩ := hs.mem_range_of_isRoot hne (i := algebraMap ka (Cl K)) (x := x) (by
    simpa [Polynomial.IsRoot, hq, sub_eq_zero, Fx] using hx)
  exact g.commutes (algebraMap ka K c)
theorem exists_cusp_rank_one_satake_eq (rc : ProductFormulaTraceTheory.Rec) {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} (ok : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p)
    (sq : PadicAlgCl l) (W : Sys C l S) (c1 : W.c = 1) (d1 : W.d = 1) (hf : (Set.range fun g => Matrix.GeneralLinearGroup.det (W.ρ g)).Finite) {S' : ValuationSubringSet K} (hS : S ⊆ S') :
    ∃ A, Cusp 1 sq S' A ∧ ∀ V : P ka K, V.1 ∉ S' → W.sat ka V = A V := by
  obtain ⟨c, d, hc, ρ, cont, fin, unr⟩ := W
  subst c1 d1
  have := ok.2.2.1
  have := Fintype.ofFinite ka
  have := Fact.mk ok.1
  have : CharP ka C.p := charP_of_card_eq_prime_pow (f := C.f) (by rw [← ok.2.1, Nat.card_eq_fintype_card])
  have hK := ok.2.2.2.1
  have hB := FunctionFieldLFunctionRoots.base_holds ka K hK
  choose t ht using hB.1
  let pi : P ka K → Kˣ := fun V => Units.mk0 (t V) fun h => B.Voc_unif_ne_zero V (ht V) (by simp [h])
  let i : GK K →* ConstantExtensionFixingSubgroup C 1 := (MonoidHom.id _).codRestrict _ (mem_galoisSubgroup_level_one ok)
  let et : GK K →* (PadicAlgCl l)ˣ := (Matrix.GeneralLinearGroup.det.comp ρ).comp i
  obtain ⟨M, hM⟩ := (ok.2.2.2.2.1.preimage (f := fun V : P ka K => V.1) Subtype.val_injective.injOn).exists_finset_coe
  have hM' : ∀ V, V ∈ M ↔ V.1 ∈ S := fun V => by rw [← Finset.mem_coe, hM]; rfl
  obtain ⟨f, ch, h1, h2, -, -, h3⟩ := rc l C.p ka K ⟨ok.1, hl, ‹_›, ‹_›, hK⟩ pi M et⁻¹ ht (by
      have ce : Continuous fun g => (et g : PadicAlgCl l) := by
        simpa [et, Function.comp_def] using (cont 0 0).comp (show Continuous i from continuous_id.subtype_mk _)
      convert ((hf.image Units.val).subset (Set.sdiff_subset (t := {1}))).isClosed.isOpen_compl.preimage ce using 1
      ext g
      have : (et g : PadicAlgCl l) ∈ Units.val '' Set.range fun g => Matrix.GeneralLinearGroup.det (ρ g) := ⟨_, ⟨_, rfl⟩, rfl⟩
      simp [this, -Set.mem_image])
    fun s hs h g hg => by
      simp [et, unr s hs (fun e => h ⟨below s, FunctionFieldLFunctionRoots.constantsMemValuationRing_holds ka K _, FunctionFieldLFunctionRoots.cComapNeTop_holds K K s hs⟩ ((hM' _).2 e) rfl) (i g) hg]
  obtain ⟨⟨f0, ⟨n, n0, hn⟩, a, b⟩, -⟩ := h1
  have nf : ∀ V : P ka K, V.1 ∉ S' → V ∉ f.support := fun V hV e => hV (hS ((hM' _).1 (h2 e)))
  refine ⟨_, RayClassCharacters.cusp_one_chS_of_isOfFinOrder hB sq (pi := pi) ht f0 ((ry_iff_Hf_le_ker f ch).2 (sup_le ((Subgroup.closure_le _).2 a) b))
    (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, MonoidHom.ext hn⟩) fun V hV => Finsupp.notMem_support_iff.1 (nf V hV), fun V hV => ?_⟩
  have e : ∃ g : ConstantExtensionFixingSubgroup C 1, ∃ s, below s = V.1 ∧ FrobAt (g : GK K) s := ⟨i _, FunctionFieldLFunctionRoots.isFrobeniusOverPlace_chosenFrobenius ok.1 hK V⟩
  rw [Sys.sat, dif_pos e, chS, ← h3 V (nf V hV) _ e.choose_spec, Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq, Polynomial.roots_X_sub_C,
    MonoidHom.inv_apply, ← map_inv]
  exact congrArg _ (Matrix.det_unique _).symm
end PadicSections.G.FunctionFieldLanglands
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange

theorem constantExtension_reciprocity_of_productFormula : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.Rec → PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange.Rec := by
  intro rc l _ ka K _ _ _ C _ S j sq ok hl hs W c1 d1 hf
  obtain ⟨A, ⟨a0, f, N, a1, a2, a3⟩, b⟩ := exists_cusp_rank_one_satake_eq rc ok hl sq W c1 d1
    ((hf.image Matrix.GeneralLinearGroup.det).subset (by rintro _ ⟨g, rfl⟩; exact ⟨_, ⟨g, rfl⟩, rfl⟩)) subset_rfl
  exact ⟨a0, f, N, a1, a2, fun V hV => b V hV ▸ a3 V hV⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
