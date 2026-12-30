import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.CuspFormsGL1
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.TwoSides
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.IdeleRayGroup.Main
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.CharacterTwist
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TestFunctions.RankOneSystem
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.ComapNeTop
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open HE B2 Cv
theorem exists_cusp_rank_one_satake_eq₂ (rc : ProductFormulaTraceTheory.Rec) {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} (ok : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p)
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
  let i : GK K →* ConstantExtensionFixingSubgroup C 1 := (MonoidHom.id _).codRestrict _ (TestFunctionLocalConstancy.gc_one ok)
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
theorem j6e_holds : J6e := by
  intro oc kc cs af w8 w1 l _ ka K _ _ _ C _ S j sq ok hl hs W c1 d1 hf v hv vp dv
  rcases d1.eq_or_lt with d1 | d1
  · obtain ⟨A, a, b⟩ := exists_cusp_rank_one_satake_eq₂ kc.1 ok hl sq W c1 d1.symm hf (Set.subset_insert v.1 S)
    exact ⟨1, fun _ => 1, fun _ => A, fun _ => 1, fun _ => a, fun V hV => by simp [Sat.tw, b V hV]⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ W.d from d1)
  obtain ⟨F, hF, rfl, rfl, fS, wo, fe⟩ := af l ka K C S j sq ok hl hs W k v c1 hk hf hv vp dv
  have : Algebra.IsAlgebraic ℚ HR.Qb := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, -⟩ := oc l j (IsAlgClosed.lift (R := ℚ) (M := ℂ) (S := HR.Qb)).toRingHom
  obtain ⟨N, φ, p0, p1, p2, p3⟩ := w1 ka K _ F k hF ⟨e⟩ _ wo (w8 ka K _ F k hF ⟨e⟩ _
    ((Nat.coprime_of_lt_prime (by omega) (by omega) vp)) wo fe)
  have := ok.2.2.1
  have hT : ∀ V : P ka K, V.1 ∈ insert F.v.1 S ↔ V ∈ F.T := fun V => by
    rw [AdditiveCharacterFrame.T, Finset.mem_insert, Set.mem_insert_iff, fS]; exact or_congr_left Subtype.ext_iff.symm
  obtain ⟨s, r, A, la, a, b⟩ := cs ka K _ _ _ _ _ (k + 2) hF.1 F.sq F.T (N • FunctionFieldLFunctionRoots.fD F.T) φ (W.sat ka) hF.2.2.2.2.2.2.2.1
    ⟨⟨nsmul_nonneg (Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.2 zero_le_one) _, fun g hg γ _ h hh => by
      rw [p2 _ h (WhittakerUnfolding.ad_mul (RayClassCharacters.ad_cst (FunctionFieldLFunctionRoots.base_holds ka K ok.2.2.2.1) γ) hg) hh, p1 g hg]⟩,
    fun V hV => ⟨by simp [FunctionFieldLFunctionRoots.fD, Finsupp.single_apply, hV], (WhittakerUnfolding.weightsAdmissible wo hV).2, p3 V hV⟩⟩ p0
  refine ⟨s, r, A, la, fun i => ?_, fun V hV => b V ((hT V).not.1 hV)⟩
  obtain ⟨a0, f, N', a1, a2, a3⟩ := a i
  exact ⟨a0, f, N', a1, a2, fun V hV => a3 V (val_mem_sS_iff_mem.not.2 ((hT V).not.1 hV))⟩
end PadicSections.G.FunctionFieldLanglands
