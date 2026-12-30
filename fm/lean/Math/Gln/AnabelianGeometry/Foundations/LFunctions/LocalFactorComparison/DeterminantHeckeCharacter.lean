import Gln.AnabelianGeometry.Foundations.LFunctions.LocalFactorComparison.Part06
import Gln.AnabelianGeometry.Foundations.TraceFormula.SatakeMatching.FrobeniusEigenvalues
import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.GoodPoints
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterTwists.ChangeOfChart
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.Supercuspidality
open HE B2 Cv Cv.GodementJacquetCoefficient
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime] {C : CoordinateChart K} {S S' : ValuationSubringSet K}
theorem chp (ok : IsAdmissibleCurveCoordinates C ka S) : CharP ka C.p := by
  have := ok.2.2.1
  have := Fintype.ofFinite ka
  have := Fact.mk ok.1
  exact charP_of_card_eq_prime_pow (f := C.f) (by rw [← ok.2.1, Nat.card_eq_fintype_card])
theorem sat_ex (ok : IsAdmissibleCurveCoordinates C ka S) (W : Sys C l S') (c1 : W.c = 1) (V : P ka K) : ∃ g : ConstantExtensionFixingSubgroup C W.c, FunctionFieldLFunctionRoots.IsFrobeniusOverPlace V g.1 ∧ W.sat ka V = (W.ρ g⁻¹).val.charpoly.roots := by
  have := ok.2.2.1
  have := chp ok
  have e : ∃ g : ConstantExtensionFixingSubgroup C W.c, ∃ s, below s = V.1 ∧ FrobAt (g : GK K) s := ⟨⟨_, c1 ▸ TestFunctionLocalConstancy.gc_one ok _⟩, FunctionFieldLFunctionRoots.isFrobeniusOverPlace_chosenFrobenius ok.1 ok.2.2.2.1 V⟩
  exact ⟨e.choose, e.choose_spec, dif_pos e⟩
theorem sat_card (ok : IsAdmissibleCurveCoordinates C ka S) (W : Sys C l S') (c1 : W.c = 1) (V : P ka K) : (W.sat ka V).card = W.d := by
  obtain ⟨g, -, e⟩ := sat_ex ok W c1 V
  rw [e, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
theorem sat_one (ok : IsAdmissibleCurveCoordinates C ka S) (W : Sys C l S') (c1 : W.c = 1) (d1 : W.d = 1) (V : P ka K) : W.sat ka V = {(W.sat ka V).prod} := by
  obtain ⟨a, e⟩ := Multiset.card_eq_one.1 ((sat_card ok W c1 V).trans d1)
  simp [e]
variable (C l S) in
def tr0 : Sys C l S := ⟨1, 1, le_rfl, 1, fun _ _ => continuous_const, ⟨⊥, inferInstance, fun g i j => by simp [Subsingleton.elim i j]⟩, fun _ _ _ _ _ => rfl⟩
theorem rt0 (g) : ((tr0 l C S).ρ g).val.charpoly.roots = {1} := by
  change (1 : Matrix (Fin 1) (Fin 1) (PadicAlgCl l)).charpoly.roots = _
  rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq, Polynomial.roots_X_sub_C]; simp
theorem satake_trivial_system_eq_singleton_one (ok : IsAdmissibleCurveCoordinates C ka S) (V : P ka K) : (tr0 l C S).sat ka V = {1} := by
  obtain ⟨g, -, e⟩ := sat_ex ok (tr0 l C S) rfl V
  rw [e, rt0]
theorem fin0 : (Set.range (tr0 l C S).ρ).Finite := (Set.finite_singleton 1).subset (by rintro _ ⟨g, rfl⟩; rfl)
theorem cst_tw (ok : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (av : FunctionFieldLanglands.PointsAndPlaces l ka C S) (mg : Mrg l C S) (dg : ∀ V : P ka K, V.deg ≠ 0) :
    ∃ W : Sys C l S, W.c = 1 ∧ W.d = 1 ∧ ∀ V : P ka K, V.1 ∉ S → W.sat ka V = {(C.p : PadicAlgCl l) ^ V.deg} := by
  have u1 : ‖(C.p : PadicAlgCl l)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] (PadicAlgCl l))]
    exact (PadicAlgCl.norm_extends l _).trans (Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out ok.1).2 hl))
  obtain ⟨R, c', d', -, -, H⟩ := mg.2.2 (tr0 l C S) _ S u1 subset_rfl 1
  refine ⟨R, c', d', fun V hV => ?_⟩
  have d1 := Nat.pos_of_ne_zero (dg V)
  obtain ⟨z, hz, s, a, b⟩ := av.2.1 V hV
  have e : (tr0 l C S).ev V.deg z = {1} := by
    have := (((av.2.2.2.2 (tr0 l C S)).1 _ d1 z hz).1 (one_dvd _)).1
    unfold Sys.ev at this ⊢
    split_ifs at this ⊢
    · exact rt0 _
    · exact absurd this zero_ne_one
  have := (av.2.2.2.2 R).2 c' _ d1 z hz
  rw [av_eq_powerSum ok _ _ a V b, Nat.div_self d1, Sys.tr, H _ d1 z hz, e, sat_one ok R c' d' V] at this
  rw [sat_one ok R c' d' V]
  simpa [psm] using this.symm
theorem exists_heckeCharacter_satake_prod (rc : ProductFormulaTraceTheory.Rec) (ok : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (W : Sys C l S) (c1 : W.c = 1) (hf : (Set.range fun g => Matrix.GeneralLinearGroup.det (W.ρ g)).Finite)
    {pi : P ka K → Kˣ} (ht : ∀ V, B.IsUnif V (pi V : K)) (un : ∀ V : P ka K, WhittakerUnfolding.IsUniformizerOfValuationSubring V.1 (pi V)) {M : Finset (P ka K)} (hM' : ∀ V, V ∈ M ↔ V.1 ∈ S) :
    ∃ N dt, IsFiniteOrderHeckeCharacter M pi N dt ∧ ∀ V ∉ M, ({(W.sat ka V).prod} : Multiset _) = chS pi dt V := by
  have sx := sat_ex ok W c1
  obtain ⟨c, d, hc, ρ, cont, fin, unr⟩ := W
  subst c1
  have := ok.2.2.1
  have := chp ok
  have hK := ok.2.2.2.1
  let i : GK K →* ConstantExtensionFixingSubgroup C 1 := (MonoidHom.id _).codRestrict _ (TestFunctionLocalConstancy.gc_one ok)
  let et : GK K →* (PadicAlgCl l)ˣ := (Matrix.GeneralLinearGroup.det.comp ρ).comp i
  obtain ⟨f, ch, h1, h2, -, -, h3⟩ := rc l C.p ka K ⟨ok.1, hl, ‹_›, ‹_›, hK⟩ pi M et⁻¹ ht (by
      have ce : Continuous fun g => (et g : PadicAlgCl l) :=
        ((continuous_matrix cont).matrix_det).comp (show Continuous i from continuous_id.subtype_mk _)
      convert ((hf.image Units.val).subset (Set.sdiff_subset (t := {1}))).isClosed.isOpen_compl.preimage ce using 1
      ext g
      have : (et g : PadicAlgCl l) ∈ Units.val '' Set.range fun g => Matrix.GeneralLinearGroup.det (ρ g) := ⟨_, ⟨_, rfl⟩, rfl⟩
      simp [this, -Set.mem_image])
    fun s hs h g hg => by
      simp [et, unr s hs (fun e => h ⟨below s, FunctionFieldLFunctionRoots.constantsMemValuationRing_holds ka K _, FunctionFieldLFunctionRoots.cComapNeTop_holds K K s hs⟩ ((hM' _).2 e) rfl) (i g) hg]
  obtain ⟨⟨f0, ⟨n, n0, hn⟩, a, b⟩, -⟩ := h1
  obtain ⟨N, hN⟩ := Finite.exists_le fun V : M => (f V).natAbs
  refine ⟨N, ch, ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, MonoidHom.ext hn⟩, a, fun x c d => b x (Subgroup.subset_closure ⟨c, fun V => (FunctionalEquationPowerSeries.order_ge_iff_uniformizer_zpow_dvd (ht V)).2 ?_⟩)⟩, fun V hV => ?_⟩
  · by_cases e : V ∈ M
    · have := hN ⟨V, e⟩
      exact uniformizerPowDvd_mono (un V) (d V e) (by dsimp only at this; omega)
    · rw [Finsupp.notMem_support_iff.1 (mt (@h2 V) e), dv0]
      exact sub_mem ((V.1.valuation_le_one_iff _).1 (c V).le) (one_mem _)
  · obtain ⟨g, g1, e⟩ := sx V
    rw [e, chS, ← h3 V (mt (@h2 V) hV) _ g1, ← Matrix.det_eq_prod_roots_charpoly, MonoidHom.inv_apply, ← map_inv]
    rfl
end PadicSections.G.FunctionFieldLanglands.Supercuspidality
