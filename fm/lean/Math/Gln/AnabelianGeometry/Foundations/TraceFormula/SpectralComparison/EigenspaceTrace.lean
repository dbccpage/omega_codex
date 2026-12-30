import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.EigenspacePreserved
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.TwistVanishing
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function Cv.WhittakerUnfolding
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]
variable {X : Ce ka K} {D : WeightData ka K Om k} {Φ Ψ φ : ExtendedMatrixFamily X k → Om} {N' : B.HDiv X.kb X.L}
variable {sq : Om}

theorem exists_cuspFormSpan_le_iSup_heckeEigenspace [CharZero Om] (cl : B2.FiniteCuspDataOfLevel) (h : E0) {gen K0 om ψ} (F : IsGlobalCharacterFrame X.kb X.L Om gen K0 om ψ) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (hD : D.IsValidWeightData) (hN : 0 ≤ N') (hs : sq ^ 2 = Nat.card X.kb) :
    ∃ (n : ℕ) (A : Fin n → Sat X.kb X.L Om), (∀ i, Cusp k sq (Pl' N'.support) (A i) ∧ HeckeEigenspace X D N' sq (A i) ≠ ⊥) ∧ (∀ i i', (∀ V, N' V = 0 → A i V = A i' V) → i = i') ∧
      Module.Finite Om (CuspFormSpan X D N' fun _ => True) ∧ CuspFormSpan X D N' (fun _ => True) ≤ ⨆ i, HeckeEigenspace X D N' sq (A i) := by
  have := hX.1
  have hB := FunctionFieldLFunctionRoots.base_holds _ _ hX.2.2.1
  have b0 := period_pos₂ hX hk hD
  have z := ad_az_and_isDeg_az h hX hD 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨n, f, f', A, E, -, h1, h2, h3⟩ := cl _ _ Om gen K0 om ψ k F sq N' D.b (az X D 1) hs hN b0 z.1 (az_mem_center 1) (by simpa using z.2)
  have ne : ∀ i, ∃ g, IsAdelicFamily g ∧ f i g ≠ 0 := fun i => by
    by_contra! H
    have := h1 i i
    rw [if_pos rfl] at this
    exact zero_ne_one (Eq.trans (Finset.sum_eq_zero fun d _ => finsum_eq_zero_of_forall_eq_zero fun c => finsum_eq_if.trans (ite_eq_right_iff.2 fun e => by simp [H _ e.1])).symm this)
  let v : Fin n → ExtendedMatrixFamily X (k + 1) → Om := fun i g => if IsAdelicFamily g then f i g else 0
  have hv : ∀ i, v i ∈ HeckeEigenspace X D N' sq (A i) := fun i => mem_cuspFormSpan_of_isPeriodicCuspForm ⟨affineSimpleCoord_congr hB (HeckeRootBoundMain.isC0_of_isFiniteOrderCuspForm₂ (h3 i).1) fun g hg => if_pos hg, fun g hg => if_neg hg,
    fun g => if_ctx_congr (ad_mul_iff' z.1) (fun e => ((h3 i).2.2.1 g e).1) fun _ => rfl⟩ fun V hV => ⟨((h3 i).2.2.2 V hV).1.1, fun m t ht g hg => by
      simp only [v, hg, ad_mul hg (ad_single _ _), if_true]
      exact ((h3 i).2.2.2 V hV).1.2 m t ht g hg⟩
  have le : CuspFormSpan X D N' (fun _ => True) ≤ Submodule.span Om (Set.range v) := fun φ a => by
    have a := isPeriodicCuspForm_of_mem_cuspFormSpan hN a
    obtain ⟨c, hc⟩ := h2 φ a.1 fun g _ => a.2.2 g
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨c, funext fun g => ?_⟩
    by_cases e : IsAdelicFamily g
    · simp [v, e, hc g e]
    · simp [v, e, a.2.1 g e]
  let Q := Quotient (Setoid.ker fun i (V : {V // N' V = 0}) => A i V)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  refine ⟨m, fun j => A (e.symm j).out, fun j => ⟨⟨hk, f (e.symm j).out, N', (h3 _).1, ne _, fun V hV => ?_⟩, fun b => ?_⟩, fun i j H => ?_, ?_, le.trans (Submodule.span_le.2 ?_)⟩
  · have : N' V = 0 := by_contra fun e => hV ⟨V, Finsupp.mem_support_iff.2 e, rfl⟩
    exact ⟨this, ((h3 _).2.2.2 V this).1⟩
  · obtain ⟨g, p, q⟩ := ne (e.symm j).out
    exact q ((if_pos p).symm.trans (congrFun ((Submodule.eq_bot_iff _).1 b _ (hv _)) g))
  · exact e.symm.injective (Quotient.out_equiv_out.1 (funext fun V => H V.1 V.2))
  · have := FiniteDimensional.span_of_finite Om (Set.finite_range v)
    exact Submodule.finiteDimensional_of_le le
  · rintro _ ⟨i, rfl⟩
    refine Submodule.mem_iSup_of_mem (e (Quotient.mk _ i)) ?_
    beta_reduce
    rw [e.symm_apply_apply, es_congr_of_eq_off_support X D N' sq (A' := A i) fun V hV => congrFun (Quotient.mk_out (s := Setoid.ker fun i (V : {V // N' V = 0}) => A i V) i) ⟨V, hV⟩]
    exact hv i

theorem spectralEigenspaceTrace_of_premises : ClosureApproximationDescent → BaseChangeAuxiliaryClaim → B2.FiniteCuspDataOfLevel → B2.CuspFormTwistsAndAdjoints → CuspFormsFiniteSupport → Diag → E0 → TwoPlaceOperatorRelation → S1 := by
  intro br kb cl tw _ _ h hE ka K _ _ _ X Om _ _ k hX hk _ D N' hD hP sq Ψ hs hΨ
  have := hX.1
  obtain ⟨gen, K0, om, ψ, F⟩ := exists_isGlobalCharacterFrame₂ (Om := Om) hX.2.2.1
  obtain ⟨hN, hN'⟩ := pullbackLevel_nonneg_and_eq_zero_iff h hX hD hP
  obtain ⟨n, A, h1, h2, fd, h3⟩ := exists_cuspFormSpan_le_iSup_heckeEigenspace (D := D) cl h F hX hk hD hN hs
  have kb := kb ka K X Om k hX hk ‹_› D N' hD hP
  obtain ⟨b, f, -⟩ := kb 0 [] Ψ hΨ (by simp)
  set Y := CuspFormSpan X D N' fun _ => True
  have le : ∀ A, HeckeEigenspace X D N' sq A ≤ Y := fun A φ a => mem_cuspFormSpan_of_isPeriodicCuspForm (isPeriodicCuspForm_of_mem_cuspFormSpan hN a) trivial
  have h4 : ∀ A' : Sat X.kb X.L Om, HeckeEigenspace X D N' sq A' ≠ ⊥ ↔ ∃ i, ∀ V, N' V = 0 → A' V = A i V := fun A' => by
    refine ⟨fun a => by_contra fun H => ?_, fun ⟨i, e⟩ => es_congr_of_eq_off_support X D N' sq e ▸ (h1 i).2⟩
    obtain ⟨p, p1, p2⟩ := exists_projector_eigenspace br tw F hk hs a Finset.univ A (fun i => (h1 i).2) fun i _ e => H ⟨i, e⟩
    exact a ((Submodule.eq_bot_iff _).2 fun φ c => (p1 φ c).symm.trans
      ((iSup_le (a := LinearMap.ker p) fun i => p2 i (Finset.mem_univ _)) (h3 (le _ c))))
  refine ⟨n, A, fun i => (h1 i).1, h4, h2, fun r l Φ hl hΦ => ?_⟩
  choose p p1 p2 using fun i => exists_projector_eigenspace br tw F hk hs (h1 i).2 (Finset.univ.erase i) A (fun i => (h1 i).2) fun j c e => Finset.ne_of_mem_erase c (h2 _ _ e).symm
  replace p2 := fun i j (e : j ≠ i) => p2 i j (Finset.mem_erase.2 ⟨e, Finset.mem_univ _⟩)
  have p3 : ∀ i, ∀ φ ∈ Y, p i φ ∈ HeckeEigenspace X D N' sq (A i) := fun i φ c => (iSup_le (a := (HeckeEigenspace X D N' sq (A i)).comap (p i)) fun j φ c => by
    rw [Submodule.mem_comap]
    by_cases e : j = i
    · subst e; rwa [p1 _ _ c]
    · rw [p2 i j e φ c]; exact zero_mem _) (h3 c)
  have p4 : ∀ φ ∈ Y, (∑ i, p i) φ = φ := fun φ c => (iSup_le (a := LinearMap.eqLocus (∑ i, p i) LinearMap.id) fun j φ c => by
    show _ = φ
    rw [LinearMap.sum_apply, Finset.sum_eq_single j (fun i _ e => p2 i j e.symm φ c) (by simp), p1 _ _ c]) (h3 c)
  have r1 : ∀ φ ∈ Y, KernelOperatorEnd f φ ∈ Y := fun φ a => mem_cuspFormSpan_of_isPeriodicCuspForm (isPeriodicCuspForm_operator h hX hk hP b f (isPeriodicCuspForm_of_mem_cuspFormSpan hN a)) trivial
  have key : ∀ l : List (P X.kb X.L × ℤ), (∀ a ∈ l, a.2 ≠ 0 ∧ N' a.1 = 0) → ∀ φ ∈ Y, ∀ g, IsAdelicFamily g →
      Rop X N' (kr l Φ) φ g = ∑ i, (l.map (ev k sq (A i))).prod * p i (KernelOperatorEnd f φ) g := fun l hl φ a => by
    have G := isPeriodicCuspForm_of_mem_cuspFormSpan hN a
    induction l with
    | nil =>
      intro g hg
      refine (Rop_eq_Rop_of_isShiftedBaseKernel h br hX hk hD hP hΦ hΨ b G hg).trans ((congrFun (p4 _ (r1 φ a)) g).symm.trans ?_)
      simp
    | cons x l ih =>
      intro g hg
      have hl' := fun b hb => hl b (List.mem_cons_of_mem x hb)
      obtain ⟨c, d⟩ := hl x (by simp)
      rw [((kb r l Φ hΦ hl').2.2.2 φ x.1 x.2 g (invariant_of_isC0 G.1) d hg).2, hk_congr_on_fj_support (φ' := fun g => ∑ i, (l.map (ev k sq (A i))).prod * p i (KernelOperatorEnd f φ) g) (g' := g)
        fun c _ => ih hl' _ (ad_mul hg (ad_single _ _)), hk_sum_mul (finite_cosets_fj_ne_zero hE F k _ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have m := p3 i _ (r1 φ a)
      rw [hk_eq_ev_mul_of_eigAt hE F d (isPeriodicCuspForm_of_mem_cuspFormSpan hN m).1.2.2.1 (A := A i) hs c (eigAt_of_mem_span br F hk (card_eq_of_heckeEigenspace_ne_bot (h1 i).2 d) (fun φ a => a.2.2.2 _ d) m) hg,
        List.map_cons, List.prod_cons]
      ring
  let q : ∀ i, Y →ₗ[Om] HeckeEigenspace X D N' sq (A i) := fun i => (p i ∘ₗ KernelOperatorEnd f).restrict fun φ a => p3 i _ (r1 φ a)
  rw [trace_eq_linearMap_trace_of_agree (fun φ a => (isPeriodicCuspForm_of_mem_cuspFormSpan hN a).2.1) (∑ i, (l.map (ev k sq (A i))).prod • Submodule.inclusion (le (A i)) ∘ₗ q i) fun φ g hg => ?_, map_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have := Submodule.finiteDimensional_of_le (le (A i))
    rw [map_smul, smul_eq_mul, mul_comm, LinearMap.trace_comp_comm']
    congr 1
    by_cases e : ∀ φ ∈ HeckeEigenspace X D N' sq (A i), KernelOperatorEnd f φ ∈ HeckeEigenspace X D N' sq (A i)
    · exact (trace_eq_linearMap_trace_of_agree (fun φ a => (isPeriodicCuspForm_of_mem_cuspFormSpan hN a).2.1) _ fun φ g _ => congrFun (p1 i _ (e _ φ.2)) g).symm
    · obtain ⟨A', H⟩ := periodicCuspOperator_maps_eigenspace (sq := sq) h br F hX hk hD hP hΨ b f (A i)
      obtain ⟨j, c⟩ := (h4 A').1 fun z => e fun φ a => bot_le (a := HeckeEigenspace X D N' sq (A i)) (z ▸ H φ a)
      rw [es_congr_of_eq_off_support X D N' sq c] at H
      rw [show q i ∘ₗ Submodule.inclusion (le (A i)) = 0 from LinearMap.ext fun φ => Subtype.ext (p2 i j (fun z => e (z ▸ H)) _ (H _ φ.2)), map_zero]
      refine Eq.symm (dif_neg fun ⟨T, hT⟩ => e fun φ a => ?_)
      convert (T ⟨φ, a⟩).2 using 1
      funext g
      by_cases hg : IsAdelicFamily g
      · exact (hT ⟨φ, a⟩ g hg).symm
      · exact ((isPeriodicCuspForm_of_mem_cuspFormSpan hN (H φ a)).2.1 g hg).trans ((isPeriodicCuspForm_of_mem_cuspFormSpan hN (T ⟨φ, a⟩).2).2.1 g hg).symm
  · rw [key l (fun a ha => ⟨(hl.2 a ha).1, (hN' _).2 (hl.2 a ha).2⟩) _ φ.2 g hg]
    simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]; rfl
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
