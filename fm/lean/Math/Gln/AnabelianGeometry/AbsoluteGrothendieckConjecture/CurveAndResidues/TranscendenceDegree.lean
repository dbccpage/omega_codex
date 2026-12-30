import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.AlgebraicIndependence
import Gln.ForMathlib.Compatibility.MemLp

open MvPolynomial

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ}

variable {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]
  [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
  {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y] {u : Y → Fin (d + 1) → HH}
  {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}


theorem curveAndResidues_lemma11 {F L : Type*} [Field F] [Field L] [Algebra F L]
    (E : IntermediateField F L) (S : Set E) :
    (E.val : E → L) '' S = Subtype.val '' S := by
  rw [IntermediateField.coe_val]

def curveAndResiduesDef1 {F L : Type*} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    (S : Set E) (T : Set L) (hST : Subtype.val '' S = T) :
    IntermediateField.adjoin F S ≃ₐ[F] IntermediateField.adjoin F T :=
  (IntermediateField.equivMap (IntermediateField.adjoin F S) E.val).trans
    (IntermediateField.equivOfEq (by rw [IntermediateField.adjoin_map, curveAndResidues_lemma11, hST]))

theorem curveAndResidues_lemma10 {F L : Type*} [Field F] [Field L] [Algebra F L]
    (E : IntermediateField F L) (S : Set E) (T : Set L) (hST : Subtype.val '' S = T) (z : E)
    (hz : IsAlgebraic (IntermediateField.adjoin F T) (z : L)) :
    IsAlgebraic (IntermediateField.adjoin F S) z := by
  exact IsAlgebraic.of_ringHom_of_comp_eq
    ((curveAndResiduesDef1 E S T hST).toRingEquiv.toRingHom) (E.val : E →+* L) hz
    (curveAndResiduesDef1 E S T hST).surjective E.val.injective (RingHom.ext fun a => rfl)

theorem curveAndResidues_lemma9 {F L : Type*} [Field F] [Field L] [Algebra F L]
    (E : IntermediateField F L) (S : Set E) (T : Set L) (hST : Subtype.val '' S = T)
    {ι : Type*} (x : ι → E)
    (hx : AlgebraicIndependent (IntermediateField.adjoin F T) (fun i => (x i : L))) :
    AlgebraicIndependent (IntermediateField.adjoin F S) x := by
  rw [algebraicIndependent_iff] at hx ⊢
  intro P hP
  set e := (curveAndResiduesDef1 E S T hST).toRingEquiv.toRingHom
  have key : (algebraMap (IntermediateField.adjoin F T) L).comp e =
      (E.val : E →+* L).comp (algebraMap (IntermediateField.adjoin F S) E) :=
    RingHom.ext fun a => rfl
  have h1 : MvPolynomial.aeval (fun i => (x i : L)) (P.map e) = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, key]
    have h2 := congrArg (E.val : E →+* L) hP
    rw [map_zero, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left] at h2
    exact h2
  exact MvPolynomial.map_injective e (curveAndResiduesDef1 E S T hST).injective
    (by rw [hx _ h1, map_zero])

theorem curveAndResidues_lemma12 [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (r : MvRationalFunctionField K d) :
    ratFuncToExtension K d HH r ∈ IntermediateField.adjoin K (Set.range (extensionVar K d HH)) := by
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin (d + 1)) K) r
  have key : ∀ p : MvPolynomial (Fin (d + 1)) K,
      ratFuncToExtension K d HH (algebraMap _ (MvRationalFunctionField K d) p) ∈
        IntermediateField.adjoin K (Set.range (extensionVar K d HH)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have e : ratFuncToExtension K d HH (algebraMap (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d) (C a)) = algebraMap K HH a := by
        have e0 : algebraMap (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d) (C a) =
            algebraMap K (MvRationalFunctionField K d) a := by
          rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d) a,
            MvPolynomial.algebraMap_eq]
        rw [e0, hKH]
        rfl
      rw [e]
      exact IntermediateField.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add, map_add]
      exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, map_mul]
      exact mul_mem hp (IntermediateField.subset_adjoin K _ ⟨j, rfl⟩)
  rw [map_div₀]
  exact div_mem (key p) (key q)

theorem curveAndResidues_lemma8 (hK : isDiscretelyValuedNorm K) (h : isHyperplaneMomentData K d HH D' u M x) (y : Y) (z : HH)
    (hz : z ∈ thetaPointCoordSubfield K d HH u y) : IsAlgebraic (ratFuncToExtension K d HH).fieldRange z := by
  classical
  set S1 := (ratFuncToExtension K d HH).fieldRange
  have hle : thetaPointCoordSubfield K d HH u y ≤ (algebraicClosure S1 HH).toSubfield := by
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨r, rfl⟩ | ⟨j, rfl⟩)
    · exact (algebraicClosure S1 HH).algebraMap_mem
        ⟨ratFuncToExtension K d HH r, RingHom.mem_fieldRange_self _ r⟩
    · show u y j ∈ algebraicClosure S1 HH
      rw [mem_algebraicClosure_iff]
      obtain ⟨p, hp0, hp⟩ := gaussCompletionMoments_lemma3 hK D' u M x (isMomentData_of_isHyperplaneMomentData h) y j
      refine ⟨p.map (ratFuncToExtension K d HH).rangeRestrictField,
        (Polynomial.map_ne_zero_iff (RingHom.injective _)).mpr hp0, ?_⟩
      have e : (algebraMap S1 HH).comp (ratFuncToExtension K d HH).rangeRestrictField = ratFuncToExtension K d HH :=
        RingHom.ext fun _ => rfl
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map, e]
      exact hp
  exact mem_algebraicClosure_iff.mp (hle hz)

theorem curveAndResidues_lemma3 [Algebra K HH]
    (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c) (S : Set HH) :
    (IntermediateField.adjoin K S).toSubfield =
      Subfield.closure (Set.range (extensionConstHom K d HH) ∪ S) := by
  have e : algebraMap K HH = extensionConstHom K d HH := RingHom.ext hKH
  rw [IntermediateField.adjoin_toSubfield, e]

theorem curveAndResidues_lemma1 [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (h : isHyperplaneMomentData K d HH D' u M x) (y : Y) :
    IntermediateField.adjoin K (Set.range (extensionVar K d HH) ∪ Set.range (u y)) =
      IntermediateField.adjoin K
        (Set.range (fun l : Fin d => extensionVar K d HH l.succ) ∪ Set.range (u y)) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · induction j using Fin.cases with
      | zero =>
        rw [SetLike.mem_coe, extensionVar_zero_eq_neg_sum h y]
        refine neg_mem (sum_mem fun l _ => mul_mem ?_ ?_)
        · exact IntermediateField.subset_adjoin K _ (Or.inl ⟨l, rfl⟩)
        · exact IntermediateField.subset_adjoin K _ (Or.inr ⟨l.succ, rfl⟩)
      | succ l => exact IntermediateField.subset_adjoin K _ (Or.inl ⟨l, rfl⟩)
    · exact IntermediateField.subset_adjoin K _ (Or.inr ⟨j, rfl⟩)
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨l, rfl⟩ | ⟨j, rfl⟩)
    · exact IntermediateField.subset_adjoin K _ (Or.inl ⟨l.succ, rfl⟩)
    · exact IntermediateField.subset_adjoin K _ (Or.inr ⟨j, rfl⟩)

theorem curveAndResidues_lemma2 [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (h : isHyperplaneMomentData K d HH D' u M x) (y : Y) :
    AlgebraicIndependent (IntermediateField.adjoin K (Set.range (u y)))
      (fun l : Fin d => extensionVar K d HH l.succ) := by
  set E := IntermediateField.adjoin K (Set.range (u y))
  rw [algebraicIndependent_iff]
  intro P hP
  have hE : ∀ a : E, (a : HH) ∈ pointCoordSubfield K d HH u y := by
    intro a
    have ha : (a : HH) ∈ E.toSubfield := a.2
    rw [curveAndResidues_lemma3 hKH] at ha
    exact ha
  let φ : E →+* pointCoordSubfield K d HH u y :=
    { toFun := fun a => ⟨a, hE a⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Injective φ := by
    intro a b hab
    apply Subtype.ext
    have h' := congrArg Subtype.val hab
    exact h'
  have e : (pointCoordSubfield K d HH u y).subtype.comp φ = algebraMap E HH := RingHom.ext fun _ => rfl
  have h0 := θ'_indep h y (P.map φ) (by
    rw [MvPolynomial.eval₂_map, e, ← MvPolynomial.aeval_def]
    exact hP)
  exact MvPolynomial.map_injective φ hφ (by rw [h0, map_zero])

theorem curveAndResidues_lemma7 (hK : isDiscretelyValuedNorm K) [Algebra K HH]
    (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c) (h : isHyperplaneMomentData K d HH D' u M x)
    (y : Y) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (extensionVar K d HH) ∪ Set.range (u y))) =
      d + 1 := by
  classical
  set Ω := IntermediateField.adjoin K (Set.range (extensionVar K d HH) ∪ Set.range (u y)) with hΩdef
  have hθΩ : ∀ j, extensionVar K d HH j ∈ Ω :=
    fun j => IntermediateField.subset_adjoin K _ (Or.inl ⟨j, rfl⟩)
  let xx : Fin (d + 1) → Ω := fun j => ⟨extensionVar K d HH j, hθΩ j⟩
  have hKH' : algebraMap K HH = extensionConstHom K d HH := RingHom.ext hKH
  have hind : AlgebraicIndependent K xx := by
    refine AlgebraicIndependent.of_comp (Ω.val : Ω →ₐ[K] HH) ?_
    rw [algebraicIndependent_iff]
    intro P hP
    have e1 : (⇑Ω.val ∘ xx) = extensionVar K d HH := funext fun j => rfl
    rw [e1, MvPolynomial.aeval_def, hKH'] at hP
    refine θ_indep (HH := HH) (Ω := HH) P ?_
    simpa using hP
  have hΩΩy : ∀ z ∈ Ω, z ∈ thetaPointCoordSubfield K d HH u y := by
    intro z hz
    have hz' : z ∈ Ω.toSubfield := hz
    rw [curveAndResidues_lemma3 hKH] at hz'
    refine (Subfield.closure_le.mpr ?_) hz'
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ι_mem_Ω (u := u) y (algebraMap K (MvRationalFunctionField K d) c)
    · exact θ_mem_Ω y j
    · exact u_mem_Ω y j
  have hT : (ratFuncToExtension K d HH).fieldRange ≤
      (IntermediateField.adjoin K (Set.range (extensionVar K d HH))).toSubfield := by
    rintro _ ⟨r, rfl⟩
    exact curveAndResidues_lemma12 hKH r
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range xx)) Ω := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun z => ?_⟩
    refine curveAndResidues_lemma10 Ω (Set.range xx) (Set.range (extensionVar K d HH)) ?_ z ?_
    · rw [← Set.range_comp]
      rfl
    · have h1 := curveAndResidues_lemma8 hK h y (z : HH) (hΩΩy _ z.2)
      let f : (ratFuncToExtension K d HH).fieldRange →+*
          IntermediateField.adjoin K (Set.range (extensionVar K d HH)) :=
        { toFun := fun a => ⟨a, hT a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl }
      exact h1.ringHom_of_comp_eq f (RingHom.id HH)
        (by
    intro a b hab
    apply Subtype.ext
    have h' := congrArg Subtype.val hab
    exact h') (RingHom.ext fun _ => rfl)
  have hb : IsTranscendenceBasis K xx := hind.isTranscendenceBasis_iff_isAlgebraic.mpr halg
  rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  push_cast
  rfl

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem curveAndResidues_lemma6 (hK : isDiscretelyValuedNorm K) [Algebra K HH]
    (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c) (h : isHyperplaneMomentData K d HH D' u M x)
    (y : Y) : Algebra.trdeg K (IntermediateField.adjoin K (Set.range (u y))) = 1 := by
  classical
  have hΩ := curveAndResidues_lemma7 hK hKH h y
  set Ω := IntermediateField.adjoin K (Set.range (extensionVar K d HH) ∪ Set.range (u y)) with hΩdef
  have huΩ : ∀ j, u y j ∈ Ω := fun j => IntermediateField.subset_adjoin K _ (Or.inr ⟨j, rfl⟩)
  have hθΩ : ∀ j, extensionVar K d HH j ∈ Ω :=
    fun j => IntermediateField.subset_adjoin K _ (Or.inl ⟨j, rfl⟩)
  let w : Fin (d + 1) → Ω := fun j => ⟨u y j, huΩ j⟩
  let x' : Fin d → Ω := fun l => ⟨extensionVar K d HH l.succ, hθΩ _⟩
  set F' := IntermediateField.adjoin K (Set.range w) with hF'def
  have hF' : Subtype.val '' Set.range w = Set.range (u y) := by
    rw [← Set.range_comp]
    rfl
  have e1 : Algebra.trdeg K F' = Algebra.trdeg K (IntermediateField.adjoin K (Set.range (u y))) :=
    (curveAndResiduesDef1 Ω (Set.range w) _ hF').trdeg_eq
  have hadd : Algebra.trdeg K F' + Algebra.trdeg F' Ω = Algebra.trdeg K Ω :=
    trdeg_add_eq K F'
  have hd : Algebra.trdeg F' Ω = d := by
    have hind : AlgebraicIndependent F' x' :=
      curveAndResidues_lemma9 Ω _ _ hF' x' (curveAndResidues_lemma2 hKH h y)
    have htop : IntermediateField.adjoin F' (Set.range x') = ⊤ := by
      set R := IntermediateField.adjoin F' (Set.range x')
      have hxR : ∀ l, x' l ∈ R := fun l => IntermediateField.subset_adjoin F' _ ⟨l, rfl⟩
      have hwR : ∀ j, w j ∈ R := fun j => by
        have hj : w j ∈ F' := IntermediateField.subset_adjoin K _ ⟨j, rfl⟩
        exact R.algebraMap_mem ⟨w j, hj⟩
      have hle : Ω ≤ (R.restrictScalars K).map Ω.val := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
        · rw [SetLike.mem_coe, IntermediateField.mem_map]
          induction j using Fin.cases with
          | zero =>
            refine ⟨-∑ l, x' l * w l.succ, ?_, ?_⟩
            · rw [IntermediateField.mem_restrictScalars]
              exact neg_mem (sum_mem fun l _ => mul_mem (hxR l) (hwR l.succ))
            · rw [extensionVar_zero_eq_neg_sum h y, map_neg, map_sum]
              simp only [map_mul]
              rfl
          | succ l =>
            exact ⟨x' l, (IntermediateField.mem_restrictScalars _).mpr (hxR l), rfl⟩
        · rw [SetLike.mem_coe, IntermediateField.mem_map]
          exact ⟨w j, (IntermediateField.mem_restrictScalars _).mpr (hwR j), rfl⟩
      rw [eq_top_iff]
      intro z _
      obtain ⟨z', hz', hzz⟩ := (IntermediateField.mem_map _).mp (hle z.2)
      have hz'z : z' = z := Subtype.ext hzz
      rw [← hz'z]
      exact (IntermediateField.mem_restrictScalars _).mp hz'
    have hb : IsTranscendenceBasis F' x' := by
      rw [hind.isTranscendenceBasis_iff_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top]
      refine ⟨fun z => ?_⟩
      have hz : z ∈ IntermediateField.adjoin F' (Set.range x') := by
        rw [htop]
        exact IntermediateField.mem_top
      exact isAlgebraic_algebraMap (⟨z, hz⟩ : IntermediateField.adjoin F' (Set.range x'))
    rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  rw [← e1]
  rw [hd, hΩ] at hadd
  have h2 : Algebra.trdeg K F' + d = (1 : Cardinal) + d := by
    rw [hadd, add_comm]
  exact (Cardinal.add_nat_inj d).mp h2

theorem curveAndResidues_lemma5 (h : isHyperplaneMomentData K d HH D' u M x) (y : Y) :
    ∃ i, ∀ p : Polynomial K, p ≠ 0 → p.eval₂ (extensionConstHom K d HH) (u y i) ≠ 0 := by
  classical
  let _ : Algebra K HH := (extensionConstHom K d HH).toAlgebra
  by_contra hc
  push Not at hc
  set F := IntermediateField.adjoin K (Set.range (u y))
  have hint : ∀ z ∈ Set.range (u y), IsIntegral K z := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, hp0, hp⟩ := hc i
    exact IsAlgebraic.isIntegral ⟨p, hp0, by rw [Polynomial.aeval_def]; exact hp⟩
  have : Algebra.IsAlgebraic K F := IntermediateField.isAlgebraic_adjoin hint
  have hindK : AlgebraicIndependent K (extensionVar K d HH) := by
    rw [algebraicIndependent_iff]
    intro P hP
    rw [MvPolynomial.aeval_def] at hP
    refine θ_indep (HH := HH) (Ω := HH) P ?_
    exact hP
  have hindF : AlgebraicIndependent F (extensionVar K d HH) := hindK.extendScalars F
  have huF : ∀ j, u y j ∈ F := fun j => IntermediateField.subset_adjoin K _ ⟨j, rfl⟩
  let P : MvPolynomial (Fin (d + 1)) F :=
    X 0 + ∑ l : Fin d, C (⟨u y l.succ, huF _⟩ : F) * X l.succ
  have hP0 : P ≠ 0 := by
    intro hP
    have e := congrArg (MvPolynomial.eval (Pi.single 0 1 : Fin (d + 1) → F)) hP
    simp [P, Fin.succ_ne_zero] at e
  apply hP0
  refine (algebraicIndependent_iff.mp hindF) P ?_
  have h0 := h.2.2.2.2.2.2.2.2.2.2 y
  rw [Fin.sum_univ_succ, h.2.2.1 y, mul_one] at h0
  simp only [P, map_add, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
  rw [← h0]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]
  rfl

theorem curveAndResidues_lemma4 (hK : isDiscretelyValuedNorm K) (h : isHyperplaneMomentData K d HH D' u M x) (y : Y)
    (t : HH) (ht : t ∈ pointCoordSubfield K d HH u y)
    (htr : ∀ p : Polynomial K, p ≠ 0 → p.eval₂ (extensionConstHom K d HH) t ≠ 0) (z : HH)
    (hz : z ∈ pointCoordSubfield K d HH u y) :
    ∃ R : Polynomial (Polynomial K), R ≠ 0 ∧
      (R.map (Polynomial.eval₂RingHom (extensionConstHom K d HH) t)).eval z = 0 := by
  classical
  let _ : Algebra K HH := (extensionConstHom K d HH).toAlgebra
  have hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c := fun _ => rfl
  set F := IntermediateField.adjoin K (Set.range (u y))
  have hmem : ∀ a, a ∈ pointCoordSubfield K d HH u y → a ∈ F := by
    intro a ha
    have ha' : a ∈ F.toSubfield := by
      rw [curveAndResidues_lemma3 hKH]
      exact ha
    exact ha'
  have htrF := curveAndResidues_lemma6 hK hKH h y
  let bb : F := ⟨t, hmem t ht⟩
  have hbtr : Transcendental K bb := by
    rintro ⟨p, hp0, hp⟩
    apply htr p hp0
    have e := congrArg F.val hp
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Polynomial.aeval_def] at e
    exact e
  have hind : AlgebraicIndependent K (fun _ : Unit => bb) :=
    algebraicIndependent_unique_type_iff.mpr hbtr
  have hb : IsTranscendenceBasis K (fun _ : Unit => bb) :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by
      rw [htrF, Cardinal.mk_fintype, Fintype.card_unit]
      simp)
  have halg := hb.isAlgebraic
  rw [Set.range_const] at halg
  set A := Algebra.adjoin K ({bb} : Set F)
  obtain ⟨q, hq0, hq⟩ := halg.isAlgebraic (⟨z, hmem z hz⟩ : F)
  let fA : Polynomial K →+* A :=
    (Polynomial.aeval (R := K) bb).toRingHom.codRestrict A
      (fun p => Polynomial.aeval_mem_adjoin_singleton K bb)
  have hfA : Function.Surjective fA := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ (Polynomial.aeval (R := K) bb).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact ha
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, rfl⟩
  obtain ⟨R, hR⟩ := Polynomial.map_surjective fA hfA q
  refine ⟨R, fun hR0 => hq0 (by rw [← hR, hR0, Polynomial.map_zero]), ?_⟩
  have e : Polynomial.eval₂RingHom (extensionConstHom K d HH) t =
      (F.val : F →+* HH).comp ((algebraMap A F).comp fA) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [fA]
      rfl
    · simp [fA]
      rfl
  rw [e, ← Polynomial.map_map, ← Polynomial.map_map, hR, Polynomial.map_map,
    Polynomial.eval_map]
  have e2 := Polynomial.hom_eval₂ q (algebraMap A F) (F.val : F →+* HH) (⟨z, hmem z hz⟩ : F)
  rw [← Polynomial.aeval_def, hq, map_zero] at e2
  exact e2.symm

end
