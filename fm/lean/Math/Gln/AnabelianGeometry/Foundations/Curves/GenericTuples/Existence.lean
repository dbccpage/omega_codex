import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.AlgebraicCompositum

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem exists_genericTuple (hGn : PlaceDivisorTowerClause) (hGv : GenericValuesStatement) : ExistsGenericTuple := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC L hL
  choose tt htt0 httV httn using fun V => exists_regular_nonconstant_mem_baseFunctionField hGn hp hU C hC V
  have httL : ∀ (M : IntermediateField K Ω) (V : C.CurvePlace₂), tt V ∈ C.FunctionSubfieldOver M :=
    fun M V => Subfield.subset_closure (Or.inl (htt0 V))
  have hGvt := fun (M : IntermediateField K Ω) (V : C.CurvePlace₂) =>
    ((hGv p K k Ω hp hU C hC M).2 V).2.2.2 (tt V) (httL M V) (httV V) (httn V)
  have hvl : ∀ (P : Fin C.g → C.CurvePlace₂) (i : Fin C.g), C.vl (P i) (tt (P i)) ∈ C.ptF L (P i) :=
    fun P i => placeValue_mem_ptF C L (P i) _ (httL L _) (httV _)
  have hmemLn : ∀ (P : Fin C.g → C.CurvePlace₂) (n : ℕ) (i : Fin C.g), i.val < n →
      C.ptF L (P i) ≤ FieldOfFirstPoints C L P n := by
    intro P n i hi
    unfold FieldOfFirstPoints
    exact (le_iSup₂ (f := fun (i : Fin C.g)
      (_ : i ∈ Finset.univ.filter fun i : Fin C.g => i.val < n) => C.ptF L (P i)) i
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)).trans le_sup_right
  have step : ∀ n : ℕ, n ≤ C.g → ∃ P : Fin C.g → C.CurvePlace₂,
      AlgebraicIndepOn L (fun i => C.vl (P i) (tt (P i))) {i | i.val < n} := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ => C.inf, ?_⟩
      have : IsEmpty ↥{i : Fin C.g | i.val < 0} := ⟨fun i => Nat.not_lt_zero _ i.2⟩
      exact algebraicIndependent_empty_type
    | succ n ih =>
      intro hn
      obtain ⟨P, hPi⟩ := ih (Nat.le_of_succ_le hn)
      let j0 : Fin C.g := ⟨n, hn⟩
      have htr : Algebra.trdeg K (FieldOfFirstPoints C L P n) < Cardinal.aleph0 :=
        (PadicSections.G.TranscendenceDegreeSupBound.trdeg_sup_le _ _).trans_lt (Cardinal.add_lt_aleph0 hL.2
          (iSup_fin _ _ (fun i _ => trdeg_pointField_lt_aleph0 hGn hGv hp hU C hC L hL.2 (P i))))
      obtain ⟨W, hW⟩ := (hGv p K k Ω hp hU C hC (FieldOfFirstPoints C L P n)).1 htr
      refine ⟨Function.update P j0 W, ?_⟩
      have hne : ∀ i : Fin C.g, i.val < n → i ≠ j0 := fun i hi h => by
        have := congrArg Fin.val h
        simp [j0] at this
        omega
      have hs : {i : Fin C.g | i.val < n + 1} = insert j0 {i | i.val < n} := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff, j0]
        omega
      have hag : ∀ i ∈ {i : Fin C.g | i.val < n},
          C.vl (Function.update P j0 W i) (tt (Function.update P j0 W i)) =
            C.vl (P i) (tt (P i)) := fun i hi => by
        rw [Function.update_of_ne (hne i hi)]
      rw [hs]
      apply AlgebraicIndepOn.insert
      · have e : (fun i : ↥{i : Fin C.g | i.val < n} =>
            C.vl (Function.update P j0 W i) (tt (Function.update P j0 W i))) =
              fun i : ↥{i : Fin C.g | i.val < n} => C.vl (P i) (tt (P i)) :=
          funext fun i => hag i.1 i.2
        show AlgebraicIndependent L (fun i : ↥{i : Fin C.g | i.val < n} =>
          C.vl (Function.update P j0 W i) (tt (Function.update P j0 W i)))
        rw [e]
        exact hPi
      · rw [Set.image_congr hag]
        simp only [Function.update_self]
        intro halg
        have hLle : L ≤ FieldOfFirstPoints C L P n := by
          unfold FieldOfFirstPoints
          exact le_sup_left
        have hle : Algebra.adjoin L ((fun i => C.vl (P i) (tt (P i))) '' {i | i.val < n}) ≤
            (IntermediateField.extendScalars hLle).toSubalgebra := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨i, hi, rfl⟩
          exact hmemLn P n i hi (hvl P i)
        exact (hGvt _ W).1.1 hW (alg_sa _ (FieldOfFirstPoints C L P n) (fun x hx => hle hx) halg)
  obtain ⟨P, hP⟩ := step C.g le_rfl
  have hs : {i : Fin C.g | i.val < C.g} = Set.univ := Set.eq_univ_of_forall fun i => i.2
  rw [hs] at hP
  have hind := AlgebraicIndepOn.univ.1 hP
  refine ⟨P, fun j => ?_⟩
  apply (hGvt _ (P j)).1.2
  have htr := hind.transcendental_adjoin (s := {j}ᶜ) (i := j) (by simp)
  rw [← IntermediateField.transcendental_adjoin_iff] at htr
  refine transcendental_of_forall_isAlgebraic _ _ (fun x hx => ?_) htr
  have hle : L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j), C.ptF L (P i) ≤
      (((algebraicClosure (IntermediateField.adjoin L
        ((fun i => C.vl (P i) (tt (P i))) '' {j}ᶜ)) Ω).restrictScalars L).restrictScalars K) := by
    refine sup_le ?_ (iSup₂_le fun i hi => ?_)
    · intro c hc
      rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_restrictScalars,
        mem_algebraicClosure_iff]
      have hcN : c ∈ IntermediateField.adjoin L ((fun i => C.vl (P i) (tt (P i))) '' {j}ᶜ) :=
        (IntermediateField.adjoin L ((fun i => C.vl (P i) (tt (P i))) '' {j}ᶜ)).algebraMap_mem
          (⟨c, hc⟩ : L)
      exact isAlgebraic_algebraMap (⟨c, hcN⟩ :
        IntermediateField.adjoin L ((fun i => C.vl (P i) (tt (P i))) '' {j}ᶜ))
    · intro b hb
      rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_restrictScalars,
        mem_algebraicClosure_iff]
      have h1 := (hGvt L (P i)).2 b hb
      refine PadicSections.G.TranscendenceDegreeOfClosure.alg_mono (IntermediateField.adjoin.mono L _ _ ?_) h1
      rintro _ rfl
      exact ⟨i, hi, rfl⟩
  exact (mem_algebraicClosure_iff).1 (hle hx)

end PadicSections.G.ThetaVarieties
