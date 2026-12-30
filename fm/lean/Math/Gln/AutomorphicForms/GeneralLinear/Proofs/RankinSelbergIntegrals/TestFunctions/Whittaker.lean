import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergWhittakerCutoff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem co_zero {k : Type} [Field k] [NumberField k] {n : ℕ} [AdeleTopologyProperties k] {c : k} (C1 : CoefficientOperatorProperties k n c) (p : ℕ) :
    co c p ((0 : AdelicBoundedContinuous k n) : G k n → ℂ) = 0 := by
  obtain ⟨L, -, hL⟩ := C1.clm p
  rw [← hL, map_zero]; rfl

theorem main : NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.LevelEigenspaceClosed → ExtensionEmbeddingPropertiesHold → TranslateMeanProperties → FirstFactorWhittakerProperty := by
  intro _ hB hC hM hCo hR hSp hE hT k k' _ _ _ _ _ _ _ m n X h η S₁ A M₁ φ V ε v t t' D D' S r M e l T P st ss
  have hm := st.pos
  have E := hE k k' X.toExt m n h
  have FT := hT k k' n X.toExt S (M ^ e) T ss.kf.1
  have hov : placesOver₉ k' (S₁ : Set (Pl k)) ⊆ placesOver₉ k' (S : Set (Pl k)) := fun w hw => ss.sub hw
  have hcard : ∀ u ∉ placesOver₉ k' (S : Set (Pl k)), (A u).card = n := fun u hu => (st.isPreparedCuspForm₂.mem.2.2 u fun hs => hu (hov hs)).1
  have hIn : ∀ x, In η (placesOver₉ k' (S : Set (Pl k))) A (T (v x)) := fun x => by
    have h1 := ((st.mem _).1 (st.ki.mem x).1).1
    exact FT.2.2.2.2.1 η A (v x) hcard ⟨h1.1, h1.2.1, fun w hw => h1.2.2 w fun hs => hw (hov hs)⟩
  have hτ : ∀ a, X.j h a * tau m t' = tau m t' * X.j h a := fun a => up_tau (hM _ _) h _ t'
  have hdg : X.j h (dg t) * tau m t' = dg t' := by
    show up h (GeneralLinearGroup.map X.ι (dg t)) * _ = _
    rw [((hM _ _).map _ X.ι).2.2.1 t]
    exact blockEmbedding_diagonal_mul_tail_eq_diagonal (hM _ _) h _ t' fun i => st.ht i
  have hMd : IsModulus₂ (S : Set (Pl k)) (M ^ e) := L_c69.isModulus_pow₂ ss.compatibleData.md e
  refine ⟨fun y g hy => ?_, fun u hu g hg => ?_⟩
  · have hy1 : glInfiniteComponent y = 1 := by
      have := hy.1
      rw [norm_le_zero_iff, sub_eq_zero] at this
      exact Units.ext this
    have hrow : pinf ∘ lastRow₄ (g * y) = pinf ∘ lastRow₄ g := by
      rw [← lastRow_infiniteComponent (hM _ _), ← lastRow_infiniteComponent (hM _ _), map_mul, hy1, mul_one]
    have hP : P (lastRow₄ (g * y)) ↔ P (lastRow₄ g) := by
      rcases ss.cs with ⟨_, _, hP, _⟩ | ⟨_, _, hP⟩
      · rw [hP]; exact cut_lastRow_mul_near_iff (hB k) (hC k m) hM hm hMd hy
      · rw [hP]
    have hOff : Off (S : Set (Pl k)) (X.j h y) := fun w hw => by
      rw [E.fin w _ rfl y, hy.2.1 _ (not_not.2 hw), map_one, map_one]
    have hun : placesOver₉ k' (Set.univ : Set (Pl k)) = Set.univ := Set.eq_univ_of_forall fun w => trivial
    have hnear : Near Set.univ 0 (X.ιu M₁) (X.j h y) := by
      have := E.near Set.univ 0 M₁ y (L_c69.near_univ hy fun w hw => by
        rw [st.isPreparedCuspForm₂.md.2.2 w fun hs => hw (ss.sub hs)]; simp)
      rwa [hun] at this
    have hinv : ∀ x z, co X.c 0 (T (v x)) (z * X.j h y) = co X.c 0 (T (v x)) z := fun x z => by
      have hw : RightTranslationOperator₂ (X.j h y) (v x) = v x := by
        ext z'
        rw [(hR k' n).app]
        exact ((st.mem _).1 (st.ki.mem x).1).2 _ _ hnear
      have h2 : RightTranslationOperator₂ (X.j h y) (T (v x)) = T (v x) := by
        have c := congrArg (fun L : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n => L (v x)) (FT.2.2.1 _ hOff)
        have c' : T (RightTranslationOperator₂ (X.j h y) (v x)) = RightTranslationOperator₂ (X.j h y) (T (v x)) := c
        rw [← c', hw]
      rw [← (hCo k' n X.c).rt 0 (T (v x)) (X.j h y) z]
      congr 1
      funext x'
      rw [← (hR k' n).app, h2]
    unfold cutoffFirstFactor
    rw [hrow]
    by_cases hp : P (lastRow₄ g)
    · rw [if_pos hp, if_pos (hP.2 hp), map_mul, mul_assoc, hτ y, ← mul_assoc, hinv]
    · rw [if_neg hp, if_neg fun h' => hp (hP.1 h')]
  · refine ⟨if P (lastRow₄ g) then T (v (pinf ∘ lastRow₄ g)) else 0, ?_, fun ϖ l hϖ => ?_⟩
    · split_ifs
      · exact hIn _
      · obtain ⟨⟨V', _, hV'⟩, _⟩ := hSp k' n η (placesOver₉ k' (S : Set (Pl k))) ∅ A 1 hcard
        exact ((hV' 0).1 V'.zero_mem).1
    · have hpt : pinf (t ⟨m - 1, by omega⟩).val = 1 := by
        have h1 := (ss.base (Fin.castLE h ⟨m - 1, by omega⟩)).1
        rw [st.ht] at h1
        have h2 : X.ιE (pinf (t ⟨m - 1, by omega⟩).val) = 1 := by rw [← X.inf]; exact h1
        have h3 := X.iso (pinf (t ⟨m - 1, by omega⟩).val - 1)
        rw [map_sub, h2, map_one, sub_self, norm_zero] at h3
        exact sub_eq_zero.1 (norm_eq_zero.1 h3.symm)
      have hrow : pinf ∘ lastRow₄ (dg t * finitePlaceEmbedding u (dg fun j => ϖ ^ l j) * g) = pinf ∘ lastRow₄ g := by
        rw [← lastRow_infiniteComponent (hM _ _), ← lastRow_infiniteComponent (hM _ _)]
        exact row_inf (hC _ _) hM hm t hpt _ _ ((hC k m).jF u _).1
      have harg : X.j h (dg t * finitePlaceEmbedding u (dg fun j => ϖ ^ l j) * g) * tau m t' =
          dg t' * X.j h (finitePlaceEmbedding u (dg fun j => ϖ ^ l j)) * X.j h g := by
        rw [map_mul, map_mul, mul_assoc, hτ g, ← hdg]
        simp only [mul_assoc]
        rw [← mul_assoc (X.j h (finitePlaceEmbedding u _)) (tau m t'), hτ, mul_assoc]
      unfold cutoffFirstFactor
      rw [hrow, harg]
      rcases ss.cs with ⟨hmn, _, hP, ht1⟩ | ⟨hmn, _, hP⟩
      · have hc := cut_whittaker (hB k) (hC k m) hM hm hMd hu hg t (ht1 _ (by show m - 1 + 1 = m; omega)) hϖ l
        have hlt : ¬ m < n := by omega
        subst hP
        by_cases h0 : 0 ≤ lastEntry l <;> by_cases hc' : cut (M ^ e) (lastRow₄ g)
        · rw [if_pos (hc.2 ⟨h0, hc'⟩), if_pos (Or.inl h0), if_pos hc']
        · rw [if_neg (fun h' => hc' (hc.1 h').2), if_pos (Or.inl h0), if_neg hc', co_zero (hCo k' n X.c)]; rfl
        · rw [if_neg (fun h' => h0 (hc.1 h').1), if_neg (by tauto)]
        · rw [if_neg (fun h' => h0 (hc.1 h').1), if_neg (by tauto)]
      · subst hP
        rw [if_pos trivial, if_pos (Or.inr hmn), if_pos trivial]
end GeneralLinearForms.Proofs₂.RankinSelbergWhittakerCutoff
