import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.ConjugatePlaces
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.FiniteTranscendence

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def FieldOfFirstPoints {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (P : Fin C.g → C.CurvePlace₂) (n : ℕ) : IntermediateField K Ω :=
  L ⊔ ⨆ i ∈ (Finset.univ.filter fun i : Fin C.g => i.val < n), C.ptF L (P i)

theorem genericTuples_conjugate (hXt : PlaceDivisorEleventhStatement) (hGn : PlaceDivisorTowerClause) (hGv : GenericValuesStatement) : GenericTuplesConjugate := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC L hL P hP Q hQ
  have hk : k0 K k Ω ≤ L := baseFixedField_le_of_closed hU L hL
  have hlift := fun σ => hC.2.2.2.2.2.2.1 σ
  have hsep := (hGn p K k Ω hp hU C hC).2.1
  have key : ∀ n : ℕ, n ≤ C.g → ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) ∧
      ∀ j : Fin C.g, j.val < n → C.gp σ (P j) = Q j := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨AlgEquiv.refl, fun c _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨σ₀, hσ₀L, hσ₀⟩ := ih (Nat.le_of_succ_le hn)
      let j0 : Fin C.g := ⟨n, hn⟩
      have hne : ∀ i : Fin C.g, i.val < n → i ≠ j0 := fun i hi h => by
        have := congrArg Fin.val h
        simp [j0] at this
        omega
      have hLn_le_of_M_le : FieldOfFirstPoints C L P n ≤ L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j0), C.ptF L (P i) := by
        unfold FieldOfFirstPoints
        refine sup_le_sup_left (iSup₂_le fun i hi => ?_) _
        exact le_iSup₂ (f := fun (i : Fin C.g) (_ : i ≠ j0) => C.ptF L (P i)) i
          (hne i (Finset.mem_filter.1 hi).2)
      have hGpP : C.IsGenericPointOver (FieldOfFirstPoints C L P n) (P j0) := Gp_antitone C hLn_le_of_M_le (hP j0)
      have hkLn : k0 K k Ω ≤ FieldOfFirstPoints C L P n := hk.trans le_sup_left
      have htr : Algebra.trdeg K (FieldOfFirstPoints C L P n) < Cardinal.aleph0 :=
        (PadicSections.G.TranscendenceDegreeSupBound.trdeg_sup_le _ _).trans_lt (Cardinal.add_lt_aleph0 hL.2
          (iSup_fin _ _ (fun i _ => trdeg_pointField_lt_aleph0 hGn hGv hp hU C hC L hL.2 (P i))))
      have hmap : (FieldOfFirstPoints C L P n).map σ₀.toAlgHom ≤
          L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j0), C.ptF L (Q i) := by
        rw [IntermediateField.map_le_iff_le_comap]
        unfold FieldOfFirstPoints
        refine sup_le ?_ (iSup₂_le fun i hi => ?_)
        · intro c hc
          show σ₀.toAlgHom c ∈ (L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j0), C.ptF L (Q i) : IntermediateField K Ω)
          have e : σ₀.toAlgHom c = c := hσ₀L c hc
          rw [e]
          exact le_sup_left (a := L) hc
        · rw [← IntermediateField.map_le_iff_le_comap]
          have hi' : i.val < n := (Finset.mem_filter.1 hi).2
          refine (map_pointField_le_pointField_conj C σ₀ (hlift σ₀) L hσ₀L (P i)).trans ?_
          rw [hσ₀ i hi']
          exact (le_iSup₂ (f := fun (i : Fin C.g) (_ : i ≠ j0) => C.ptF L (Q i)) i
            (hne i hi')).trans le_sup_right
      obtain ⟨σ, hσag, hσP⟩ := (hXt p K k Ω hp hU C hC (FieldOfFirstPoints C L P n) (P j0) hkLn
        hGpP).2 σ₀ (Q j0) htr (Gp_antitone C hmap (hQ j0))
      refine ⟨σ, fun c hc => (hσag c (le_sup_left (a := L) hc)).trans (hσ₀L c hc),
        fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
      · rw [← hσ₀ j hlt]
        apply gp_eq_of_placeValue_agree C hsep σ σ₀ (hlift σ) (hlift σ₀) (P j)
        intro f hf hfV
        apply hσag
        have h1 : C.vl (P j) f ∈ C.ptF L (P j) :=
          placeValue_mem_ptF C L (P j) f (Subfield.subset_closure (Or.inl hf)) hfV
        have h2 : C.ptF L (P j) ≤ FieldOfFirstPoints C L P n := by
          unfold FieldOfFirstPoints
          exact (le_iSup₂ (f := fun (i : Fin C.g)
            (_ : i ∈ Finset.univ.filter fun i : Fin C.g => i.val < n) => C.ptF L (P i)) j
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)).trans le_sup_right
        exact h2 h1
      · have : j = j0 := Fin.ext heq
        rw [this]
        exact hσP
  obtain ⟨σ, h1, h2⟩ := key C.g le_rfl
  exact ⟨σ, h1, fun j => h2 j j.2⟩

end PadicSections.G.ThetaVarieties
