import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Clauses
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.NonvanishingDenominator

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def TrivialSpecialization₄ (Ω : Type) [Field Ω] : Sp Ω where
  w := ⊤
  ρ := { toFun := fun x => x.1, map_one' := rfl, map_mul' := fun _ _ => rfl,
         map_zero' := rfl, map_add' := fun _ _ => rfl }
  loc := ⟨fun a ha => by
    have h0 : (a : Ω) ≠ 0 := ha.ne_zero
    refine isUnit_iff_exists_inv.2 ⟨⟨(a : Ω)⁻¹, ValuationSubring.mem_top _⟩, ?_⟩
    apply Subtype.ext
    simp [h0]⟩

theorem trivialSpecialization_ov₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (L : IntermediateField K Ω) : (TrivialSpecialization₄ Ω).IsSpecializationOver L := by
  intro c _
  exact ⟨ValuationSubring.mem_top _, rfl⟩

theorem FL_le_FL_of_le₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {L L' : IntermediateField K Ω} (h : L ≤ L') : C.FunctionSubfieldOver L ≤ C.FunctionSubfieldOver L' :=
  Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono h))

theorem placeValue_mem_ptF {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (V : C.CurvePlace₂) (f : C.F) (hf : f ∈ C.FunctionSubfieldOver L) (hV : f ∈ V.1) :
    C.vl V f ∈ C.ptF L V :=
  IntermediateField.subset_adjoin K _ (Or.inr ⟨f, hf, hV, rfl⟩)

theorem genericTuple_specializes (hXt : PlaceDivisorEleventhStatement) (hJ8 : J8) (hJR : CurveWithFormFifthStatement) : GenericTupleSpecializes := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC L hL P hP Q
  have hk : k0 K k Ω ≤ L := baseFixedField_le_of_closed hU L hL
  have key : ∀ n : ℕ, n ≤ C.g → ∃ s : Sp Ω, s.IsSpecializationOver L ∧ ∀ (u : ValuationSubring C.F) (rd : u →+* C.F)
      (rp : C.CurvePlace₂ → C.CurvePlace₂), C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → ∀ j : Fin C.g, j.val < n → rp (P j) = Q j := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨TrivialSpecialization₄ Ω, trivialSpecialization_ov₂ L, fun _ _ _ _ j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨s₀, hs₀L, hs₀⟩ := ih (Nat.le_of_succ_le hn)
      have hs₀k : s₀.IsSpecializationOver (k0 K k Ω) := fun c hc => hs₀L c (hk hc)
      let j0 : Fin C.g := ⟨n, hn⟩
      let L' : IntermediateField K Ω := L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j0), C.ptF L (P i)
      have hkL' : k0 K k Ω ≤ L' := hk.trans le_sup_left
      obtain ⟨s, hsext, hsQ⟩ := (hXt p K k Ω hp hU C hC L' (P j0) hkL' (hP j0)).1 s₀ (Q j0) hs₀k
      have hsL : s.IsSpecializationOver L := fun c hc => hsext c (le_sup_left (a := L) hc) c (hs₀L c hc)
      have hsk : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hk hc)
      refine ⟨s, hsL, fun u rd rp hRj j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
      · obtain ⟨u₀, rd₀, rp₀, hRj₀⟩ := hJR p K k Ω hp hU C hC s₀ hs₀k
        have h0 := ((hJ8 p K k Ω hp hU C hC s₀ u₀ rd₀ rp₀ hs₀k hRj₀).1 (P j) (Q j)).1
          (hs₀ u₀ rd₀ rp₀ hRj₀ j hlt)
        apply ((hJ8 p K k Ω hp hU C hC s u rd rp hsk hRj).1 (P j) (Q j)).2
        intro f hf hfQ
        obtain ⟨hfP, hTo⟩ := h0 f hf hfQ
        refine ⟨hfP, ?_⟩
        have hne : j ≠ j0 := fun h => by
          have := congrArg Fin.val h
          simp [j0] at this
          omega
        have hmem : C.vl (P j) f ∈ L' := by
          have h1 : C.vl (P j) f ∈ C.ptF L (P j) :=
            placeValue_mem_ptF C L (P j) f (FL_le_FL_of_le₂ C hk hf) hfP
          have h2 : C.ptF L (P j) ≤ ⨆ (i : Fin C.g) (_ : i ≠ j0), C.ptF L (P i) :=
            le_iSup₂ (f := fun (i : Fin C.g) (_ : i ≠ j0) => C.ptF L (P i)) j hne
          exact le_sup_right (a := L) (h2 h1)
        exact hsext _ hmem _ hTo
      · have : j = j0 := Fin.ext heq
        rw [this]
        exact hsQ u rd rp hRj
  obtain ⟨s, hsL, hs⟩ := key C.g le_rfl
  exact ⟨s, hsL, fun u rd rp hRj j => hs u rd rp hRj j j.2⟩

end PadicSections.G.ThetaVarieties
