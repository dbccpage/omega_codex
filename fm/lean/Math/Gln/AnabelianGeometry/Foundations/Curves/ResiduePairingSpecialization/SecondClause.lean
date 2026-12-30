import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.FinitePoles

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem existsMatchedAdele_of_admissibilitySpreads (hDe : DerivationStatementTwo) (hCa : CartierOperatorStatement) (hLeR : LocalEquationAuxiliaryC) (hADM : AdmissibilitySpreads)
    (hGD : PrincipalDivisorsRational) (hNG : RegularAtNonrationalPlaces) : ExistsMatchedAdele := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' P hPg X ξ hX hξ
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  set E := C'.ptF (k0 K k Ω) P with hEdef
  have hE : k0 K k Ω ≤ E := fun a ha => IntermediateField.subset_adjoin _ _ (Or.inl ha)
  have hgv := (genericValuesStatement_holds p K k Ω hp hU C' hC' (k0 K k Ω)).2 P
  have hreg : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), f ∈ P.1 := hgv.1.1 hPg
  have hψ : ∀ a ∈ E, ∃ φ, φ ∈ C'.FunctionSubfieldOver (k0 K k Ω) ∧ C'.vl P φ = a :=
    fun a ha => ((hgv.2.1 hPg a ha).1).exists
  have hinf : Infinite (E ⊓ k0 K k Ω : IntermediateField K Ω) := by
    rw [inf_eq_right.2 hE]; exact RationalPointChoice.k0_infinite hU
  have hT : ∀ V ∈ ξ.support, C.IsRationalPointOver (k0 K k Ω) V :=
    fun V hV => (hξ V).2 (Finsupp.mem_support_iff.1 hV)
  have base : ∀ (s₀ : Sp Ω) (u₀ : ValuationSubring C.F) (rd₀ : u₀ →+* C.F) (rp₀ : C.CurvePlace₂ → C.CurvePlace₂),
      s₀.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s₀ u₀ rd₀ rp₀ →
      ∃ (f : C.F) (D : C.Dv) (S : Finset Ω), f ≠ 0 ∧ B.IsDivOf Ω C.F f D ∧ f ∈ C.FunctionSubfieldOver E ∧
        (∀ a ∈ S, a ∈ E ∧ a ∈ s₀.w) ∧
        ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
          s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → (∀ a ∈ S, a ∈ s.w) →
          ∀ x ∈ (X + D - p • (0 : C.Dv)).support, rp x ∉ ξ.support := by
    intro s₀ u₀ rd₀ rp₀ hs₀ hR₀
    obtain ⟨γ, hγE, hγu, hγ⟩ :=
      hLeR p K k Ω hp hU C hC s₀ u₀ rd₀ rp₀ hs₀ hR₀ E X hX.1 ξ.support hinf
    have hγ0 : γ ≠ 0 := by
      rintro rfl; rw [Valuation.map_zero] at hγu; exact zero_ne_one hγu
    obtain ⟨D, hD⟩ := PadicSections.G.CapCntZ.div_exists hC.1 (inv_ne_zero hγ0)
    have hY : X + D ∈ RationallySpannedDivisors C E := add_mem_rationallySpannedDivisors hp hU hC E X D hX.1
      (hGD p K k Ω hp hU C hC E _ D (inv_mem hγE) (inv_ne_zero hγ0) hD)
    have hadm0 : ∀ x ∈ (X + D).support, rp₀ x ∉ ξ.support := by
      intro x hx hxξ
      rw [Finsupp.mem_support_iff] at hx
      apply hx
      have ht := isUnif_chosen_uniformizer hC.1 x
      have h1 := hD x (un C x) ht
      rw [map_inv₀, hγ x hxξ (un C x) ht, ← zpow_neg] at h1
      have h2 : D x = -X x := le_antisymm ((valuation_uniformizer_zpow_le_iff₂ ht _ _).1 h1.le)
        ((valuation_uniformizer_zpow_le_iff₂ ht _ _).1 h1.ge)
      simp [Finsupp.add_apply, h2]
    obtain ⟨S, hS, hSadm⟩ := hADM p K k Ω hp hU C hC E hE (X + D) hY ξ.support hT s₀ u₀ rd₀ rp₀
      hs₀ hR₀ hadm0
    refine ⟨γ⁻¹, D, S, inv_ne_zero hγ0, hD, inv_mem hγE, hS, fun s u rd rp hs hR hSs => ?_⟩
    simpa only [smul_zero, sub_zero] using hSadm s u rd rp hs hR hSs
  obtain ⟨u₀, rd₀, rp₀, hR₀⟩ := jR_holds p K k Ω hp hU C hC (TrivialSpecialization Ω)
    (trivialSpecialization_ov _)
  obtain ⟨f₀, D₀, S₀, hf₀, hD₀, hf₀E, hS₀, hadm₀⟩ :=
    base (TrivialSpecialization Ω) u₀ rd₀ rp₀ (trivialSpecialization_ov _) hR₀
  obtain ⟨ψ₀, hψ₀L, hψ₀⟩ := hψ _ (adelePairing_dlog_mem hDe hCa hp hU hC Δ E hE ξ hξ f₀ hf₀E)
  have hφ : ∀ a ∈ S₀, ∃ φ, φ ∈ C'.FunctionSubfieldOver (k0 K k Ω) ∧ C'.vl P φ = a := fun a ha => hψ a (hS₀ a ha).1
  choose! φ hφL hφv using hφ
  set BadS : Set C'.CurvePlace₂ := {U | ψ₀ ∉ U.1} ∪ ⋃ a ∈ S₀, {U | φ a ∉ U.1} with hBadS
  have hBadF : BadS.Finite := (finite_poles_of_function hU hC' ψ₀).union
    (Set.Finite.biUnion S₀.finite_toSet fun a _ => finite_poles_of_function hU hC' (φ a))
  set Bad := hBadF.toFinset with hBad
  have hBadPt : ∀ U ∈ Bad, C'.IsRationalPointOver (k0 K k Ω) U := by
    intro U hU'
    rw [hBad, Set.Finite.mem_toFinset] at hU'
    by_contra hnp
    rcases hU' with h | h
    · exact h (hNG p K k Ω hp hU C' hC' U hnp ψ₀ hψ₀L)
    · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h
      obtain ⟨a, ha, h⟩ := h
      exact h (hNG p K k Ω hp hU C' hC' U hnp (φ a) (hφL a ha))
  have hbad : ∀ U, U ∈ Bad → ∃ (sU : Sp Ω) (ψ : C'.F) (f : C.F) (D : C.Dv) (S : Finset Ω),
      sU.IsSpecializationOver (k0 K k Ω) ∧
      (∀ (u' : ValuationSubring C'.F) (rd' : u' →+* C'.F) (rp' : C'.CurvePlace₂ → C'.CurvePlace₂),
        C'.IsCurveReductionAlong (k0 K k Ω) sU u' rd' rp' → rp' P = U) ∧
      ψ ∈ C'.FunctionSubfieldOver (k0 K k Ω) ∧ f ≠ 0 ∧ B.IsDivOf Ω C.F f D ∧ (∀ a ∈ S, a ∈ E ∧ a ∈ sU.w) ∧
      (∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
          s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → (∀ a ∈ S, a ∈ s.w) →
          ∀ x ∈ (X + D - p • (0 : C.Dv)).support, rp x ∉ ξ.support) ∧
      C'.vl P ψ = Δ.pr ξ (Δ.dl f) := by
    intro U _
    obtain ⟨sU, hext, hrp⟩ := (placeDivisorEleventhStatement_of jR_holds p K k Ω hp hU C' hC' (k0 K k Ω) P le_rfl hPg).1
      (TrivialSpecialization Ω) U (trivialSpecialization_ov _)
    have hsU : sU.IsSpecializationOver (k0 K k Ω) := fun c hc => hext c hc c (trivialSpecialization_to c)
    obtain ⟨u, rd, rp, hR⟩ := jR_holds p K k Ω hp hU C hC sU hsU
    obtain ⟨f, D, S, hf, hD, hfE, hS, hadm⟩ := base sU u rd rp hsU hR
    obtain ⟨ψ, hψL, hψv⟩ := hψ _ (adelePairing_dlog_mem hDe hCa hp hU hC Δ E hE ξ hξ f hfE)
    exact ⟨sU, ψ, f, D, S, hsU, hrp, hψL, hf, hD, hS, hadm, hψv⟩
  have : Nonempty (Sp Ω) := ⟨TrivialSpecialization Ω⟩
  choose! sU ψ fU DU SU hsU hrpU hψL hfU hDU hSU hadmU hψv using hbad
  set ζ : C'.CurvePlace₂ →₀ C'.F := ∑ U ∈ Bad, Finsupp.single U (ψ U) with hζ
  have hζapp : ∀ W, ζ W = if W ∈ Bad then ψ W else 0 := by
    intro W
    rw [hζ, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  refine ⟨ζ, fun W => ?_, fun W hW => ?_, ?_⟩
  · rw [hζapp]; split_ifs with h
    · exact hψL W h
    · exact zero_mem _
  · have : W ∈ Bad := by
      by_contra h; exact (Finsupp.mem_support_iff.1 hW) (by rw [hζapp, if_neg h])
    exact hBadPt W this
  intro s u rd rp u' rd' rp' hs hR hR'
  have hvl0 : C'.vl P 0 = 0 := PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃ C' P 0 0 (by simp)
  have hint : ∀ θ ∈ C'.FunctionSubfieldOver (k0 K k Ω), θ ∈ (rp' P).1 → C'.vl P θ ∈ s.w :=
    fun θ hθ hθW => (hR'.2.2.2.2.2.1 P θ hθ hθW).2
  by_cases hW : rp' P ∈ Bad
  · set W := rp' P with hWdef
    refine ⟨fU W, DU W, 0, hfU W hW, hDU W hW, hadmU W hW s u rd rp hs hR (fun a ha => ?_), ?_⟩
    · obtain ⟨θ, hθL, hθv⟩ := hψ a (hSU W hW a ha).1
      by_cases hθW : θ ∈ W.1
      · rw [← hθv]; exact hint θ hθL hθW
      · exfalso
        obtain ⟨u₁, rd₁, rp₁, hR₁⟩ := jR_holds p K k Ω hp hU C' hC' (sU W) (hsU W hW)
        exact value_not_integral_of_pole_at_reduction hp hU hC' P hPg (sU W) u₁ rd₁ rp₁ hR₁ W
          (hrpU W hW u₁ rd₁ rp₁ hR₁) θ hθL hθW (hθv ▸ (hSU W hW a ha).2)
    · rw [hζapp, if_pos hW, hψv W hW, sub_self]; exact zero_mem _
  · have hnot : ∀ θ, θ ∉ (rp' P).1 → rp' P ∈ BadS → False := fun _ _ h =>
      hW ((Set.Finite.mem_toFinset hBadF).2 h)
    refine ⟨f₀, D₀, 0, hf₀, hD₀, hadm₀ s u rd rp hs hR (fun a ha => ?_), ?_⟩
    · rw [← hφv a ha]
      refine hint _ (hφL a ha) ?_
      by_contra h
      exact hnot _ h (Or.inr (by simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨a, ha, h⟩))
    · rw [hζapp, if_neg hW, hvl0, sub_zero, ← hψ₀]
      refine hint _ hψ₀L ?_
      by_contra h
      exact hnot _ h (Or.inl h)

end PadicSections.G.Mv
