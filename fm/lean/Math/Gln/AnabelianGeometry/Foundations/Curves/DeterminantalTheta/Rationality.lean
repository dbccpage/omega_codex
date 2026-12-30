import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantalTheta.RationalLevel
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem determinantalThetaRationality_of (hPv : PlaceDivisorSecondStatement) : JhL := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Φ d L Z h hFr hd hCl hZd hZpt hRr
  have hc := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hJp := Jp_of_Cf laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hk0L : k0 K k Ω ≤ L := ((c0_of p K k Ω hp hU).2.1 L hCl).1
  have hPvC := hPv p K k Ω hp hU C hC
  have hpt0 : ∀ V, C.IsRationalPointOver (k0 K k Ω) V → C.IsRationalPointOver L V := fun V hV =>
    (hPvC L V).2 fun f hf hfV => hk0L ((hPvC _ V).1 hV f hf hfV)
  have hptInf : C.IsRationalPointOver L C.inf := (hPvC L C.inf).2 fun f hf hfV =>
    (bot_le : (⊥ : IntermediateField K Ω) ≤ L) ((hPvC ⊥ C.inf).1 hC.2.2.2.2.2.2.2.1 f hf hfV)
  obtain ⟨E, hD₀, hZ, hE, hsupp⟩ := Cv.exists_level_support_subset hc Φ Z
  have hptW : ∀ W, (Φ.D₀ W ≠ 0 ∨ Z W ≠ 0 ∨ W = C.inf) → C.IsRationalPointOver L W := by
    rintro W (hW | hW | rfl)
    · exact hpt0 W (hFr.1 W (Finsupp.mem_support_iff.2 hW))
    · exact hZpt W (Finsupp.mem_support_iff.2 hW)
    · exact hptInf
  have hrow : ∀ (A : C.Dv), (∀ W, A W ≠ 0 → C.IsRationalPointOver L W) → ∀ x : C.I A (2 • E), C.IsRationalPointOver L x.1.1 := by
    intro A hA x
    by_cases h2 : (2 • E) x.1.1 = 0
    · apply hA
      have := x.2
      omega
    · apply hptW
      apply hsupp
      intro h3
      apply h2
      simp [h3]
  have hrowZ := hrow Z fun W hW => hptW W (Or.inr (Or.inl hW))
  have hrow0 := hrow Φ.D₀ fun W hW => hptW W (Or.inl hW)
  have hcfL : ∀ (W : C.CurvePlace₂) (j : ℤ) (f : C.F), C.IsRationalPointOver L W → f ∈ C.FunctionSubfieldOver L →
      C.cf W (Φ.t W) j f ∈ L := fun W j f hW hf =>
    (hJp L 0 (fun V hV => by simp at hV)).2.1 W (Φ.t W) f j hW (hFr.2 L W hW hk0L) (Φ.ht W) hf
  have hdg := Cv.place_deg_eq_one_of_hasLaurentCoefficients hc Φ
  obtain ⟨hfZ, hcZ⟩ := Cv.finite_poleIndex_and_card_eq_deg_sub_deg hdg hZ
  obtain ⟨hf0, hc0⟩ := Cv.finite_poleIndex_and_card_eq_deg_sub_deg hdg hD₀
  have hrank0 := Cv.finrank_riemannRochSpace_eq_card_poleIndex hC hc Φ hD₀
  have hdeg0 := Φ.hdeg
  have h0m : Nat.card (C.I Φ.D₀ (2 • E)) = Nat.card (C.I Z (2 • E)) + 1 := by omega
  have hrank : Module.finrank Ω (B.LSp (2 • E)) = Nat.card (C.I Z (2 • E)) + 1 := by omega
  have : FiniteDimensional Ω (B.LSp (2 • E)) := (hC.2.1.1 _).1
  have hsp2 : ∀ V ∈ (2 • E).support, C.IsRationalPointOver L V := fun V hV =>
    hptW V (hsupp V (fun h3 => Finsupp.mem_support_iff.1 hV (by simp [h3])))
  obtain ⟨f, hfL⟩ := Cv.exists_basis_mem_functionSubfieldOver L (2 • E) (hJp L (2 • E) hsp2).1 hrank
  obtain ⟨e', me'⟩ := Cv.exists_monotone_equiv_poleIndex Φ Z (2 • E)
  obtain ⟨e₀r, me₀r⟩ := Cv.exists_monotone_equiv_poleIndex Φ Φ.D₀ (2 • E)
  let e₀ : Fin (Nat.card (C.I Z (2 • E)) + 1) ≃ C.I Φ.D₀ (2 • E) := (finCongr h0m.symm).trans e₀r
  have me₀ : Φ.Mono (fun i => (e₀ i).1) := fun i i' h => me₀r _ _ h
  have hR := Cv.Rr_cofactor_solution hC hc Φ hd hZd hD₀ hZ hE f e' e₀ me' me₀
  rw [Cv.isLeadingCoeffRepresentative_unique hC hc Φ hRr hR]
  refine Cv.sum_smul_mem_functionSubfieldOver L _ _ (fun j => L.mul_mem (L.inv_mem (Cv.det_mem_intermediateField L _
    fun i j' => hcfL _ _ _ (hrow0 (e₀ i)) (hfL j'))) (Cv.cofactor_mem_intermediateField L _
    (fun k j' => hcfL _ _ _ (hrowZ (e' k)) (hfL j')) j)) hfL

end PadicSections.G.ThetaVarieties
