import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportDefs
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.CongruenceCosets.Cosets
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem finiteDoubleCosets_holds : FiniteDoubleCosets :=
  by
    classical
    open UnitaryBaseChange in
    · intro k _ _ n unr so p _ ι κ l M i w₁ W₀ N₀ σ₀ hC h₁ hDec G n'
      let : StarRing (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) := UnitaryBaseChange.DefiniteFrameBoxes.dS k n
      let : StarModule k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) := UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra k n
      obtain ⟨hn, -, -, -, -, hsp, hp1, -⟩ := hC
      have hs₁ : UnitaryLift.cP w₁ ≠ w₁ := hsp w₁ hp1
      have hD := hDec k n unr so w₁ h₁ hn hs₁
      obtain ⟨-, dne, -, dK, -, -, -⟩ := hD
      let Kg : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :=
        { carrier := {g | ∀ w, UnitaryBaseChange.prW w g.1 ∈ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K w}
          mul_mem' := fun {a b} ha hb w => by
            show UnitaryBaseChange.prW w (a.1 * b.1) ∈ _
            rw [map_mul]; exact ((UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K w).mul_mem (ha w) (hb w)
          one_mem' := fun w => by
            show UnitaryBaseChange.prW w 1 ∈ _
            rw [map_one]; exact ((UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K w).one_mem
          inv_mem' := fun {a} ha w => by
            show UnitaryBaseChange.prW w (a.1)⁻¹ ∈ _
            rw [map_inv]; exact ((UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K w).inv_mem (ha w) }
      have hKg : ∀ g, g ∈ Kg ↔ ∀ w, UnitaryBaseChange.prW w g.1 ∈ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K w := fun g => Iff.rfl
      have hKo : IsOpen (Kg : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) := by
        have h0 := ((UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).lev (fun w => (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K w)
          (fun w => ⟨(UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K_open w, le_rfl⟩) (Filter.Eventually.of_forall fun _ => rfl)).1
        exact continuous_subtype_val.isOpen_preimage _ h0
      have hlat : UnitaryBaseChange.CocompactLatticeForms.Lat (UnitaryBaseChange.rationalUnitaryInclusion (E := k) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :=
        UnitaryBaseChange.CocompactLatticeForms.lat (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n) (by omega) (fun _ _ => rfl)
      have hF : Finite (Quotient (UnitaryBaseChange.CocompactLatticeForms.dcS (UnitaryBaseChange.rationalUnitaryInclusion (E := k) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) Kg)) := hlat.finite_doubleCoset_quotient hKo
      have := Fintype.ofFinite (Quotient (UnitaryBaseChange.CocompactLatticeForms.dcS (UnitaryBaseChange.rationalUnitaryInclusion (E := k) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) Kg))
      let X₀ : Finset (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) := (Finset.univ : Finset (Quotient (UnitaryBaseChange.CocompactLatticeForms.dcS (UnitaryBaseChange.rationalUnitaryInclusion (E := k) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) Kg))).image fun c => Quotient.out c
      have hprK : ∀ g ∈ Kg, G.pr g ∈ UnitaryTraceFormula.Kw w₁ (2 * n + 1) := by
        intro g hg
        rw [G.hpr]
        exact ((UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K_spl w₁ h₁ _).1 (hg w₁)
      have hjK : ∀ q ∈ UnitaryTraceFormula.Kw w₁ (2 * n + 1), G.j q ∈ Kg := by
        intro q hq w
        rw [G.hj]
        by_cases hw : w = w₁
        · subst hw; exact (dK q).2 hq
        by_cases hw' : w = UnitaryLift.cP w₁
        · subst hw'
          have hu : star (unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁ q).1 * (unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁ q).1 = 1 :=
            (unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁ q).2
          have hst := (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K_star w₁ _ ((dK q).2 hq)
          rw [eq_inv_of_mul_eq_one_left hu, map_inv] at hst
          exact (Subgroup.inv_mem_iff _).1 hst
        · rw [dne q w hw hw']; exact Subgroup.one_mem _
      obtain ⟨Q, hQK, hQ⟩ := ArtinAllFieldsProofs.LevelCosetRepresentatives.exists_finset_congruence_coset_reps w₁ (2 * n + 1) n'
      refine ⟨(X₀ ×ˢ Q).image fun aq => aq.1 * G.j aq.2, fun x => ?_⟩
      obtain ⟨γ, kk, hkk, e0⟩ : (UnitaryBaseChange.CocompactLatticeForms.dcS (UnitaryBaseChange.rationalUnitaryInclusion (E := k) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) Kg).r
          (Quotient.mk (UnitaryBaseChange.CocompactLatticeForms.dcS (UnitaryBaseChange.rationalUnitaryInclusion (E := k) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) Kg) x).out x :=
        Quotient.exact (Quotient.out_eq (Quotient.mk (UnitaryBaseChange.CocompactLatticeForms.dcS (UnitaryBaseChange.rationalUnitaryInclusion (E := k) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) Kg) x))
      set a := (Quotient.mk (UnitaryBaseChange.CocompactLatticeForms.dcS (UnitaryBaseChange.rationalUnitaryInclusion (E := k) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) Kg) x).out with ha
      have ha' : a ∈ X₀ := Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
      obtain ⟨h, hT, e⟩ := G.D.dec kk
      have hjk := hjK _ (hprK kk hkk)
      have hh : h ∈ G.U' := by
        refine (G.hU' h).2 ⟨hT, fun w => ?_⟩
        have : h = (G.j (G.pr kk))⁻¹ * kk := eq_inv_mul_of_mul_eq e.symm
        rw [this]
        exact Kg.mul_mem (Kg.inv_mem hjk) hkk w
      obtain ⟨q, hq', hqu⟩ := hQ (G.pr kk) (hprK kk hkk)
      refine ⟨UnitaryBaseChange.rationalUnitaryInclusion γ, ⟨γ, rfl⟩, a * G.j q, Finset.mem_image.2 ⟨(a, q), Finset.mem_product.2 ⟨ha', hq'⟩, rfl⟩,
        q⁻¹ * G.pr kk, hqu, h, hh, ?_⟩
      rw [e0, map_mul, map_inv]
      calc UnitaryBaseChange.rationalUnitaryInclusion γ * a * kk = UnitaryBaseChange.rationalUnitaryInclusion γ * a * (G.j (G.pr kk) * h) := by rw [← e]
        _ = _ := by group

end ArtinAllFieldsProofs.EligibleFormCount.Count
