import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.RegularDerivationVanishes

noncomputable section

open Classical

namespace PadicSections.G.LiftUniqueness₂

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.SubfieldTranscendenceDegree PadicSections.G.RegularDerivationVanishes

theorem liftUniqueness_of_derivation_of_residue (hDn0 : CurveFormAuxiliaryA) (hDe : DerivationStatement) (hKa0 : KodairaSpencerStatement) (hRs : ResidueStatement) (hGn : PlaceDivisorTowerClause) : U1U := by
  intro p k Ω _ _ _ hp hUm C hC hg L F₁ hSL hF δ hδ hδL hreg
  have hΩ : IsAlgClosed Ω := hUm.2.2.1
  have hUmL : IsUniversalDomain p L k Ω := universalDomain_of_purelyInseparable hp hUm (fun c => by
    obtain ⟨e, he⟩ := hSL.2 c
    exact ⟨e, ⟨_, he⟩, rfl⟩)
  have hrange : (algebraMap L k).fieldRange = L := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩; exact y.2
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  have hF' : IsFormOver₂ C (algebraMap L k).fieldRange F₁ := by rw [hrange]; exact hF
  obtain ⟨v, hMd, -⟩ := hDn0 p L k Ω hp hUmL hUm hSL.1 C hC F₁ hF'
  obtain ⟨Δ⟩ := hDe p L k Ω hp hUmL (Cv.dn L C F₁ v) hMd
  have hD0 : DerOn (⊥ : IntermediateField L Ω).toSubfield (fun _ => (0 : Ω)) := by
    intro a _ b _
    simp
  obtain ⟨-, -, hu, -⟩ := hKa0 p L k Ω hp hUmL (Cv.dn L C F₁ v) hMd Δ ⊥ (fun _ => 0) hD0
  obtain ⟨hGn1, -⟩ := hGn p L k Ω hp hUmL (Cv.dn L C F₁ v) hMd
  have hdeg : B.HDiv.deg (-Δ.K₀) < 0 := by
    obtain ⟨-, hd, -⟩ := hRs p L k Ω hp hUmL (Cv.dn L C F₁ v) hMd Δ
    rw [RiemannRochInterpolation.deg_neg, hd]
    have : (2 : ℤ) ≤ ((Cv.dn L C F₁ v).g : ℤ) := by exact_mod_cast hg
    linarith
  have himg : ∀ a ∈ (⊥ : IntermediateField L Ω), algebraMap Ω C.F a ∈ F₁ ∧
      δ (algebraMap Ω C.F a) = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 ha
    have h0 : algebraMap L Ω c = algebraMap k Ω (c : k) := IsScalarTower.algebraMap_apply L k Ω c
    have h1 : algebraMap Ω C.F (algebraMap L Ω c) = algebraMap k C.F (c : k) := by
      rw [h0]; exact (IsScalarTower.algebraMap_apply k Ω C.F (c : k)).symm
    refine ⟨?_, hδL _ (Subfield.mem_map.2 ⟨c, c.2, h0.symm⟩)⟩
    rw [h1]
    exact hF.1 (Subfield.mem_map.2 ⟨c, c.2, rfl⟩)
  have hFL : (Cv.dn L C F₁ v).FunctionSubfieldOver ⊥ = (Cv.dn L C F₁ v).F₀ := by
    apply le_antisymm
    · rw [Cv.FunctionSubfieldOver, Subfield.closure_le]
      refine Set.union_subset (fun f hf => hf) ?_
      rintro _ ⟨a, ha, rfl⟩
      exact (himg a ha).1
    · intro f hf
      exact Subfield.subset_closure (Or.inl hf)
  exact core (Cv.dn L C F₁ v) hC.1 Δ hu hGn1 hdeg hFL δ hδ (fun a ha => (himg a ha).2) hreg

end PadicSections.G.LiftUniqueness₂
