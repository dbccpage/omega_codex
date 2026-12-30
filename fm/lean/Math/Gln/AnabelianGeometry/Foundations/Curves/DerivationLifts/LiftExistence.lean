import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.PBasisSubfield

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem derivationLiftExists_holds : DerivationLiftExists := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ hd L D hD
  have ht : Δ.t₀ ∈ C.FunctionSubfieldOver L := Subfield.subset_closure (Or.inl Δ.h₀)
  have hall := isPBasisCombination_of_mem_functionField hp hU hC Δ hd L
  have hDL : ∀ c ∈ L, D c ∈ L := fun c hc => (hD c hc c hc).1
  refine ⟨CoefficientDerivationLift C p Δ.t₀ L D, fun x hx x' hx' => ?_, fun c hc => ?_⟩
  · obtain ⟨ι, _, a, y, j, ha, hy, rfl⟩ := hall x hx
    obtain ⟨ι', _, a', y', j', ha', hy', rfl⟩ := hall x' hx'
    refine ⟨?_, ?_, ?_⟩
    · rw [derivation_pBasisCombinationValue hp hU hC Δ hd L hD a y j ha hy]
      exact mem_FL_of_isPBasisCombination ht ⟨ι, inferInstance, _, y, j, fun i => hDL _ (ha i), hy, rfl⟩
    · have hs : PBasisCombinationValue p Δ.t₀ a y j + PBasisCombinationValue p Δ.t₀ a' y' j' =
          PBasisCombinationValue p Δ.t₀ (Sum.elim a a') (Sum.elim y y') (Sum.elim j j') := by
        simp [PBasisCombinationValue, Fintype.sum_sum_type]
      rw [hs, derivation_pBasisCombinationValue hp hU hC Δ hd L hD _ _ _ (by rintro (i | i) <;> simp [ha, ha'])
        (by rintro (i | i) <;> simp [hy, hy']), derivation_pBasisCombinationValue hp hU hC Δ hd L hD a y j ha hy,
        derivation_pBasisCombinationValue hp hU hC Δ hd L hD a' y' j' ha' hy']
      simp [PBasisCombinationValue, Fintype.sum_sum_type]
    · have hY : ∀ q : ι × ι', MonomialProductFunction Δ.t₀ y y' j j' q ∈ C.FunctionSubfieldOver L := by
        intro q
        unfold MonomialProductFunction
        split_ifs
        · exact Subfield.mul_mem _ (hy q.1) (hy' q.2)
        · exact Subfield.mul_mem _ (Subfield.mul_mem _ (hy q.1) (hy' q.2)) ht
      rw [← pBasisCombinationValue_mul a a' y y' j j',
        derivation_pBasisCombinationValue hp hU hC Δ hd L hD _ _ _ (fun q => L.mul_mem (ha q.1) (ha' q.2)) hY,
        derivation_pBasisCombinationValue hp hU hC Δ hd L hD a y j ha hy,
        derivation_pBasisCombinationValue hp hU hC Δ hd L hD a' y' j' ha' hy']
      have e : (fun q : ι × ι' => D (a q.1 * a' q.2)) =
          fun q => (fun q : ι × ι' => a q.1 * D (a' q.2)) q + (fun q : ι × ι' => D (a q.1) * a' q.2) q := by
        funext q
        rw [(hD _ (ha q.1) _ (ha' q.2)).2.2]
        ring
      rw [e, pBasisCombinationValue_add]
      have h1 := pBasisCombinationValue_mul (t := Δ.t₀) a (fun i => D (a' i)) y y' j j'
      have h2 := pBasisCombinationValue_mul (t := Δ.t₀) (fun i => D (a i)) a' y y' j j'
      rw [h1, h2]
      ring
  · have e : algebraMap Ω C.F c =
        PBasisCombinationValue p Δ.t₀ (fun _ : Unit => c) (fun _ => 1) (fun _ => ⟨0, hp.pos⟩) := by
      simp [PBasisCombinationValue]
    rw [e, derivation_pBasisCombinationValue hp hU hC Δ hd L hD _ _ _ (fun _ => hc) (fun _ => Subfield.one_mem _)]
    simp [PBasisCombinationValue]

end PadicSections.G.Mv
