import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FilledCusps.DescentToQuotient
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FilledCusps.NormaliserSurjective
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FilledCusps.CuspMalnormal
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FilledCusps.PlaceTransport
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FilledCusps.PlaceDescent
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.CuspGeneratorNontrivial

noncomputable section
open Pointwise

namespace PadicSections.G.Kal

open B HR MultiplicityOne₂ GenusOneFreeBasis

theorem witness_descends_through_filled_point {l n m : ℕ} [Fact l.Prime] {G E E' : Type} [Group G] [TopologicalSpace G] [T2Space G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [T2Space E']
    (π : E →* G) (hπc : Continuous π) (c : Fin n → π.ker) (hKp : GenusZeroNumberField.Keeps π c)
    (σ : Fin m → Fin n) (hσ : Function.Injective σ)
    (q : E →* E') (hqc : Continuous q) (hqs : Function.Surjective q)
    (hqk : q.ker = (Subgroup.normalClosure ((fun j => (c j : E)) '' {j | j ∉ Set.range σ})).topologicalClosure)
    (π' : E' →* G) (hπq : π'.comp q = π) (c' : Fin m → π'.ker) (hc' : ∀ j, (c' j : E') = q (c (σ j)))
    (i₀ : Fin n) (s : G →* E') (hsN : ∀ e ∈ cuspGroupNormalizer π c i₀, s (π e) = q e)
    (C : Cv l) (lab : Fin n → HPlace C.k C.L) (Q : ℕ)
    (al : towerGaloisGroup₂ C.k C.L C.A l (Set.range lab) ≃ₜ* π.ker)
    (ph : twT C.k C.L C.A l (Set.range lab) ≃+* twT C.k C.L C.A l (Set.range lab)) (e : E)
    (hW : FrobeniusMarkingWitness π c C (Set.range lab) lab Q al ph e) (hS : twHypS (Set.range (lab ∘ σ))) :
    ∃ al' ph' W, FrobeniusMarkingWitness π' c' C (Set.range (lab ∘ σ)) (lab ∘ σ) Q al' ph' (s (π e)) ∧ CurveTraceFormula.lies W (lab i₀) ∧
      CurveTraceFormula.keeps ph' 1 W ∧
      ∀ a b : C.L, ph (algebraMap _ _ a) = algebraMap _ _ b → ph' (algebraMap _ _ a) = algebraMap _ _ b := by
  have hlp : l.Prime := Fact.out
  obtain ⟨f₁, hf₁⟩ := exists_inv_mul_mem_cuspGroupNormalizer π c i₀ hKp e
  set e₁ := (f₁ : E)⁻¹ * e with he₁
  set δ := al.symm f₁⁻¹ with hδ
  have hδe : (al δ : E) * e = e₁ := by rw [hδ, ContinuousMulEquiv.apply_symm_apply, InvMemClass.coe_inv]
  have hW1 := (witnessBasicProperties_holds l n hlp _ E π c C _ lab Q al ph e hW).2.1 δ
  rw [hδe] at hW1
  set ph₁ := ph.trans δ.toRingEquiv with hph₁
  obtain ⟨al', ph', hW', -, hag⟩ := FillingQuotientWitness.witness_descends_to_filling_quotient hlp π hπc c hKp σ hσ q hqc hqs hqk π' hπq
    c' hc' C lab Q al ph₁ e₁ hW1 hS
  have hse : s (π e) = q e₁ := by
    rw [← hsN e₁ hf₁, he₁, map_mul, map_inv, show π (f₁ : E) = 1 from f₁.2, inv_one, one_mul]
  obtain ⟨-, -, hSS, hF1, -, hcu, hrel⟩ := hW1
  obtain ⟨W₀, hW₀l, f₀, hf₀⟩ := hcu i₀
  have hmem0 := mem_stabilizer_iff_conj_mem_cuspGroup π c C _ al W₀ i₀ f₀ hf₀
  set W := towerPlaceComapGal (al.symm f₀) W₀ with hWdef
  have hmemW : ∀ σ', σ' ∈ twStab W ↔ al σ' ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i₀ := by
    intro σ'
    rw [hWdef, mem_stabilizer_towerPlaceComapGal_iff, hmem0]
    simp [mul_assoc]
  have hWl : CurveTraceFormula.lies W (lab i₀) := lies_towerPlaceComapGal _ W₀ _ hW₀l
  have hWo : twOverSet C.k C.L (Set.range lab) _ W.1 := ⟨lab i₀, ⟨i₀, rfl⟩, hWl⟩
  have hT : twTowHyp C.k C.L C.A l (Set.range lab) := CuspGeneratorNontrivial.towHyp C hlp _ hSS
  obtain ⟨α, -, hα⟩ := ((towerBasicProperties_holds l hlp C _ hSS).2.2.2.2 Q ph₁ hF1).1
  have hst : ∀ σ₁ σ₂, twIsConj ph₁ σ₁ σ₂ → (σ₁ ∈ twStab W ↔ σ₂ ∈ twStab W) := by
    intro σ₁ σ₂ h
    rw [hmemW, hmemW]
    have : al σ₂ = MulAut.conjNormal e₁ (al σ₁) :=
      Subtype.ext (by rw [coe_conjNormal_ker]; exact hrel σ₁ σ₂ h)
    rw [this]; exact hf₁ (al σ₁)
  have hkp := keeps_of_conj_keeps_stabilizer hT Q ph₁ hF1 (fun σ₁ => ⟨α σ₁, (hα σ₁ (α σ₁)).2 rfl⟩) W hWo hst
  obtain ⟨W', hW'l, hW'k⟩ := exists_lies_and_keeps_below (Set.range_comp_subset_range σ lab) ph₁ ph' hag W (lab i₀) hWl hkp
  refine ⟨al', ph', W', by rw [hse]; exact hW', hW'l, hW'k, fun a b hab => ?_⟩
  obtain ⟨y, hy1, hy2⟩ := hag (algebraMap _ _ a)
  have hy : y = algebraMap C.L _ a := Subtype.ext (by
    rw [hy1, IntermediateField.coe_algebraMap_apply, IntermediateField.coe_algebraMap_apply])
  have h1 : ph₁ (algebraMap C.L _ a) = algebraMap C.L _ b := by
    rw [hph₁, RingEquiv.trans_apply, hab]
    exact δ.commutes b
  apply Subtype.ext
  rw [← hy2, hy, h1, IntermediateField.coe_algebraMap_apply, IntermediateField.coe_algebraMap_apply]

end PadicSections.G.Kal
