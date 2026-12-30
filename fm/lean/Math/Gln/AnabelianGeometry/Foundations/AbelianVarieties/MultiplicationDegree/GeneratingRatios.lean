import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.FiniteCompositum
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.GeneratingSectionsStatement

noncomputable section

open Classical

namespace PadicSections.G.SectionGeneratorData

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree PadicSections.G.DegreeQuotientField PadicSections.G.SectionRatioAlgebraic PadicSections.G.SectionGeneratorsGradedCount PadicSections.G.PointFieldAlgebraic
  PadicSections.G.FiniteGenerationOfExtension PadicSections.G.SectionPowerFiniteSup IntermediateField

theorem gens_data (hPp : MultiplicationByIntegerProperty) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (Z : T.M) :
    ∃ (q : ℕ) (Nq : Fin q → ℕ) (fq gq : Fin q → T.M → Ω),
      (∀ i, 2 ≤ Nq i ∧ fq i ∈ T.Sec (k0 K k Ω) (Nq i) 0 ∧ gq i ∈ T.Sec (k0 K k Ω) (Nq i) 0 ∧
        gq i Z ≠ 0) ∧
      SectionRatioField K k Ω T Z ≤ k0 K k Ω ⊔ adjoin K (Set.range fun i => fq i Z / gq i Z) := by
  have hc0 := Products₂.c0 p K k Ω hp hU
  have hC : IsAlgClosedFiniteTrdeg (k0 K k Ω) := hc0.1
  have hF0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  obtain ⟨m, hm, hmp⟩ := m_cop hp
  obtain ⟨N, ψ, hψ, hψ0, hψi⟩ := Products₂.ps p K k Ω hp hU h T hT m hm hmp
  have hm2 : 2 ≤ m ^ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> norm_num
  obtain ⟨j0, hj0⟩ := hψ0 Z
  set Fψ := k0 K k Ω ⊔ adjoin K (Set.range fun j => ψ j Z / ψ j0 Z) with hFψ
  have hQs : ∀ (Nn : ℕ) (f g : T.M → Ω), 2 ≤ Nn → f ∈ T.Sec (k0 K k Ω) Nn 0 →
      g ∈ T.Sec (k0 K k Ω) Nn 0 → g Z ≠ 0 → f Z / g Z ∈ SectionRatioField K k Ω T Z :=
    fun Nn f g hN hf hg hgZ => le_sup_right (a := k0 K k Ω)
      (subset_adjoin K _ ⟨Nn, f, g, hN, hf, hg, hgZ, rfl⟩)
  have hFψQ : Fψ ≤ SectionRatioField K k Ω T Z := by
    refine sup_le le_sup_left (adjoin_le_iff.2 ?_)
    rintro _ ⟨j, rfl⟩
    exact hQs _ _ _ hm2 (hψ j) (hψ j0) hj0
  have hQE := (dgQ_of hPp p K k Ω hp hU h T hT Z).1
  have htr2 : Algebra.trdeg K (T.fl Z) < Cardinal.aleph0 :=
    lt_of_le_of_lt (hT.o5b _) Cardinal.natCast_lt_aleph0
  obtain ⟨L1, hL1, hle1, -⟩ := hc0.2.2.1 (k0 K k Ω) (T.fl Z) hC.2 htr2
  have htrF : Algebra.trdeg K Fψ < Cardinal.aleph0 :=
    lt_of_le_of_lt (PadicSections.G.TranscendenceDegreeSupBound.trdeg_mono (hFψQ.trans (hQE.trans hle1))) hL1.2
  have halg := isAlgebraic_of_mem_fl_of_ratios_mem hp hU T hT Z hm2 ψ hψ hψi j0 hj0 Fψ le_sup_left
    (fun j => le_sup_right (a := k0 K k Ω) (subset_adjoin K _ ⟨j, rfl⟩)) htrF
  have hfinE : relfinrank Fψ (PointFieldOverBase K k Ω T Z) ≠ 0 :=
    fin_sup Fψ (T.fl Z) (k0 K k Ω) le_sup_left (hT.o5a Z) halg (hFψQ.trans hQE)
  have hfinQ : relfinrank Fψ (SectionRatioField K k Ω T Z) ≠ 0 := by
    intro h0; apply hfinE; rw [← relfinrank_mul_relfinrank hFψQ hQE, h0, zero_mul]
  have hQle : SectionRatioField K k Ω T Z ≤ Fψ ⊔ adjoin K (SectionRatiosAt K k Ω T Z) := sup_le_sup_right le_sup_left _
  obtain ⟨t, htS, htQ⟩ := fin_gen Fψ (SectionRatioField K k Ω T Z) (SectionRatiosAt K k Ω T Z) hQle hFψQ hfinQ
  have hrep : ∀ i : Fin t.card, ∃ (Nn : ℕ) (f g : T.M → Ω), 2 ≤ Nn ∧ f ∈ T.Sec (k0 K k Ω) Nn 0 ∧
      g ∈ T.Sec (k0 K k Ω) Nn 0 ∧ g Z ≠ 0 ∧ ((t.equivFin.symm i : t) : Ω) = f Z / g Z :=
    fun i => htS (t.equivFin.symm i).2
  choose Nr fr gr hNr hfr hgr hgrZ hxr using hrep
  let q := N + t.card
  let Nq : Fin q → ℕ := Fin.append (fun _ : Fin N => m ^ 2) Nr
  let fq : Fin q → T.M → Ω := Fin.append ψ fr
  let gq : Fin q → T.M → Ω := Fin.append (fun _ : Fin N => ψ j0) gr
  have hq : ∀ i : Fin q, 2 ≤ Nq i ∧ fq i ∈ T.Sec (k0 K k Ω) (Nq i) 0 ∧
      gq i ∈ T.Sec (k0 K k Ω) (Nq i) 0 ∧ gq i Z ≠ 0 := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Nq, fq, gq, Fin.append_left]
      exact ⟨hm2, hψ j, hψ j0, hj0⟩
    · simp only [Nq, fq, gq, Fin.append_right]
      exact ⟨hNr j, hfr j, hgr j, hgrZ j⟩
  refine ⟨q, Nq, fq, gq, hq, htQ.trans (sup_le ?_ ?_)⟩
  · refine sup_le le_sup_left (adjoin_le_iff.2 ?_)
    rintro _ ⟨j, rfl⟩
    apply le_sup_right (a := k0 K k Ω)
    apply subset_adjoin
    refine ⟨Fin.castAdd t.card j, ?_⟩
    simp only [fq, gq, Fin.append_left]
  · rw [adjoin_le_iff]
    intro x hx
    apply le_sup_right (a := k0 K k Ω)
    apply subset_adjoin
    refine ⟨Fin.natAdd N (t.equivFin ⟨x, hx⟩), ?_⟩
    have e := hxr (t.equivFin ⟨x, hx⟩)
    rw [Equiv.symm_apply_apply] at e
    simp only [fq, gq, Fin.append_right]
    exact e.symm

end PadicSections.G.SectionGeneratorData
