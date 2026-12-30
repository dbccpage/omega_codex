import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverOverTilt.TeichmullerLift
import Gln.AnabelianGeometry.Foundations.LocalFields.PrincipalUnits.SquareRootUnique
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

def TeichmullerFinset (l : ℕ) [Fact l.Prime] : Finset ℂ_[l] :=
  ((X ^ (l ^ 2) - X : Polynomial ℂ_[l]).roots.toFinset)

theorem mem_teichmullerFinset_iff {l : ℕ} [Fact l.Prime] (c : ℂ_[l]) : c ∈ TeichmullerFinset l ↔ c ^ l ^ 2 = c := by
  have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  have hne : (X ^ (l ^ 2) - X : Polynomial ℂ_[l]) ≠ 0 := by
    apply Polynomial.Monic.ne_zero; apply Polynomial.monic_X_pow_sub; rw [degree_X]
    exact_mod_cast (by nlinarith : 1 < l ^ 2)
  simp [TeichmullerFinset, Multiset.mem_toFinset, mem_roots hne, IsRoot, sub_eq_zero]

def TeichmullerAdjoinField (l : ℕ) [Fact l.Prime] : FinitePadicSubfield l :=
  ⟨IntermediateField.adjoin ℚ_[l] ((TeichmullerFinset l : Finset ℂ_[l]) : Set ℂ_[l]), by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    have hx' := (mem_teichmullerFinset_iff x).mp hx
    refine ⟨X ^ (l ^ 2) - X, ?_, ?_⟩
    · apply Polynomial.monic_X_pow_sub; rw [degree_X]
      have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
      exact_mod_cast (by nlinarith : 1 < l ^ 2)
    · simp [hx']⟩

theorem nonempty_supersingularLift_of_teichmullerAdjoinField_le (hG0 : G0) (hG1 : G1) (hC1 : C1) {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ]
    (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (hl : l ≠ 2) (hS : IsSupersingularParameter l ε a) :
    ∀ (k : FinitePadicSubfield l) (ρ : ℝ) (f : ℕ) (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R),
      (TeichmullerAdjoinField l).1 ≤ k.1 → Nonempty (El P b a ε) := by
  intro k ρ f R _ P hk
  have hkT : ∀ c : ℂ_[l], c ^ l ^ 2 = c → c ∈ k.1 := fun c hc =>
    hk (IntermediateField.subset_adjoin _ _ ((mem_teichmullerFinset_iff c).mpr hc))
  obtain ⟨c, hcq, hca⟩ := exists_teichmuller_lift b a hS.2.1
  have hO := b.ok.2.2.1
  have hc1 : ‖b.j c‖ ≤ 1 := (hO c).mp c.2
  let la : IntegerSubring₃ k := ⟨b.j c, Subring.subset_closure ⟨hkT _ hcq, hc1⟩⟩
  have hla1 : ‖b.j c‖ = 1 := norm_eq_one_of_residue_ne_zero b c (by rw [hca]; exact hS.1.2.1)
  have hla2 : ‖b.j c - 1‖ = 1 := by
    have := norm_eq_one_of_residue_ne_zero b (c - 1) (by rw [map_sub, map_one, hca, sub_ne_zero]; exact hS.1.2.2)
    simpa using this
  have hU : IsUltrametricDist (IntegerSubring₃ k) := inferInstance
  obtain ⟨D, hD⟩ := hG0 (IntegerSubring₃ k) la hU (by
      show ‖((1 : IntegerSubring₃ k) : ℂ_[l])‖ ≤ 1; simp) (by show ‖b.j c‖ ≤ 1; exact hc1)
  obtain ⟨K, nK, C, md, ⟨V⟩⟩ := hC1 l f 0 k ρ R P D
  have hι : C.ι = (IntegerSubring₃ k).subtype := V.md.1
  have hιa : C.ι la = b.j c := by rw [hι]; rfl
  obtain ⟨⟨γ, hγ⟩, -⟩ := hG1 (IntegerSubring₃ k) ℂ_[l] K D C la hD inferInstance (PadicSections.G.CyclicCoverCharacterSums.padicComplex_norm_two_eq_one hl)
    (by rw [hιa]; exact hla1) (by rw [hιa]; exact hla2)
  have key : ∀ t : ℂ_[l], C.ι la = t → ∃ γ' : C.toCe.Q → Pt t, ReadsClassesAsPointsNearZero C t γ' := by
    rintro t rfl; exact ⟨γ, hγ⟩
  obtain ⟨γ', hγ'⟩ := key _ hιa
  refine ⟨{ D := D, K := K, nk := nK, C := C, md := md, V := V, la := la, γ := γ', ok := ?_ }⟩
  refine ⟨hl, hS, ?_, hkT, ⟨c, rfl, hca⟩, hD, hγ'⟩
  apply Subtype.ext; simpa using hcq
end PadicSections.G.LocalCurveModels
