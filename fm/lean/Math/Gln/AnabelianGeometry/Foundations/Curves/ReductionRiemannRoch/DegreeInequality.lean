import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.Transcendence
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.Statements

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem GrdNineBDeg_of (hF : GaussFundamentalInequality) : ReductionDegreeSumLe := by
  intro k₁ L _ _ _ p O z hS ι _ Wv Fb _ _ res hD hz
  classical
  have he : ∀ i, ∃ e : Fin (Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField O)
      {res i ⟨z, hz i⟩}) (Fb i)) → Fb i,
      LinearIndependent (IntermediateField.adjoin (IsLocalRing.ResidueField O) {res i ⟨z, hz i⟩}) e := by
    intro i
    by_cases h : Module.Finite (IntermediateField.adjoin (IsLocalRing.ResidueField O)
      {res i ⟨z, hz i⟩}) (Fb i)
    · exact ⟨Module.finBasis _ _, (Module.finBasis _ _).linearIndependent⟩
    · rw [Module.finrank_of_not_finite h]
      exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  choose e hei using he
  choose xx hxx using fun i j => (hD.2.2.2 i).1 (e i j)
  refine hF k₁ L p O z hS ι Wv hD.1 hD.2.1 _ (fun i j => (xx i j : L)) (fun i j => (xx i j).2) ?_
  intro i P hPO hval j n
  have hc : ∀ c : O, algebraMap k₁ L c ∈ Wv i := fun c => by
    have h : (c : k₁) ∈ (Wv i).comap (algebraMap k₁ L) := by rw [(hD.2.1 i).1]; exact c.2
    exact h
  let ψ : O →+* Wv i := RingHom.codRestrict ((algebraMap k₁ L).comp O.subtype) (Wv i) hc
  have hψ : ∀ c : O, res i (ψ c) = algebraMap _ (Fb i) (IsLocalRing.residue O c) := fun c =>
    (hD.2.2.2 i).2.2.1 c c.2 (hc c)
  choose Q hQ using fun j => (Polynomial.mem_lifts (f := O.subtype) (P j)).1
    ((Polynomial.lifts_iff_coeff_lifts (f := O.subtype) (P j)).2 (fun n => ⟨⟨_, hPO j n⟩, rfl⟩))
  have hcoe : ∀ j, (((Q j).eval₂ ψ ⟨z, hz i⟩ : Wv i) : L) = Polynomial.aeval z (P j) := by
    intro j
    rw [← hQ j, Polynomial.aeval_def, Polynomial.eval₂_map]
    exact Polynomial.hom_eval₂ (Q j) ψ (Wv i).subtype ⟨z, hz i⟩
  have hres : ∀ j, res i ((Q j).eval₂ ψ ⟨z, hz i⟩) =
      Polynomial.aeval (res i ⟨z, hz i⟩) ((Q j).map (IsLocalRing.residue O)) := by
    intro j
    rw [Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
    ext c
    exact hψ c
  let S' : Wv i := ∑ j, (Q j).eval₂ ψ ⟨z, hz i⟩ * xx i j
  have hS' : (S' : L) = ∑ j, Polynomial.aeval z (P j) * (xx i j : L) := by
    simp only [S']
    rw [show ((∑ j, (Q j).eval₂ ψ ⟨z, hz i⟩ * xx i j : Wv i) : L) =
      (Wv i).subtype (∑ j, (Q j).eval₂ ψ ⟨z, hz i⟩ * xx i j) from rfl, map_sum]
    simp only [map_mul]
    exact Finset.sum_congr rfl (fun j _ => by rw [← hcoe j]; rfl)
  have h0 : res i S' = 0 := ((hD.2.2.2 i).2.1 S').2 (by rw [hS']; exact hval)
  have hsum : ∑ j, res i ((Q j).eval₂ ψ ⟨z, hz i⟩) * e i j = 0 := by
    rw [← h0]; simp only [S', map_sum, map_mul, hxx]
  let c : Fin _ → IntermediateField.adjoin (IsLocalRing.ResidueField O) {res i ⟨z, hz i⟩} := fun j =>
    ⟨Polynomial.aeval (res i ⟨z, hz i⟩) ((Q j).map (IsLocalRing.residue O)),
      IntermediateField.algebra_adjoin_le_adjoin _ _
        (Polynomial.aeval_mem_adjoin_singleton _ _)⟩
  have hsm : ∀ j, c j • e i j = res i ((Q j).eval₂ ψ ⟨z, hz i⟩) * e i j := fun j => by
    rw [Algebra.smul_def, hres j]; rfl
  have hsum' : ∑ j, c j • e i j = 0 := by simp only [hsm]; exact hsum
  have hcj := Fintype.linearIndependent_iff.1 (hei i) c hsum' j
  have hz0 : Polynomial.aeval (res i ⟨z, hz i⟩) ((Q j).map (IsLocalRing.residue O)) = 0 :=
    congrArg Subtype.val hcj
  have hT := GrdNineBTrans_holds k₁ L p O z hS ι Wv Fb res hD i (hz i)
  have hQ0 : (Q j).map (IsLocalRing.residue O) = 0 := (transcendental_iff.1 hT) _ hz0
  have hcn : IsLocalRing.residue O ((Q j).coeff n) = 0 := by
    rw [← Polynomial.coeff_map, hQ0, Polynomial.coeff_zero]
  rw [← hQ j, Polynomial.coeff_map]
  exact (ValuationSubring.valuation_lt_one_iff O _).1 ((IsLocalRing.residue_eq_zero_iff _).1 hcn)
