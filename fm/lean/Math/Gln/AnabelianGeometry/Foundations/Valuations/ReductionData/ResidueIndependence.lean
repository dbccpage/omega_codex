import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.ResidueInclusion

noncomputable section

namespace PadicSections
namespace G

open Polynomial

section
variable {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] (O : ValuationSubring k₁)
  (W : ValuationSubring L) (h : W.comap (algebraMap k₁ L) = O)
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (res : W →+* Fb)

theorem grdDataExGlueB_coe (P : O[X]) (zW : W) :
    ((P.eval₂ (grdDataExGlueA_hom O W h) zW : W) : L) =
      aeval (zW : L) (P.map O.subtype) := by
  rw [aeval_def, eval₂_map]
  exact Polynomial.hom_eval₂ P (grdDataExGlueA_hom O W h) W.subtype zW

theorem grdDataExGlueB_res
    (hc : ∀ (c : k₁) (hc : c ∈ O) (h' : algebraMap k₁ L c ∈ W),
      res ⟨_, h'⟩ = algebraMap _ Fb (IsLocalRing.residue O ⟨c, hc⟩))
    (P : O[X]) (zW : W) :
    res (P.eval₂ (grdDataExGlueA_hom O W h) zW) =
      aeval (res zW) (P.map (IsLocalRing.residue O)) := by
  rw [aeval_def, eval₂_map, Polynomial.hom_eval₂]
  congr 1
  ext c
  simp only [RingHom.comp_apply]
  exact hc c.1 c.2 _

end

section
variable {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] {O : ValuationSubring k₁} {z : L}
  {W : ValuationSubring L} {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
  {res : W →+* Fb}

theorem grdDataExGlueB_trans (hG : GrdGauss O z W) (hz : z ∈ W)
    (hc : ∀ (c : k₁) (hc : c ∈ O) (h' : algebraMap k₁ L c ∈ W),
      res ⟨_, h'⟩ = algebraMap _ Fb (IsLocalRing.residue O ⟨c, hc⟩))
    (hker : ∀ a, res a = 0 ↔ W.valuation (a : L) < 1) :
    Transcendental (IsLocalRing.ResidueField O) (res ⟨z, hz⟩) := by
  rintro ⟨P, hP0, hPz⟩
  obtain ⟨P', rfl⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective P
  have h1 : res (P'.eval₂ (grdDataExGlueA_hom O W hG.1) ⟨z, hz⟩) = 0 := by
    rw [grdDataExGlueB_res O W hG.1 res hc]; exact hPz
  have h2 := (hker _).1 h1
  rw [grdDataExGlueB_coe] at h2
  apply hP0
  ext n
  rw [coeff_map, coeff_zero]
  by_contra hne
  have hu : O.valuation (P'.coeff n : k₁) = 1 := by
    have : IsUnit (P'.coeff n) := by
      by_contra hnu
      exact hne ((IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hnu))
    exact (O.valuation_eq_one_iff _).1 this
  have h3 := hG.2 (P'.map O.subtype) (fun i => by rw [coeff_map]; exact (P'.coeff i).2)
    ⟨n, by rw [coeff_map]; exact hu⟩
  rw [h3] at h2
  exact lt_irrefl _ h2

theorem grdDataExGlueB_ind (hG : GrdGauss O z W) (hz : z ∈ W)
    (hc : ∀ (c : k₁) (hc : c ∈ O) (h' : algebraMap k₁ L c ∈ W),
      res ⟨_, h'⟩ = algebraMap _ Fb (IsLocalRing.residue O ⟨c, hc⟩))
    (hker : ∀ a, res a = 0 ↔ W.valuation (a : L) < 1) {m : ℕ} (y : Fin m → Fb)
    (hy : LinearIndependent (IntermediateField.adjoin (IsLocalRing.ResidueField O)
      {res ⟨z, hz⟩}) y) (xW : Fin m → W) (hxy : ∀ j, res (xW j) = y j)
    (P : Fin m → k₁[X]) (hPO : ∀ j n, (P j).coeff n ∈ O)
    (hlt : W.valuation (∑ j, aeval z (P j) * (xW j : L)) < 1) :
    ∀ j n, O.valuation ((P j).coeff n) < 1 := by
  have hl : ∀ j, ∃ P' : O[X], P'.map O.subtype = P j := fun j =>
    (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2
      (fun n => ⟨⟨_, hPO j n⟩, rfl⟩))
  choose P' hP' using hl
  set zW : W := ⟨z, hz⟩ with hzW
  set E : W := ∑ j, (P' j).eval₂ (grdDataExGlueA_hom O W hG.1) zW * xW j with hE
  have hEc : (E : L) = ∑ j, aeval z (P j) * (xW j : L) := by
    rw [show (E : L) = W.subtype E from rfl, hE, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    exact congrArg (· * (xW j : L)) ((grdDataExGlueB_coe O W hG.1 (P' j) zW).trans (by rw [hP' j]))
  have hE0 : res E = 0 := (hker E).2 (by rw [hEc]; exact hlt)
  rw [hE, map_sum] at hE0
  simp only [map_mul, grdDataExGlueB_res O W hG.1 res hc, hxy] at hE0
  set gen := IntermediateField.AdjoinSimple.gen (IsLocalRing.ResidueField O) (res zW)
  have hcoe : ∀ p : (IsLocalRing.ResidueField O)[X], ((aeval gen p : _) : Fb) = aeval (res zW) p :=
    fun p => (aeval_algHom_apply (IntermediateField.val _) gen p).symm
  have hg : ∑ j, (aeval gen ((P' j).map (IsLocalRing.residue O))) • y j = 0 := by
    rw [← hE0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hcoe]
  have h0 := Fintype.linearIndependent_iff.1 hy _ hg
  intro j n
  have h1 : aeval (res zW) ((P' j).map (IsLocalRing.residue O)) = 0 := by
    rw [← hcoe, h0 j]; rfl
  have h2 : (P' j).map (IsLocalRing.residue O) = 0 := by
    by_contra hne
    exact grdDataExGlueB_trans hG hz hc hker ⟨_, hne, h1⟩
  have h3 : IsLocalRing.residue O ((P' j).coeff n) = 0 := by
    rw [← coeff_map, h2, coeff_zero]
  rw [← hP' j, coeff_map]
  exact (ValuationSubring.valuation_lt_one_iff O _).1
    ((IsLocalRing.residue_eq_zero_iff _).1 h3)

end

end G
end PadicSections
