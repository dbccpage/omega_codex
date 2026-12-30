import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantalTheta.VanishingLocus

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem divisor_sub_point_le (Z : C.Dv) (V : C.CurvePlace₂) : Z - C.pnt V ≤ Z := by
  intro W
  simp only [pnt, Finsupp.sub_apply, Finsupp.single_apply]
  split_ifs <;> omega

theorem exists_Rr_of_deg_eq_genus (hC : C.IsCurveModel) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {d : C.Dv → Ω} (hd : IsThetaDeterminant Φ d)
    {Z : C.Dv} (hZd : Z.deg = (C.g : ℤ)) : ∃ h : C.F, IsLeadingCoeffRepresentative Φ d Z h := by
  have hdg := place_deg_eq_one_of_hasLaurentCoefficients hc Φ
  obtain ⟨E, -, hD₀, hZ, hE⟩ := exists_level_ge_three_divisors hc Φ 0 Φ.D₀ Z
  obtain ⟨hfZ, hcZ⟩ := finite_poleIndex_and_card_eq_deg_sub_deg hdg hZ
  obtain ⟨hf0, hc0⟩ := finite_poleIndex_and_card_eq_deg_sub_deg hdg hD₀
  have hrank0 := finrank_riemannRochSpace_eq_card_poleIndex hC hc Φ hD₀
  have hdeg0 := Φ.hdeg
  have h0m : Nat.card (C.I Φ.D₀ (2 • E)) = Nat.card (C.I Z (2 • E)) + 1 := by omega
  have hrank : Module.finrank Ω (B.LSp (2 • E)) = Nat.card (C.I Z (2 • E)) + 1 := by omega
  have : FiniteDimensional Ω (B.LSp (2 • E)) := (hC.2.1.1 _).1
  let f := Module.finBasisOfFinrankEq Ω (B.LSp (2 • E)) hrank
  obtain ⟨e', me'⟩ := exists_monotone_equiv_poleIndex Φ Z (2 • E)
  obtain ⟨e₀r, me₀r⟩ := exists_monotone_equiv_poleIndex Φ Φ.D₀ (2 • E)
  let e₀ : Fin (Nat.card (C.I Z (2 • E)) + 1) ≃ C.I Φ.D₀ (2 • E) := (finCongr h0m.symm).trans e₀r
  have me₀ : Φ.Mono (fun i => (e₀ i).1) := fun i i' h => me₀r _ _ h
  let N : Matrix (Fin (Nat.card (C.I Z (2 • E)))) (Fin (Nat.card (C.I Z (2 • E)) + 1)) Ω :=
    Matrix.of fun k j => C.cf (e' k).1.1 (Φ.t (e' k).1.1) (e' k).1.2 (f j : C.F)
  set δ := (Φ.mat (fun i => (e₀ i).1) fun j => (f j : C.F)).det with hδdef
  have hδ : δ ≠ 0 := by
    rw [Ne, hδdef, coeffMatrix_det_eq_zero_iff_dim_ne_zero hC hc Φ Φ.D₀ (2 • E) _ f e₀ hD₀, not_not]
    exact Φ.hℓ
  let h : C.F := ∑ j, (δ⁻¹ * PadicSections.G.CofactorLaplace.cof N j) • (f j : C.F)
  have hcf : ∀ x : C.CurvePlace₂ × ℤ, C.cf x.1 (Φ.t x.1) x.2 h =
      δ⁻¹ * ∑ j, PadicSections.G.CofactorLaplace.cof N j * C.cf x.1 (Φ.t x.1) x.2 (f j : C.F) := by
    intro x
    rw [laurentCoeff_sum_smul₂ hc (Φ.ht x.1), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hB : h ∈ B.LSp (2 • E) := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (f j).2
  refine ⟨h, (forall_coeff_eq_zero_iff_mem_riemannRochSpace hc Φ hB).1 fun x => ?_, fun V => ?_⟩
  · rw [hcf x.1]
    have hx : (e' (e'.symm x)).1 = x.1 := congrArg Subtype.val (e'.apply_symm_apply x)
    have h1 := PadicSections.G.CofactorLaplace.cof_row N (e'.symm x)
    simp only [N, Matrix.of_apply, hx] at h1
    rw [h1, mul_zero]
  · have hA : Z - C.pnt V ≤ 2 • E := le_trans (divisor_sub_point_le Z V) hZ
    have hMeanInnerSubDegree : (Z - C.pnt V).deg = (C.g : ℤ) - 1 := by
      rw [curveDivisor_deg_sub, hZd, pnt, deg_single_one_of_place_deg_one₂ hdg]
    obtain ⟨hfA, hcA⟩ := finite_poleIndex_and_card_eq_deg_sub_deg hdg hA
    have hAm : Nat.card (C.I (Z - C.pnt V) (2 • E)) = Nat.card (C.I Z (2 • E)) + 1 := by omega
    obtain ⟨er, mer⟩ := exists_monotone_equiv_poleIndex Φ (Z - C.pnt V) (2 • E)
    let e : Fin (Nat.card (C.I Z (2 • E)) + 1) ≃ C.I (Z - C.pnt V) (2 • E) :=
      (finCongr hAm.symm).trans er
    have me : Φ.Mono (fun i => (e i).1) := fun i i' h => mer _ _ h
    have hth := hd (Z - C.pnt V) E _ f e e₀ me me₀ hMeanInnerSubDegree hA hD₀ hE
    obtain ⟨p, hp1, hp2, hp3⟩ := exists_position_succAbove_eq Φ V hZ e e' me me'
    have hlap := PadicSections.G.CofactorLaplace.laplace (Φ.mat (fun i => (e i).1) fun j => (f j : C.F)) p N
      (fun k j => by simp only [Frm.mat, Matrix.of_apply, N, hp2 k])
    have hMp : ∀ j, (Φ.mat (fun i => (e i).1) fun j => (f j : C.F)) p j =
        C.cf V (Φ.t V) (Z V) (f j : C.F) := fun j => by simp only [Frm.mat, Matrix.of_apply, hp1]
    have hcfV := hcf (V, Z V)
    simp only at hcfV
    have key : d (Z - C.pnt V) * δ = ((-1 : Ω) ^ (p : ℕ) * C.cf V (Φ.t V) (Z V) h) * δ := by
      rw [← hth, hlap, hcfV]
      simp_rw [hMp]
      field_simp
    have hev : ∀ W, Even ((2 • E) W) := fun W => ⟨E W, by simp [two_nsmul]⟩
    rw [mul_right_cancel₀ hδ key, ← zpow_natCast, hp3, neg_one_zpow_sum_filter_lt_eq_frameSign Φ Z (2 • E) V hev]

end Cv

end PadicSections.G.ThetaVarieties
