import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.FixedPlaces
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.MembershipCriterion

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem exists_rationalPlace_notMem_sub_point (hAv : PlaceDivisorSixthStatement) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (E : C.Dv) (h : C.F) (hh : h ∈ B.LSp E)
    (h0 : h ≠ 0) : ∃ V : C.CurvePlace₂, C.IsRationalPointOver (k0 K k Ω) V ∧ h ∉ B.LSp (E - C.pnt V) := by
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨Q, hQi, hQp, -⟩ := hAv p K k Ω hp hU C hC ∅ ∅
  by_contra hcon
  push_neg at hcon
  set n : ℕ := (B.HDiv.deg E).toNat + 1 with hn
  have hin : h ∈ B.LSp (E - ∑ i ∈ Finset.range n, C.pnt (Q i)) := by
    rw [RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅] at hh ⊢
    intro W t ht
    by_cases hW : ∃ i ∈ Finset.range n, Q i = W
    · obtain ⟨i, hi, rfl⟩ := hW
      have e : (E - ∑ j ∈ Finset.range n, C.pnt (Q j)) (Q i) = (E - C.pnt (Q i)) (Q i) := by
        simp [Cv.pnt, Finsupp.single_apply, hQi.eq_iff, hi]
      rw [e]
      have h1 := hcon (Q i) (hQp i).1
      rw [RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅] at h1
      exact h1 _ t ht
    · push_neg at hW
      have e : (E - ∑ j ∈ Finset.range n, C.pnt (Q j)) W = E W := by
        simp only [Finsupp.sub_apply, Finsupp.finset_sum_apply, Cv.pnt, Finsupp.single_apply]
        rw [Finset.sum_eq_zero (fun j hj => by simp [hW j hj])]
        simp
      rw [e]; exact hh W t ht
  have hdeg : B.HDiv.deg (E - ∑ i ∈ Finset.range n, C.pnt (Q i)) < 0 := by
    rw [DivisorDegreeRank.divisor_deg_sub₁₀]
    have hs : B.HDiv.deg (∑ i ∈ Finset.range n, C.pnt (Q i)) = n := by
      have := map_sum (B.degHom Ω C.F) (fun i => C.pnt (Q i)) (Finset.range n)
      change B.HDiv.deg _ = ∑ i ∈ Finset.range n, B.HDiv.deg (C.pnt (Q i)) at this
      rw [this]
      simp [Cv.pnt, DivisorDegreeRank.divisor_deg_single_eq_coeff hC.1]
    rw [hs]
    have := Int.self_le_toNat (B.HDiv.deg E)
    omega
  have hbot := DivisorDegreeRank.riemannRochSpace_eq_bot_of_deg_neg₂ hC.1 hdeg
  rw [hbot] at hin
  exact h0 ((Submodule.mem_bot _).1 hin)

theorem exists_pt_ell_add_pnt_eq (hAv : PlaceDivisorSixthStatement) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (E : C.Dv) (hE : E.deg = (C.g : ℤ) - 1)
    (h1 : 1 ≤ C.ℓ E) : ∃ Q₀ : C.CurvePlace₂, C.IsRationalPointOver (k0 K k Ω) Q₀ ∧ C.ℓ (E + C.pnt Q₀) = C.ℓ E := by
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨Kc, -, hRR⟩ := RiemannRochInterpolation.canon hC.1 hC.2.1
  have r1 := hRR E
  unfold Cv.ℓ at h1 ⊢
  have hpos : 0 < Module.finrank Ω (B.LSp (Kc - E)) := by omega
  have hne : B.LSp (Kc - E) ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at hpos; exact lt_irrefl _ hpos
  obtain ⟨h, hh, h0⟩ := (Submodule.ne_bot_iff _).1 hne
  obtain ⟨Q₀, hQ₀, hn⟩ := exists_rationalPlace_notMem_sub_point hAv p K k Ω hp hU C hC (Kc - E) h hh h0
  refine ⟨Q₀, hQ₀, ?_⟩
  have r2 := hRR (E + C.pnt Q₀)
  have ek : Kc - (E + C.pnt Q₀) = Kc - E - C.pnt Q₀ := by abel
  rw [ek] at r2
  have hp0 : (0 : C.Dv) ≤ C.pnt Q₀ := by
    unfold Cv.pnt; exact Finsupp.single_nonneg.2 zero_le_one
  have hfin1 := (hC.2.1.1 (Kc - E)).1
  have hfin2 := (hC.2.1.1 (E + C.pnt Q₀)).1
  have hlt : Module.finrank Ω (B.LSp (Kc - E - C.pnt Q₀)) < Module.finrank Ω (B.LSp (Kc - E)) := by
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (Cv.riemannRochSpace_LSp_mono (sub_le_self _ hp0)) ?_
    intro heq; exact hn (heq ▸ hh)
  have hle : Module.finrank Ω (B.LSp E) ≤ Module.finrank Ω (B.LSp (E + C.pnt Q₀)) :=
    Submodule.finrank_mono (Cv.riemannRochSpace_LSp_mono (le_add_of_nonneg_right hp0))
  have hd : B.HDiv.deg (E + C.pnt Q₀) = B.HDiv.deg E + 1 := by
    rw [DivisorDegreeRank.divisor_deg_add₁₁, Cv.pnt, DivisorDegreeRank.divisor_deg_single_eq_coeff hC.1]
  rw [hd] at r2
  omega

end PadicSections.G.ThetaVarieties
