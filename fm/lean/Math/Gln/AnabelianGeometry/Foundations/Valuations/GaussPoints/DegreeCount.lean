import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.ResidueIndex
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val)

namespace GaussResidueIndex
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem inv_mem_place_of_degree_count (hM1 : M1) (hM2 : M2) (hCn : ModelConstantsStatement) (M : GaussModel b F) {a : F}
    (htr : Transcendental Ω a)
    (hN : ∑ i, Module.finrank κ⟮M.red i a⟯ (M.Fb i) = Module.finrank Ω⟮a⟯ F)
    (hZ : ∀ w0 : M.SpecialFibrePlace, Transcendental κ (M.red w0.1 a) → Val w0.2 (M.red w0.1 a) 0 → M.Gd w0)
    (w : M.SpecialFibrePlace) (hw : ∀ w0 : M.SpecialFibrePlace, Transcendental κ (M.red w0.1 a) → Val w0.2 (M.red w0.1 a) 0 → ¬ M.SameChartValues w w0)
    (Q : HPlace Ω F) (hQ : M.PlaceReducesTo₂ Q w) : a⁻¹ ∈ Q.1 := by
  have : IsAlgClosed Ω := isAlgClosed_of_Bs b
  have : IsAlgClosed κ := b.ok.1.2.1
  have hF := M.ff.1
  have ha0 : a ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  have hsc : ∀ i, ∃ c : Ω, M.red i (algebraMap Ω F c * a) ≠ 0 ∧ (Transcendental κ (M.red i a) → c = 1) := by
    intro i
    by_cases ht : Transcendental κ (M.red i a)
    · refine ⟨1, ?_, fun _ => rfl⟩
      rw [map_one, one_mul]; exact fun h => ht (h ▸ isAlgebraic_zero)
    · obtain ⟨c, hc⟩ := (hM1 l Ω κ F b M M.t (Or.inl rfl)).2.1 i a ha0
      refine ⟨c, ?_, fun h => absurd h ht⟩
      have hmem : algebraMap Ω F c * a ∈ M.V i := ((M.V i).valuation_le_one_iff _).1 (le_of_eq hc)
      intro h0
      have hu : IsUnit (⟨_, hmem⟩ : M.V i) := ((M.V i).valuation_eq_one_iff _).2 hc
      have := hu.map (M.R i)
      rw [IntegralClosureSubalgebra.red_of hmem] at h0; rw [h0] at this; exact not_isUnit_zero this
  choose c' hc'0 hc'1 using hsc
  obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base Ω F hF).2.2.1 a ha0
  choose D' hD' using fun i => (PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1).2.2.1 _ (hc'0 i)
  have hD1 : ∀ i, Transcendental κ (M.red i a) → IsDivOf κ (M.Fb i) (M.red i a) (D' i) := by
    intro i ht; have := hD' i; rwa [hc'1 i ht, map_one, one_mul] at this
  obtain ⟨heq, _, hw2⟩ := hM2 l Ω κ F b M
  have hzpos : ∀ w0 : M.SpecialFibrePlace, Transcendental κ (M.red w0.1 a) → (0 < D' w0.1 w0.2 ↔ Val w0.2 (M.red w0.1 a) 0) := by
    intro w0 ht
    obtain ⟨s, hs⟩ := (PadicSections.V.CBaseT_base κ (M.Fb w0.1) (M.rd w0.1).1).2.1 w0.2
    rw [DivisorOfZerosDegree.val_zero_iff_valuation_lt_one, DivisorOfZerosDegree.lt_iff (hD1 w0.1 ht) hs]
  set Z : Finset M.SpecialFibrePlace := (Finset.univ.filter fun i => Transcendental κ (M.red i a)).sigma
    fun i => (D' i).support.filter (fun W => 0 < D' i W) with hZdef
  have hmemZ : ∀ w0 : M.SpecialFibrePlace, w0 ∈ Z ↔ Transcendental κ (M.red w0.1 a) ∧ 0 < D' w0.1 w0.2 := by
    intro w0
    rw [hZdef, Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter, Finsupp.mem_support_iff]
    constructor
    · rintro ⟨⟨_, h1⟩, _, h⟩; exact ⟨h1, h⟩
    · rintro ⟨h1, h⟩; exact ⟨⟨Finset.mem_univ _, h1⟩, ne_of_gt h, h⟩
  set P : HPlace Ω F → ℤ := fun Q => max (D Q) 0 with hP
  have hP0 : ∀ Q, 0 ≤ P Q := fun Q => le_max_right _ _
  have hDP : ∀ Q, D Q ≤ P Q := fun Q => le_max_left _ _
  have htot : (Module.finrank Ω⟮a⟯ F : ℤ) = D.support.sum P := DivisorOfZerosDegree.finrank_adjoin_eq_deg_zeros hF htr hD
  have hparts : (Module.finrank Ω⟮a⟯ F : ℤ) = Z.sum fun w0 => D' w0.1 w0.2 := by
    rw [← hN, Nat.cast_sum, hZdef, Finset.sum_sigma,
      ← Finset.sum_filter_of_ne (p := fun i => Transcendental κ (M.red i a))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have ht := (Finset.mem_filter.1 hi).2
      rw [DivisorOfZerosDegree.finrank_adjoin_eq_deg_zeros (M.rd i).1 ht (hD1 i ht), Finset.sum_filter]
      exact Finset.sum_congr rfl fun W _ => DivisorOfZerosDegree.max_eq _
    · intro i _ hne
      by_contra ht
      exact hne (by rw [fr0 (M.rd i).1 (not_not.1 ht)]; rfl)
  have hcn : ∀ w0 ∈ Z, D' w0.1 w0.2 = D.support.sum fun Q => if M.PlaceReducesTo₂ Q w0 then D Q else 0 := by
    intro w0 hw0
    obtain ⟨ht, hpos⟩ := (hmemZ w0).1 hw0
    have hG := hZ w0 ht ((hzpos w0 ht).1 hpos)
    have h := hCn l Ω κ F b M a D c' D' w0 ⟨ha0, hD⟩ (fun i => ⟨hc'0 i, hD' i⟩)
    have hL : (D.sum fun Q m => if M.PlaceReducesTo₂ Q w0 then m else 0) =
        D.support.sum fun Q => if M.PlaceReducesTo₂ Q w0 then D Q else 0 := rfl
    have hR : (∑ i, (D' i).sum fun W m => if M.SameChartValues w0 ⟨i, W⟩ then m else 0) = D' w0.1 w0.2 := by
      have e1 : ∀ i, ((D' i).sum fun W m => if M.SameChartValues w0 ⟨i, W⟩ then m else 0) =
          (D' i).support.sum fun W => if w0 = ⟨i, W⟩ then D' i W else 0 := by
        intro i
        refine Finset.sum_congr rfl fun W _ => ?_
        have : M.SameChartValues w0 ⟨i, W⟩ ↔ w0 = ⟨i, W⟩ :=
          ⟨fun hs => (hG.1 _ hs).symm, fun e => e ▸ heq.refl w0⟩
        simp only [this]
      simp only [e1]
      rw [← Finset.sum_sigma Finset.univ (fun i => (D' i).support) (fun x => if w0 = x then D' x.1 x.2 else 0),
        Finset.sum_ite_eq, if_pos]
      rw [Finset.mem_sigma]
      exact ⟨Finset.mem_univ _, Finsupp.mem_support_iff.2 (ne_of_gt hpos)⟩
    rw [← hR, ← h, hL]
  have hswap : (Z.sum fun w0 => D' w0.1 w0.2) =
      D.support.sum fun Q => ((Z.filter fun w0 => M.PlaceReducesTo₂ Q w0).card : ℤ) * D Q := by
    rw [Finset.sum_congr rfl hcn, Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ Q, (Z.filter fun w0 => M.PlaceReducesTo₂ Q w0).card ≤ 1 := by
    intro Q; rw [Finset.card_le_one]; intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    obtain ⟨htx, hpx⟩ := (hmemZ x).1 hx.1
    have hG := hZ x htx ((hzpos x htx).1 hpx)
    exact (hG.1 y (((hw2 x).2.1 Q y hx.2).1 hy.2)).symm
  have hle : ∀ Q ∈ D.support, ((Z.filter fun w0 => M.PlaceReducesTo₂ Q w0).card : ℤ) * D Q ≤ P Q := by
    intro Q _
    have h1 : ((Z.filter fun w0 => M.PlaceReducesTo₂ Q w0).card : ℤ) * D Q ≤ ((Z.filter fun w0 => M.PlaceReducesTo₂ Q w0).card : ℤ) * P Q :=
      mul_le_mul_of_nonneg_left (hDP Q) (by positivity)
    exact h1.trans (mul_le_of_le_one_left (hP0 Q) (by exact_mod_cast hcard Q))
  have heqs := (Finset.sum_eq_sum_iff_of_le hle).1 ((hswap.symm.trans hparts.symm).trans htot)
  by_contra hnot
  have h1 : 1 < Q.1.valuation a⁻¹ := by
    by_contra h; push Not at h; exact hnot ((Q.1.valuation_le_one_iff _).1 h)
  have hlt : Q.1.valuation a < 1 := by
    have := inv_lt_one_of_one_lt₀ h1
    rwa [map_inv₀, inv_inv] at this
  obtain ⟨s, hs⟩ := (PadicSections.V.CBaseT_base Ω F hF).2.1 Q
  have hpos : 0 < D Q := (DivisorOfZerosDegree.lt_iff hD hs).1 hlt
  have hQS : Q ∈ D.support := Finsupp.mem_support_iff.2 (ne_of_gt hpos)
  have he := heqs Q hQS
  have hPQ : P Q = D Q := max_eq_left (le_of_lt hpos)
  have hc : 0 < (Z.filter fun w0 => M.PlaceReducesTo₂ Q w0).card := by
    by_contra hc0; push Not at hc0
    have : (Z.filter fun w0 => M.PlaceReducesTo₂ Q w0).card = 0 := by omega
    rw [this, Nat.cast_zero, zero_mul, hPQ] at he; omega
  obtain ⟨w0, hw0⟩ := Finset.card_pos.1 hc
  rw [Finset.mem_filter] at hw0
  obtain ⟨ht0, hp0⟩ := (hmemZ w0).1 hw0.1
  exact hw w0 ht0 ((hzpos w0 ht0).1 hp0) (((hw2 w).2.1 Q w0 hQ).1 hw0.2)

end GaussResidueIndex
end PadicSections.G.LocalCurveModels
