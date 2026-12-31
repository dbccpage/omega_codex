import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.Approximation
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem kernelFunctionLift_of (h2a : BadPlacesInMonicChart) (h2b : SectionWithPrescribedZeros) (hM2 : M2) (hM3 : M3) (hM6 : M6) (hCn : ModelConstantsStatement) :
    KernelFunctionLift := by
  intro l _ Ω κ F _ _ _ _ b M
  have : IsAlgClosed κ := b.ok.1.2.1
  have hfin := (hM3 l Ω κ F b M).1
  obtain ⟨m, hmo, hmd, hbad, hpole⟩ := h2a l Ω κ F b M hfin
  obtain ⟨hff, hM6'⟩ := hM6 l Ω κ F b M m hmo hmd
  let M' : GaussModel b F := {M with t := (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹, ff := hff}
  obtain ⟨-, n, hn⟩ := hM3 l Ω κ F b M'
  refine ⟨n + 1, fun h hh0 hh1 => ?_⟩
  choose ψ hψ0 hψreg hψbad using exists_approximation_one_at_bad_places h2b M hfin _ hbad hpole n h hh0 hh1
  obtain ⟨a1, ha1, hr1⟩ := hn M'.t (Or.inl rfl) (fun i => ψ i - 1) (by
    rintro ⟨i, W⟩ hW
    refine ⟨sub_mem (hψreg i W hW).1 (one_mem _), fun hg s hs => ?_⟩
    have hb : ¬ M.Gd ⟨i, W⟩ := fun hg' => hg ((hM6' ⟨i, W⟩).2.2 hg')
    exact (hψbad i W hb s hs).1.trans (pow_le_pow_right_of_le_one' hs.1.le (Nat.le_succ n)))
  obtain ⟨a2, ha2, hr2⟩ := hn M'.t (Or.inl rfl) (fun i => h i * ψ i - 1) (by
    rintro ⟨i, W⟩ hW
    refine ⟨sub_mem (hψreg i W hW).2 (one_mem _), fun hg s hs => ?_⟩
    have hb : ¬ M.Gd ⟨i, W⟩ := fun hg' => hg ((hM6' ⟨i, W⟩).2.2 hg')
    exact (hψbad i W hb s hs).2.trans (pow_le_pow_right_of_le_one' hs.1.le (Nat.le_succ n)))
  have hr1' : ∀ i, M.red i a1 = ψ i - 1 := hr1
  have hr2' : ∀ i, M.red i a2 = h i * ψ i - 1 := hr2
  have hV1 : ∀ i, a1 ∈ M.V i := fun i => mem_prolongation_of_mem_integralOverChart M' ha1 i
  have hV2 : ∀ i, a2 ∈ M.V i := fun i => mem_prolongation_of_mem_integralOverChart M' ha2 i
  have hred1 : ∀ i, M.red i (1 + a1) = ψ i := fun i => by
    rw [PowerSeriesOnDisc.red_add (one_mem _) (hV1 i), model_red_one, hr1']; ring
  have hred2 : ∀ i, M.red i (1 + a2) = h i * ψ i := fun i => by
    rw [PowerSeriesOnDisc.red_add (one_mem _) (hV2 i), model_red_one, hr2']; ring
  have hinv : ∀ i, (1 + a1)⁻¹ ∈ M.V i ∧ M.red i (1 + a1)⁻¹ = (ψ i)⁻¹ := fun i => by
    have := inv_mem_and_red_inv M i (add_mem (one_mem _) (hV1 i)) (by rw [hred1]; exact hψ0 i)
    rwa [hred1] at this
  set y := (1 + a2) * (1 + a1)⁻¹ with hy
  have hry : ∀ i, M.red i y = h i := fun i => by
    rw [hy, PowerSeriesOnDisc.red_mul (add_mem (one_mem _) (hV2 i)) (hinv i).1, hred2, (hinv i).2, mul_assoc,
      mul_inv_cancel₀ (hψ0 i), mul_one]
  rcases eq_or_ne y 0 with hy0 | hy0
  · refine ⟨1, 0, ⟨one_ne_zero, fun V t ht => by simp⟩, zero_mem _, fun w _ _ _ => ?_⟩
    exact absurd (hry w.1) (by rw [hy0, model_red_zero]; exact (hh0 w.1).symm)
  have : IsAlgClosed Ω := b.ok.1.1
  have hbF := PadicSections.V.CBaseT_base Ω F M.ff.1
  obtain ⟨E, hE⟩ := hbF.2.2.1 y hy0
  refine ⟨y, E, ⟨hy0, hE⟩, ?_, ?_⟩
  · have hsupp : ∀ Q ∈ E.support, ∃ w, M.Gd w ∧ M.PlaceReducesTo₂ Q w := by
      intro Q hQ
      obtain ⟨w, hw⟩ := (hM2 l Ω κ F b M).2.1 Q
      by_cases hg : M.Gd w
      · exact ⟨w, hg, hw⟩
      exfalso
      apply Finsupp.mem_support_iff.1 hQ
      have hO : M'.PlaceReducesTo₂ Q w := ((hM6' w).1 Q).2 hw
      have hch : M'.ch w = M'.t := by
        show (if M.red w.1 M'.t ∈ w.2.1 then M'.t else M'.t⁻¹) = M'.t
        rw [if_pos (hbad w hg)]
      have key : ∀ a ∈ IntegralOverChart b M'.t, w.2.1.valuation (M.red w.1 a) < 1 → Q.1.valuation (1 + a) = 1 := by
        intro a ha hred
        obtain ⟨c0, hc1, hc2⟩ := hO a (by rw [hch]; exact ha)
        have hv0 : Val w.2 (M.red w.1 a) 0 := by
          show w.2.1.valuation (M.red w.1 a - algebraMap κ _ 0) < 1
          rw [map_zero, sub_zero]; exact hred
        have hr0 : b.r c0 = 0 := val_place_unique w.2 hc2 hv0
        have hne : (1 + (c0 : Ω)) ≠ 0 := by
          intro h0
          have h1 : (1 + c0 : b.O) = 0 := Subtype.ext (by simpa using h0)
          have h2 := congrArg b.r h1
          rw [map_add, map_one, hr0, add_zero, map_zero] at h2
          exact one_ne_zero h2
        have hval : Val Q (1 + a) (1 + (c0 : Ω)) := by
          show Q.1.valuation (1 + a - algebraMap Ω F (1 + (c0 : Ω))) < 1
          rw [map_add, map_one, add_sub_add_left_eq_sub]; exact hc1
        exact valuation_eq_one_of_val_ne_zero Q hne hval
      obtain ⟨π, hπ⟩ := (PadicSections.V.CBaseT_base κ (M.Fb w.1) (M.rd w.1).1).2.1 w.2
      have hb1 := hψbad w.1 w.2 hg π hπ
      have hlt : ∀ x : M.Fb w.1, w.2.1.valuation x ≤ w.2.1.valuation π ^ (n + 1) → w.2.1.valuation x < 1 :=
        fun x hx => lt_of_le_of_lt hx (pow_lt_one' hπ.1 (Nat.succ_ne_zero n))
      have hq1 := key a1 ha1 (by rw [hr1']; exact hlt _ hb1.1)
      have hq2 := key a2 ha2 (by rw [hr2']; exact hlt _ hb1.2)
      have hvy : Q.1.valuation y = 1 := by rw [hy, map_mul, map_inv₀, hq1, hq2, inv_one, mul_one]
      obtain ⟨t, ht⟩ := hbF.2.1 Q
      have h3 := hE Q t ht
      rw [hvy] at h3
      exact eq_zero_of_valuation_unif_zpow_eq_one ht h3.symm
    rw [← Finsupp.sum_single E]
    unfold Finsupp.sum
    refine AddSubgroup.sum_mem _ fun Q hQ => ?_
    obtain ⟨w, hw, hQw⟩ := hsupp Q hQ
    have e : Finsupp.single Q (E Q) = E Q • Finsupp.single Q 1 := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e]
    have hmem : Finsupp.single Q 1 ∈ DivisorsOverGoodDiscs M := AddSubgroup.subset_closure ⟨Q, w, hw, hQw, rfl⟩
    exact AddSubgroup.zsmul_mem _ hmem _
  · rintro ⟨i, W⟩ hw E' hE'
    have hC := hCn l Ω κ F b M y E (fun _ => 1) E' ⟨i, W⟩ ⟨hy0, hE⟩ (fun j => by
      rw [map_one, one_mul, hry j]; exact ⟨hh0 j, hE' j⟩)
    have hSm : ∀ w' : M.SpecialFibrePlace, M.SameChartValues ⟨i, W⟩ w' ↔ w' = ⟨i, W⟩ :=
      fun w' => ⟨hw.1 w', fun e => e ▸ (hM2 l Ω κ F b M).1.refl _⟩
    have eL : DiscDegreeHom M ⟨i, W⟩ E = E.sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0 := by
      simp only [DiscDegreeHom, Finsupp.liftAddHom_apply]
      apply Finsupp.sum_congr
      intro Q _
      split_ifs <;> rfl
    rw [eL, hC, Finset.sum_eq_single i]
    · have e2 : ∀ W' : HPlace κ (M.Fb i), M.SameChartValues ⟨i, W⟩ ⟨i, W'⟩ ↔ W = W' := by
        intro W'; rw [hSm]; simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; exact eq_comm
      simp only [e2]
      exact Finsupp.sum_ite_self_eq (E' i) W
    · intro j _ hj
      have e3 : ∀ W' : HPlace κ (M.Fb j), ¬ M.SameChartValues ⟨i, W⟩ ⟨j, W'⟩ := by
        intro W' h'; rw [hSm] at h'; exact hj (congrArg Sigma.fst h')
      simp [e3]
    · intro h'; exact absurd (Finset.mem_univ i) h'
end PadicSections.G.LocalCurveModels
