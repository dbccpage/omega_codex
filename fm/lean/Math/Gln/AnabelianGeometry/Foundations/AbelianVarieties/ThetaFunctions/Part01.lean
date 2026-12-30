import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.RationalTorsionLifts

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

open PadicSections.G.ThetaTransformationLaws PadicSections.G.WeilPairingOrthogonality PadicSections.G.ThetaMultiplierRationality PadicSections.G.SectionRatioSpanLifts

theorem ps_of (hS0a : S0a) (hS0c : S0c) (hDv : Dv) : S3 → ThetaFunctionFourthStatement := by
  intro hS3 p K k Ω _ _ _ _ _ _ _ hp hU h T hT m hm hpm
  have hm2 : 2 ≤ m := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
  have hm4 : 4 ≤ m ^ 2 := by nlinarith
  have hmm : 2 ≤ m ^ 2 := by omega
  have hC := c0_of p K k Ω hp hU
  have hk : IsAlgClosedFiniteTrdeg (k0 K k Ω) := hC.1
  obtain ⟨-, hfin, hfl⟩ := hDv p K k Ω hp hU h T hT m hpm
  obtain ⟨b, hb, hbk⟩ := lifts hT hk m hfl
  have hbm : ∀ x, m • b x ∈ T.Λ := fun x => lift_mem hb x
  have hfx0 : ∀ L : IntermediateField K Ω, T.IsFixedOverSubfield L (0 : T.M) := fun L σ _ => smul_zero σ
  obtain ⟨φ, hφ⟩ : ∃ φ : T.TorsionQuotient m → T.M → Ω,
      φ = fun x X => T.ϑ (m • X + 0 + b x) / T.χx (m • b x) X := ⟨_, rfl⟩
  have hS : ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → ∀ g ∈ T.Sec L (m ^ 2) 0,
      g ∈ Submodule.span L (Set.range φ) := by
    intro L hL g hg
    have hsp := (hS3 p K k Ω hp hU h T hT L hL m 0 hm2 hpm (hfx0 L) b hb hbk).2
    rw [← hφ, smul_zero] at hsp
    rw [hsp]; exact Submodule.subset_span hg
  have hψ : ∀ x, φ x ∈ T.Sec (k0 K k Ω) (m ^ 2) 0 := by
    intro x
    obtain ⟨hc1, hcm⟩ := hS0c p K k Ω hp hU h T hT _ hk
    have h1 := hcm m (b x) hm2 hpm (hbk x)
    have hy : -(m • b x) ∈ T.Λ := T.Λ.neg_mem (hbm x)
    have h2 := (hc1 (m ^ 2) (m • b x) 0 _ hmm (isRationalPoint_nsmul (hbk x) m) (hfx0 _) h1).2.1
      (-(m • b x)) hy (isRationalPoint_neg (isRationalPoint_nsmul (hbk x) m))
    rw [add_neg_cancel] at h2
    convert h2 using 1
    funext X
    rw [hφ]
    simp only [add_zero, chi_neg_left T (hbm x), div_eq_inv_mul]
  have hnz : ∀ X, ∃ x, φ x X ≠ 0 := by
    intro X
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    obtain ⟨hd1, -, -, hd4⟩ := hS0a p K k Ω hp hU h T hT _ hk
    obtain ⟨B, hBf, hBs, hBX⟩ := hd4 (m ^ 2) 0 {X} hmm (hfx0 _)
    have hD := hd1 (m ^ 2) B hmm hBf
    rw [hBs] at hD
    have := span_ratio (k0 K k Ω) φ X X 0 (fun x => by rw [hcon x, zero_mul]) _ (hS _ hk _ hD)
    rw [zero_mul] at this
    exact hBX X (Finset.mem_singleton_self X) this
  let e := Finite.equivFin (T.TorsionQuotient m)
  refine ⟨Nat.card (T.TorsionQuotient m), fun j => φ (e.symm j), fun j => hψ _, fun X => ?_, fun X Y a hXY => ?_⟩
  · obtain ⟨x, hx⟩ := hnz X
    exact ⟨e x, by simpa using hx⟩
  · have hXY' : ∀ x, φ x Y = a * φ x X := fun x => by simpa using hXY (e x)
    have ha : a ≠ 0 := by
      obtain ⟨x, hx⟩ := hnz Y
      intro h0; apply hx; rw [hXY' x, h0, zero_mul]
    apply hT.o9
    intro Z
    obtain ⟨L1, hL1, hX1⟩ := hT.o5h X
    obtain ⟨L2, hL2, hY2⟩ := hT.o5h Y
    obtain ⟨L3, hL3, hZ3⟩ := hT.o5h Z
    obtain ⟨L4, hL4, h12, -⟩ := hC.2.2.1 L1 L2 hL1.2 hL2.2
    obtain ⟨L, hL, h43, -⟩ := hC.2.2.1 L4 L3 hL4.2 hL3.2
    have hXL : T.IsFixedOverSubfield L X := isRationalPoint_mono ((le_sup_left.trans h12).trans (le_sup_left.trans h43)) hX1
    have hYL : T.IsFixedOverSubfield L Y := isRationalPoint_mono ((le_sup_right.trans h12).trans (le_sup_left.trans h43)) hY2
    have hZL : T.IsFixedOverSubfield L Z := isRationalPoint_mono (le_sup_right.trans h43) hZ3
    have hmm1 : 2 ≤ m ^ 2 - 1 := by omega
    obtain ⟨hd1, -, -, hd4⟩ := hS0a p K k Ω hp hU h T hT L hL
    obtain ⟨B', hB'f, hB's, hB'ne⟩ := hd4 (m ^ 2 - 1) (X - Z) {X, Y} hmm1 (isRationalPoint_sub hXL hZL)
    have hn : m ^ 2 - 1 + 1 = m ^ 2 := by omega
    have hBf : ∀ i, T.IsFixedOverSubfield L ((Fin.cons (Z - X) B' : Fin (m ^ 2 - 1 + 1) → T.M) i) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using isRationalPoint_sub hZL hXL
      · simpa using hB'f j
    have hD := hd1 (m ^ 2 - 1 + 1) (Fin.cons (Z - X) B') (by omega) hBf
    have hsum : ∑ i, (Fin.cons (Z - X) B' : Fin (m ^ 2 - 1 + 1) → T.M) i = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hB's]; abel
    rw [hsum] at hD
    have key : ∀ n, n = m ^ 2 → ∀ g, g ∈ T.Sec L n 0 → g ∈ T.Sec L (m ^ 2) 0 := by
      rintro n rfl g hg; exact hg
    have hr := span_ratio L φ X Y a hXY' _ (hS L hL _ (key _ hn _ hD))
    simp only [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at hr
    have hBX : T.ThetaTranslateProduct B' X ≠ 0 := hB'ne X (by simp)
    have hBY : T.ThetaTranslateProduct B' Y ≠ 0 := hB'ne Y (by simp)
    have e1 : Y + (Z - X) = Z + (Y - X) := by abel
    have e2 : X + (Z - X) = Z := by abel
    change T.ϑ (Y + (Z - X)) * T.ThetaTranslateProduct B' Y = a * (T.ϑ (X + (Z - X)) * T.ThetaTranslateProduct B' X) at hr
    rw [e1, e2] at hr
    constructor
    · intro h0
      rw [h0, zero_mul] at hr
      rcases mul_eq_zero.1 hr.symm with h3 | h3
      · exact absurd h3 ha
      · exact (mul_eq_zero.1 h3).resolve_right hBX
    · intro h0
      rw [h0, zero_mul, mul_zero] at hr
      exact (mul_eq_zero.1 hr).resolve_right hBY

end PadicSections.G.ThetaVarieties
