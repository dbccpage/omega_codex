import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.HeightDenominator

noncomputable section

open Classical

namespace PadicSections.G.IsotropicFormProof

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians PadicSections.G.ClassesOverSubfield PadicSections.G.AlgebraicClosureMembership PadicSections.G.HeightDenominator

theorem integralFormIsotropicPoints_of_bc_ht_pl (hBc : JacobianBaseChange₂) (hHt : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (hPl : PadicSections.G.ZarhinThetaJacobians.ParallelogramBiadditivity) : PadicSections.G.ClassesOverSubfield.IntegralFormIsotropicPoints := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT F hF
  set L := k0 K k Ω with hLdef
  obtain ⟨G, hG⟩ := hF
  subst hG
  haveI : IsAlgClosed L := (PadicSections.G.SectionZeroSetInvariance.cl_k0 hU).1
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid L Ω).exists_isBasis (G : Set Ω) (by simp)
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  obtain ⟨hBind, hBG, hGalg⟩ := hB
  have hBf : B.Finite := (Finset.finite_toSet G).subset hBG
  set M := L ⊔ IntermediateField.adjoin K (G : Set Ω) with hMdef
  have hper : ∀ b, b ∈ B → ∃ (q : T.M → ℚ) (D : ℕ), 0 < D ∧ ∀ y y' : T.M, T.fl y ≤ M → T.fl y' ≤ M →
      0 ≤ q y ∧ (q y = 0 → ∀ a ∈ T.fl y, IsAlgebraic (Algebra.adjoin L (B \ {b})) a) ∧
      (y - y' ∈ T.Λ → q y = q y') ∧ q (y + y') + q (y - y') = 2 * q y + 2 * q y' ∧
      ∃ z : ℤ, q y * D = z := fun b hb =>
    exists_quadratic_height_common_denominator hBc hHt hp hU hT B hBf hBind hb G hBG (fun g hg => hGalg g hg)
  choose! q D hD hq using hper
  set Bs := hBf.toFinset with hBsdef
  have hBs : ∀ b, b ∈ Bs ↔ b ∈ B := fun b => Set.Finite.mem_toFinset hBf
  set P := classesOverSubgroup hT M with hPdef
  have hout : ∀ x : ThetaQuotientGroup T, cl T (Quotient.out x) = x := fun x => Quotient.out_eq x
  have hflout : ∀ x ∈ P, T.fl (Quotient.out x) ≤ M := by
    rintro x ⟨X, hX, hXM⟩
    have hd : Quotient.out x - X ∈ T.Λ := QuotientAddGroup.eq_iff_sub_mem.mp ((hout x).trans hX.symm)
    have := fieldOfDefinition_add_le hT X (Quotient.out x - X)
    rw [add_sub_cancel, hT.o5c _ hd, sup_bot_eq] at this
    exact this.trans hXM
  set Qf : ThetaQuotientGroup T → ℚ := fun x => ∑ b ∈ Bs, (D b : ℚ) * q b (Quotient.out x) with hQf
  have hpar : ∀ x x', x ∈ P → x' ∈ P → Qf (x + x') + Qf (x - x') = 2 * Qf x + 2 * Qf x' := by
    intro x x' hx hx'
    have e1 : ∀ b ∈ Bs, q b (Quotient.out (x + x')) = q b (Quotient.out x + Quotient.out x') := by
      intro b hb
      refine ((hq b ((hBs b).mp hb) _ _ (hflout _ (P.add_mem hx hx'))
        ((fieldOfDefinition_add_le hT _ _).trans (sup_le (hflout x hx) (hflout x' hx')))).2.2.1 ?_)
      have h3 : cl T (Quotient.out (x + x')) = cl T (Quotient.out x + Quotient.out x') := by
        rw [hout, show cl T (Quotient.out x + Quotient.out x') = cl T (Quotient.out x) + cl T (Quotient.out x')
          from rfl, hout, hout]
      exact QuotientAddGroup.eq_iff_sub_mem.mp h3
    have e2 : ∀ b ∈ Bs, q b (Quotient.out (x - x')) = q b (Quotient.out x - Quotient.out x') := by
      intro b hb
      have hfs : T.fl (Quotient.out x - Quotient.out x') ≤ M :=
        (hT.o5d _ _).trans (sup_le (hflout x hx) (hflout x' hx'))
      refine ((hq b ((hBs b).mp hb) _ _ (hflout _ (P.sub_mem hx hx')) hfs).2.2.1 ?_)
      have h3 : cl T (Quotient.out (x - x')) = cl T (Quotient.out x - Quotient.out x') := by
        rw [hout, show cl T (Quotient.out x - Quotient.out x') = cl T (Quotient.out x) - cl T (Quotient.out x')
          from rfl, hout, hout]
      exact QuotientAddGroup.eq_iff_sub_mem.mp h3
    simp only [hQf]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [e1 b hb, e2 b hb]
    have := (hq b ((hBs b).mp hb) (Quotient.out x) (Quotient.out x') (hflout x hx) (hflout x' hx')).2.2.2.1
    linear_combination (D b : ℚ) * this
  have hint : ∀ x ∈ P, ∃ z : ℤ, Qf x = z := by
    intro x hx
    have h1 : ∀ b ∈ Bs, ∃ z : ℤ, (D b : ℚ) * q b (Quotient.out x) = z := fun b hb => by
      obtain ⟨z, hz⟩ := (hq b ((hBs b).mp hb) _ _ (hflout x hx) (hflout x hx)).2.2.2.2
      exact ⟨z, by rw [mul_comm]; exact hz⟩
    choose! zb hzb using h1
    exact ⟨∑ b ∈ Bs, zb b, by simp only [hQf]; push_cast; exact Finset.sum_congr rfl hzb⟩
  have hPl' := hPl P (fun g => Qf g) (fun a b => hpar a b a.2 b.2)
  set B0 : ThetaQuotientGroup T → ThetaQuotientGroup T → ℤ := fun x x' => ⌊Qf (x + x') - Qf (x - x')⌋ with hyp87
  have hB0 : ∀ x x', x ∈ P → x' ∈ P → (B0 x x' : ℚ) = Qf (x + x') - Qf (x - x') := by
    intro x x' hx hx'
    obtain ⟨z1, hz1⟩ := hint _ (P.add_mem hx hx')
    obtain ⟨z2, hz2⟩ := hint _ (P.sub_mem hx hx')
    simp only [hyp87]
    rw [hz1, hz2, ← Int.cast_sub, Int.floor_intCast]
  refine ⟨B0, ?_, ?_⟩
  · intro x x' w hx hx' hw
    have e1 := (hPl' ⟨x, hx⟩ ⟨x', hx'⟩ ⟨w, hw⟩ ⟨w, hw⟩).1
    have e2 := (hPl' ⟨w, hw⟩ ⟨w, hw⟩ ⟨x, hx⟩ ⟨x', hx'⟩).2
    constructor
    · apply Int.cast_injective (α := ℚ)
      push_cast
      rw [hB0 _ _ (P.add_mem hx hx') hw, hB0 _ _ hx hw, hB0 _ _ hx' hw]
      exact e1
    · apply Int.cast_injective (α := ℚ)
      push_cast
      rw [hB0 _ _ hw (P.add_mem hx hx'), hB0 _ _ hw hx, hB0 _ _ hw hx']
      exact e2
  · intro x hx hxx
    have h0 := hpar 0 0 P.zero_mem P.zero_mem
    have h1 := hpar x x hx hx
    rw [add_zero, sub_zero] at h0
    rw [sub_self] at h1
    have hQ0 : Qf x = 0 := by
      have h2 := hB0 x x hx hx
      rw [hxx, sub_self, Int.cast_zero] at h2
      linarith
    have hterm : ∀ b ∈ Bs, q b (Quotient.out x) = 0 := by
      have hnn : ∀ b ∈ Bs, 0 ≤ (D b : ℚ) * q b (Quotient.out x) := fun b hb =>
        mul_nonneg (Nat.cast_nonneg _) (hq b ((hBs b).mp hb) _ _ (hflout x hx) (hflout x hx)).1
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hQ0
      intro b hb
      rcases mul_eq_zero.mp (h3 b hb) with h4 | h4
      · exact absurd (by exact_mod_cast h4 : D b = 0) (hD b ((hBs b).mp hb)).ne'
      · exact h4
    refine ⟨Quotient.out x, hout x, ?_⟩
    intro a ha
    by_cases hBe : B.Nonempty
    · have halg := il B hBind hBe (fun b hb =>
        (hq b hb _ _ (hflout x hx) (hflout x hx)).2.1 (hterm b ((hBs b).mpr hb)) a ha)
      obtain ⟨c, hc⟩ := alg_closed_mem halg
      rw [← hc]; exact c.2
    · have hBe' : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hBe
      have hML : M ≤ L := by
        refine sup_le le_rfl ?_
        rw [IntermediateField.adjoin_le_iff]
        intro g hg
        have h5 := hGalg g hg
        rw [hBe', Algebra.adjoin_empty] at h5
        obtain ⟨c, hc⟩ := alg_closed_mem (h5.restrictScalars (R := L))
        rw [← hc]; exact c.2
      exact hML (hflout x hx ha)

end PadicSections.G.IsotropicFormProof
