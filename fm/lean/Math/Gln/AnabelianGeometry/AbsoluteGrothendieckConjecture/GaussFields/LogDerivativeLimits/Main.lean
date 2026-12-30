import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Limits.Part03
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.ClosedForm

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem sum_elementaryPadicMatrix_mul (S : gaussFieldSetting p CC) {h : ℕ} (i0 l0 : Fin h) (hlt : l0 < i0)
    (Y : Fin h → Fin h → CC) :
    ∑ i, ∑ l, (if l < i then S.zp (elementaryPadicMatrix i0 l0 i l) * Y i l else 0) = Y i0 l0 := by
  have hin : ∀ i, ∑ l, (if l < i then S.zp (elementaryPadicMatrix i0 l0 i l) * Y i l else 0) =
      if i = i0 then Y i0 l0 else 0 := by
    intro i
    by_cases hi : i = i0
    · subst hi
      rw [if_pos rfl, Finset.sum_eq_single l0 (fun l _ hl => by simp [elementaryPadicMatrix, hl])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [elementaryPadicMatrix, hlt]
    · rw [if_neg hi]
      exact Finset.sum_eq_zero fun l _ => by simp [elementaryPadicMatrix, hi]
  simp [hin]

theorem logDerivLimitClosedForm_thm_at (S : gaussFieldSetting p CC) (ε : ℕ → CC) (r : Fin S.g → ℕ → CC)
    (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (D : Fin S.g → CC → CC) {h : ℕ}
    (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC) (rf : Fin h → ℕ → ℕ → CC)
    (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p]) (w : Fin S.g → Fin h → CC) :
    logDerivLimitClosedFormAt S ε r κ D P f rf ka w := by
  intro hS hd la hla hM2 m hm hel d hg
  have hD := hS.2.1
  have hcl := hS.2.2.2.2.2.1
  have hf : ∀ i k, f i k ∈ S.FF := fun i k => (hd.1 i k).1
  have hmem : ∀ i j, la i j ∈ S.FF := fun i j =>
    mem_gaussField_of_tendsto hcl (fun k => logDerivApproximant_mem hD hf i k j) (hla i j)
  have h1 := logDerivLimitClosed_thm_at S ε r κ D P f rf ka w hS hd la hla
  have h2 := logDerivLimitLinearRelation_thm_at S ε r κ D P f rf ka w hS hd la hla hM2
  have hw3 : ∀ i0 l0 : Fin h, l0 < i0 → ∀ k l,
      la i0 k * la l0 l = la i0 l * la l0 k := by
    intro i0 l0 hlt k l
    have e : (∑ i, ∑ l', (if l' < i then S.zp (elementaryPadicMatrix i0 l0 i l') *
        ((fun i l' => la i k * la l' l - la i l * la l' k) i l') else 0)) = 0 :=
      logDerivLimitWedgeRelation_thm_at S ε r κ D P f rf ka w hS hd la hla m hm (elementaryPadicMatrix i0 l0) (hel i0 l0 hlt) k l
    rw [sum_elementaryPadicMatrix_mul S i0 l0 hlt] at e
    have e' : la i0 k * la l0 l - la i0 l * la l0 k = 0 := e
    linear_combination e'
  have hwe : ∀ i i' k l, la i k * la i' l = la i l * la i' k := by
    intro i i' k l
    rcases lt_trichotomy i' i with hlt | heq | hlt
    · exact hw3 i i' hlt k l
    · subst heq; ring
    · have e := hw3 i' i hlt l k
      linear_combination e
  exact logDerivLimitClosedForm_of S D hD w la (fun a i => (hd.2 a i).1) hmem h1 h2 hwe d hg

theorem logDerivLimitClosedForm_thm : logDerivLimitClosedForm := by
  intro p _ CC _ _ _ _ _ S ε r κ D h P f rf ka w
  exact logDerivLimitClosedForm_thm_at S ε r κ D P f rf ka w

theorem logDerivLimitTheorem_thm : logDerivLimitTheorem := by
  intro p _ CC _ _ _ _ _ S ε r κ D h P f rf ka w hS hd
  refine ⟨logDerivLimitExists_thm_at S ε r κ D P f rf ka w hS hd, fun la hla => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact logDerivLimitClosed_thm_at S ε r κ D P f rf ka w hS hd la hla
  · exact logDerivLimitLinearRelation_thm_at S ε r κ D P f rf ka w hS hd la hla
  · exact fun m hm ψ hM3 => logDerivLimitWedgeRelation_thm_at S ε r κ D P f rf ka w hS hd la hla m hm ψ hM3
  · exact fun hM2 m hm hel d hg =>
      logDerivLimitClosedForm_thm_at S ε r κ D P f rf ka w hS hd la hla hM2 m hm hel d hg

end AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

end
