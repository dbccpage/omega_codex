import Gln.AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.ZetaPurityStatements

namespace PadicSections
namespace G

open Cardinal

private theorem mk_padic_le_continuum (p : ℕ) [Fact p.Prime] : #ℚ_[p] ≤ 𝔠 := by
  have h1 : #ℚ_[p] ≤ #(CauSeq ℚ (padicNorm p)) := mk_quotient_le
  have h2 : #(CauSeq ℚ (padicNorm p)) ≤ #(ℕ → ℚ) := mk_subtype_le _
  have h3 : #(ℕ → ℚ) = 𝔠 := by
    rw [← power_def, Cardinal.mkRat, mk_nat, aleph0_power_aleph0]
  exact h1.trans (h2.trans h3.le)

private theorem mk_padicAlgCl_eq_continuum (p : ℕ) [Fact p.Prime] : #(PadicAlgCl p) = 𝔠 := by
  apply le_antisymm
  · refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans ?_
    exact max_le (mk_padic_le_continuum p) aleph0_le_continuum
  · refine (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans ?_
    exact mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective

theorem padicAlgClEmbedsComplex_holds : PadicAlgClEmbedsComplex := by
  intro l _
  have hc : #(PadicAlgCl l) = #ℂ := by rw [mk_padicAlgCl_eq_continuum, mk_complex]
  have hK : ℵ₀ < #(PadicAlgCl l) := by rw [mk_padicAlgCl_eq_continuum]; exact aleph0_lt_continuum
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero hK (Cardinal.eq.1 hc)
  exact ⟨e.toRingHom⟩

end G
end PadicSections
