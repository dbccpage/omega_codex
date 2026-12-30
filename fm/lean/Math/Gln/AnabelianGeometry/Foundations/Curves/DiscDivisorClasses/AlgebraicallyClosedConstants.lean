import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
theorem isAlgClosed_constants₂ {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) : IsAlgClosed Ω := by
  haveI : IsAlgClosed (algebraicClosure ℚ_[l] ℂ_[l]) := IsAlgClosure.isAlgClosed ℚ_[l]
  have hm : ∀ x : Ω, b.j x ∈ algebraicClosure ℚ_[l] ℂ_[l] := fun x => mem_algebraicClosure_iff.2 ((b.ok.2.2.2 _).1 ⟨x, rfl⟩)
  let φ : Ω →+* algebraicClosure ℚ_[l] ℂ_[l] := b.j.codRestrict _ hm
  have hb : Function.Bijective φ := by
    refine ⟨fun x y h => b.j.injective (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨x, hx⟩ := (b.ok.2.2.2 y.1).2 (mem_algebraicClosure_iff.1 y.2)
    exact ⟨x, Subtype.ext hx⟩
  exact IsAlgClosed.of_ringEquiv (algebraicClosure ℚ_[l] ℂ_[l]) Ω (RingEquiv.ofBijective φ hb).symm
theorem twoVariableSeriesStatementTwo_of_comparison (h1 : DiscPartDegreeAndClass) (h3 : DiscDivisorUnique) (h4 : DiscDivisorComparison₂) : TwoVariableSeriesStatementTwo := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b S S' F' _ _ M' τ' X' d k' t t' u u' ν e Δ Δ' hL hL' he hek hid hD hD'
  obtain ⟨g, E, Γ, hE, hU, hcl, hΓd, ⟨hΓ, hΓio⟩, hD2⟩ := h4 l f r r' k ρ R Ω κ P b S S' F' M' τ' X' d k' t t' u u' ν e Δ hL hL' he hek hid hD
  have hq : Δ' = Δ + E.filter (fun Q => ¬ IsDiscPlace X' Q) + Γ := h3 l f r r' k ρ R Ω κ P b S S' F' M' τ' X' d t' u' _ _ hD' hD2
  obtain ⟨hdd, hdh, hio⟩ := h1 l f r r' k ρ R Ω κ P b S S' F' M' τ' X' g E hE hU
  have hsp := Finsupp.filter_add_filter_not E (IsDiscPlace X')
  have hE0 : HDiv.deg E = 0 := by
    haveI := isAlgClosed_constants₂ b
    exact PadicSections.K.deg_principal_eq_zero Ω F' M'.ff.1 E ⟨g, hE.1, hE.2⟩
  have hP : (QuotientAddGroup.mk E : Pic Ω F') = 0 := (QuotientAddGroup.eq_zero_iff E).2 ⟨g, hE.1, hE.2⟩
  have hdiff : Δ - Δ' = E.filter (IsDiscPlace X') - E - Γ := by
    have ho : E.filter (fun Q => ¬ IsDiscPlace X' Q) = E - E.filter (IsDiscPlace X') := eq_sub_of_add_eq' hsp
    rw [hq, ho]; abel
  have hmk : (QuotientAddGroup.mk (Δ - Δ') : Pic Ω F') = QuotientAddGroup.mk (E.filter (IsDiscPlace X')) - QuotientAddGroup.mk Γ := by
    rw [hdiff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, hP, sub_zero]
  have hm : (QuotientAddGroup.mk (Δ - Δ') : Pic Ω F') ∈ M'.SameDiscClasses := by rw [hmk]; exact sub_mem hdh hΓ
  refine ⟨?_, hm, ?_⟩
  · have h5 := deg_add_divisor (E.filter (IsDiscPlace X')) (E.filter (fun Q => ¬ IsDiscPlace X' Q))
    rw [hsp, hE0, hdd, zero_add] at h5
    rw [hq, deg_add_divisor, deg_add_divisor, ← h5, hΓd, add_zero, add_zero]
  · have hsub : (⟨QuotientAddGroup.mk (Δ - Δ'), hm⟩ : M'.SameDiscClasses) = ⟨QuotientAddGroup.mk (E.filter (IsDiscPlace X')), hdh⟩ - ⟨QuotientAddGroup.mk Γ, hΓ⟩ := by
      apply Subtype.ext; simp only [AddSubgroup.coe_sub]; exact hmk
    rw [hsub, map_sub, hio]
    have := sub_mem hcl hΓio
    convert this using 1
    abel
end PadicSections.G.LocalCurveModels.Q
