import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TwoVariableSeries.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
section PTdE
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r' : ℕ} {R Ω κ F' : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F'] [Algebra Ω F'] {P : HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {S' : Sv P r'} {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} (X' : ModelInDiscsAtInfinity M' τ' S'.C)
def IsDiscPlace (Q : HPlace Ω F') : Prop := ∃ j z, ‖b.j z‖ < 1 ∧ Q = X'.Q j z
end PTdE
def DiscPartDegreeAndClass : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C),
  ∀ (g : F') (E : HDiv Ω F'), IsPrincipalDivisorOf g E → U1 (X'.ex g) → HDiv.deg (E.filter (IsDiscPlace X')) = 0 ∧
    ∃ h, X'.io ⟨QuotientAddGroup.mk (E.filter (IsDiscPlace X')), h⟩ = S'.C.toCe.cl (X'.ex g)
def PrincipalDivisorDegreeZero₆ : Prop := ∀ (Ω F' : Type) [Field Ω] [Field F'] [Algebra Ω F'], IsFunField Ω F' → ∀ (g : F') (E : HDiv Ω F'), IsPrincipalDivisorOf g E → HDiv.deg E = 0
def DiscDivisorUnique : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C),
  ∀ (d : ℕ) (t : Fin (d + 1) → S'.K) (u : S'.K) (Δ Δ₁ : HDiv Ω F'), LineDatumHasDivisor X' t u Δ → LineDatumHasDivisor X' t u Δ₁ → Δ = Δ₁
def DiscDivisorComparison₂ : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C),
  ∀ (d : ℕ) (k' : FinitePadicSubfield l) (t t' : Fin (d + 1) → S'.K) u u' ν (e : S'.K) Δ, IsLineDatum S'.C k'.1 ρ t u ν → IsLineDatum S'.C k'.1 ρ t' u' ν →
  U1 e → (∀ j m, S'.C.co e j m ∈ k'.1) → (∀ s, (∀ i, s * t' i ∈ S'.C.A) ↔ ∀ i, s * e * t i ∈ S'.C.A) → LineDatumHasDivisor X' t u Δ →
  ∃ (g : F') (E Γ : HDiv Ω F'), IsPrincipalDivisorOf g E ∧ U1 (X'.ex g) ∧ S'.C.toCe.cl (X'.ex g) - S'.C.toCe.cl e ∈ S'.C.toCe.G ρ ∧ HDiv.deg Γ = 0 ∧
    (∃ h, X'.io ⟨QuotientAddGroup.mk Γ, h⟩ ∈ S'.C.toCe.G ρ) ∧ LineDatumHasDivisor X' t' u' (Δ + E.filter (fun Q => ¬ IsDiscPlace X' Q) + Γ)
theorem deg_add_divisor {K F : Type} [Field K] [Field F] [Algebra K F] (D D' : HDiv K F) : HDiv.deg (D + D') = HDiv.deg D + HDiv.deg D' := by
  unfold HDiv.deg
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
theorem twoVariableSeriesStatementTwo_of_parts (h1 : DiscPartDegreeAndClass) (h2 : PrincipalDivisorDegreeZero₆) (h3 : DiscDivisorUnique) (h4 : DiscDivisorComparison₂) : TwoVariableSeriesStatementTwo := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b S S' F' _ _ M' τ' X' d k' t t' u u' ν e Δ Δ' hL hL' he hek hid hD hD'
  obtain ⟨g, E, Γ, hE, hU, hcl, hΓd, ⟨hΓ, hΓio⟩, hD2⟩ := h4 l f r r' k ρ R Ω κ P b S S' F' M' τ' X' d k' t t' u u' ν e Δ hL hL' he hek hid hD
  have hq : Δ' = Δ + E.filter (fun Q => ¬ IsDiscPlace X' Q) + Γ := h3 l f r r' k ρ R Ω κ P b S S' F' M' τ' X' d t' u' _ _ hD' hD2
  obtain ⟨hdd, hdh, hio⟩ := h1 l f r r' k ρ R Ω κ P b S S' F' M' τ' X' g E hE hU
  have hsp := Finsupp.filter_add_filter_not E (IsDiscPlace X')
  have hE0 : HDiv.deg E = 0 := h2 Ω F' M'.ff.1 g E hE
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
