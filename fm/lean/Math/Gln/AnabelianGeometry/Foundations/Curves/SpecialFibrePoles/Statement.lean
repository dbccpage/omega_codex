import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.ExistenceStatement
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def SpecialFibrePolesFinite : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F),
  {w : M.SpecialFibrePlace | M.red w.1 M.t ∉ w.2.1}.Finite ∧ ∃ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1
def ExistsIntegralPoleParameter : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F),
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → ∃ ta ∈ IntegralOverChart b M.t⁻¹, IsUnif w.2 (M.red _ ta)
def GaloisFixesSpecialFibrePoles : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  M.IsRationalAction k τ → ∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w → ∃ k'' : FinitePadicSubfield l, ∀ σ, IsIsometryFixingField k'' σ → ∀ a,
    (M.red w.1 ((τ σ).σ a) ∈ w.2.1 ↔ M.red w.1 a ∈ w.2.1)
namespace SpecialFibrePoles
private def sup {l : ℕ} [Fact l.Prime] (a c : FinitePadicSubfield l) : FinitePadicSubfield l :=
  ⟨a.1 ⊔ c.1, by have := a.2; have := c.2; infer_instance⟩
private lemma ub {l : ℕ} [Fact l.Prime] : ∀ (m : ℕ) (f : Fin m → FinitePadicSubfield l), ∃ K : FinitePadicSubfield l, ∀ j, (f j).1 ≤ K.1
  | 0, _ => ⟨⟨⊥, inferInstance⟩, fun j => j.elim0⟩
  | m + 1, f => by
    obtain ⟨K, hK⟩ := ub m (fun j => f j.succ)
    refine ⟨sup K (f 0), fun j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · exact le_sup_right
    · exact (hK i).trans le_sup_left
private lemma fixes_subfield_of_fixes_field₂ {l : ℕ} [Fact l.Prime] {k1 k2 : FinitePadicSubfield l} (h : k1.1 ≤ k2.1) {σ : Au l} (hσ : IsIsometryFixingField k2 σ) : IsIsometryFixingField k1 σ :=
  ⟨hσ.1, fun a ha => hσ.2 a (h ha)⟩
end SpecialFibrePoles
theorem discsAtInfinityExist_isAwayFromConstantTerms : M9 → SpecialFibrePolesFinite → ExistsIntegralPoleParameter → GaloisFixesSpecialFibrePoles → DiscsAtInfinityExist := by
  intro h9 hF hT hX l _ Ω κ F _ _ _ _ b M k τ hA hG
  obtain ⟨k9, h9'⟩ := h9 l Ω κ F b M k τ hA
  obtain ⟨hfin, w0, hw0⟩ := hF l Ω κ F b M
  have hRa9 : M.IsRationalAction k9 τ := (h9' k9 le_rfl).2.1
  let Ps := {w : M.SpecialFibrePlace | M.red w.1 M.t ∉ w.2.1}
  have hT' : ∀ w : Ps, ∃ ta, ta ∈ IntegralOverChart b M.t⁻¹ ∧ IsUnif w.1.2 (M.red _ ta) := fun w => by
    obtain ⟨ta, h1, h2⟩ := hT l Ω κ F b M hG w.1 w.2
    exact ⟨ta, h1, h2⟩
  choose ta hta using hT'
  have hX' : ∀ w : Ps, ∃ k'' : FinitePadicSubfield l, ∀ σ, IsIsometryFixingField k'' σ → (τ σ).σ (ta w) = ta w ∧ ∀ a,
      (M.red w.1.1 ((τ σ).σ a) ∈ w.1.2.1 ↔ M.red w.1.1 a ∈ w.1.2.1) := fun w => by
    obtain ⟨k1, hk1⟩ := hA.smooth₅ (ta w)
    obtain ⟨k2, hk2⟩ := hX l Ω κ F b M k9 τ hRa9 w.1 w.2 (hG w.1 w.2)
    exact ⟨SpecialFibrePoles.sup k1 k2, fun σ hσ => ⟨hk1 σ (SpecialFibrePoles.fixes_subfield_of_fixes_field₂ le_sup_left hσ), hk2 σ (SpecialFibrePoles.fixes_subfield_of_fixes_field₂ le_sup_right hσ)⟩⟩
  choose kw hkw using hX'
  haveI : Fintype Ps := hfin.fintype
  haveI : Nonempty Ps := ⟨⟨w0, hw0⟩⟩
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card Ps = r + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let e : Ps ≃ Fin (r + 1) := (Fintype.equivFin Ps).trans (finCongr hr)
  obtain ⟨Kf, hKf⟩ := SpecialFibrePoles.ub (r + 1) (fun j => kw (e.symm j))
  refine ⟨SpecialFibrePoles.sup k9 Kf, fun k' hk => ?_⟩
  have hk9 : k9.1 ≤ k'.1 := le_trans le_sup_left hk
  have hkf : Kf.1 ≤ k'.1 := le_trans le_sup_right hk
  refine ⟨(h9' k' hk9).2.1, r, fun j => (e.symm j).1, fun j => ta (e.symm j), ?_, ?_, fun j => ?_⟩
  · intro i j h
    exact e.symm.injective (Subtype.ext h)
  · intro w'
    constructor
    · intro h
      exact ⟨e ⟨w', h⟩, by simp⟩
    · rintro ⟨j, rfl⟩
      exact (e.symm j).2
  · refine ⟨hG _ (e.symm j).2, (hta (e.symm j)).1, (hta (e.symm j)).2, fun σ hσ => ?_⟩
    exact hkw (e.symm j) σ (SpecialFibrePoles.fixes_subfield_of_fixes_field₂ ((hKf j).trans hkf) hσ)
end PadicSections.G.LocalCurveModels
