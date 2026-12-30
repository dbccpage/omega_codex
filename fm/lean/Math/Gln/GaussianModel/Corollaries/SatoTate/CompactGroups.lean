import Gln.GaussianModel.Corollaries.Basic
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.CompleteReducibility
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.InvariantMean

namespace ModelCorollaries.Statement

open GaussianFoundations Matrix TopologicalSpace
open Automorphic (IsChar)
open SteinbergRankThree.Full.Input (Mean)

variable {n : ℕ}

instance SatoTateLaw₂.metrizable_GL : MetrizableSpace (GL (Fin n) ℂ) :=
  have : MetrizableSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (MetrizableSpace (Fin n → Fin n → ℂ))
  have := (MulOpposite.opHomeomorph (M := Matrix (Fin n) (Fin n) ℂ)).symm.isEmbedding.metrizableSpace
  Units.isEmbedding_embedProduct.metrizableSpace

instance SatoTateLaw₂.metrizable_subgroup {G : Type} [Group G] [TopologicalSpace G] [MetrizableSpace G] (H : Subgroup G) : MetrizableSpace H :=
  Topology.IsEmbedding.subtypeVal.metrizableSpace

theorem exists_unitary {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (R : G →ₜ* GL (Fin n) ℂ) :
    ∃ (ρ : Rep G n) (P : GL (Fin n) ℂ), ∀ g, (ρ g).1 = (P * R g * P⁻¹).1 := by
  have : CompactSpace R.range := isCompact_iff_compactSpace.1 (isCompact_range R.continuous)
  obtain ⟨P, ρ, unitary, e⟩ := Zeros.exists_conj_unitary (Z := .prod R.range)
    ⟨(Units.coeHom _).comp (R.range.subtype.comp ((Flow.snd R.range).1.comp (Subgroup.subtype _))),
      Units.continuous_val.comp (continuous_subtype_val.comp ((Flow.snd R.range).continuous.comp continuous_subtype_val))⟩
  let σ := (Units.coeHom _).comp ((MulAut.conj P).toMonoidHom.comp R.1)
  have mem g : σ g ∈ unitaryGroup (Fin n) ℂ := by
    have := unitary ⟨Flow.inr R.range ⟨R g, g, rfl⟩, rfl⟩
    rw [e] at this
    exact mem_unitaryGroup_iff'.2 this
  exact ⟨⟨σ.codRestrict _ mem, .subtype_mk (Units.continuous_val.comp (by fun_prop : Continuous fun g => P * R g * P⁻¹)) _⟩, P, fun _ => rfl⟩

theorem SatoTateLaw₂.finrank_eq {V : Type} [AddCommGroup V] [Module ℂ V] {s : Set V} {W : Submodule ℂ V} (h : ∀ x, x ∈ W ↔ x ∈ s) :
    s.finrank ℂ = Module.finrank ℂ W := by
  obtain rfl : W = s := Set.ext h
  rw [Set.finrank, Submodule.span_eq]

theorem fixed_conj {G : Type} (R : G → GL (Fin n) ℂ) (P : GL (Fin n) ℂ) : (fixed fun g => (P * R g * P⁻¹).1) = fixed fun g => (R g).1 := by
  let e := P.1.toLinearEquiv' P.invertible
  have : {x | ∀ g, (R g).1 *ᵥ x = x} = e ⁻¹' {x | ∀ g, (P * R g * P⁻¹).1 *ᵥ x = x} := Set.ext fun x => forall_congr' fun g => by
    rw [← e.injective.eq_iff]
    change P.1 *ᵥ _ = P.1 *ᵥ x ↔ _ *ᵥ P.1 *ᵥ x = P.1 *ᵥ x
    simp only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right]
  rw [fixed, fixed, Set.finrank, Set.finrank, this, ← e.finrank_map_eq (.span ℂ (e ⁻¹' _)), Submodule.map_span, LinearEquiv.coe_coe,
    Set.image_preimage_eq _ e.surjective]

namespace SatoTateLaw₂

variable {G : Type} [Group G] [TopologicalSpace G]

theorem mean_rep (ρ : Rep G n) : Mean (fun g => (ρ g).1.trace) (fixed fun g => (ρ g).1) := by
  have : (fixed fun g => (ρ g).1) = Module.finrank ℂ (SteinbergRankThree.Full.Input.fixed (mat ρ)) := finrank_eq fun _ => SteinbergRankThree.Full.Input.mem_fixed
  rw [this]
  simpa only [mat_apply] using SteinbergRankThree.Full.Input.mean_trace (ρ := mat ρ) (mat_inv ρ)

variable [IsTopologicalGroup G] [CompactSpace G]

theorem isChar_and_mean (R : G →ₜ* GL (Fin n) ℂ) : (IsChar n fun g => (R g).1.trace) ∧ Mean (fun g => (R g).1.trace) (fixed fun g => (R g).1) := by
  obtain ⟨ρ, P, e⟩ := exists_unitary R
  have trace g : (P * R g * P⁻¹).1.trace = (R g).1.trace := trace_units_conj P _
  simpa only [e, trace, fixed_conj] using And.intro (isChar_mat ρ) (mean_rep ρ)

open MeasureTheory in
theorem integral_of_mean [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {f : G → ℂ} {m}
    (c : Continuous f) (h : Mean f m) : ∫ x, f x ∂μ = m := by
  obtain ⟨ι, s, a, g, one, h⟩ := h
  have : ∫ y, ∑ i ∈ s, a i * f (1 * g i * y) ∂μ = m := by simp only [h, integral_const, probReal_univ, one_smul]
  rw [integral_finsetSum _ fun i _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)] at this
  simpa only [integral_const_mul, integral_mul_left_eq_self, ← Finset.sum_mul, one, one_mul] using this

end SatoTateLaw₂

end ModelCorollaries.Statement
