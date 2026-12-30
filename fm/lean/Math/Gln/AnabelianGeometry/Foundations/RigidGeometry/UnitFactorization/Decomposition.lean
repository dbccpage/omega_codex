import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.UnitFactorization.DecompositionStatement
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
theorem integer_image_mem_toSubring (S : Sv P r) (o : IntegerSubring₃ k) : S.C.ι o ∈ k.1.toSubring := by
  rw [S.V.md.1]; exact Subring.closure_le.2 (fun c hc => hc.1) o.2
end D
theorem polarSeriesDecomposition_holds : PolarSeriesDecomposition := by
  intro l f r r' _ k ρ R _ P S S' W Z hZ hh hS
  set f₁ : LaurentCoefficientFamily r' S.K := fun j m => S.C.a (W.C.co Z j m) with hf₁
  set f₂ : LaurentCoefficientFamily r' S.K := fun j m => S.C.b (W.C.co Z j m) with hf₂
  have ha : ∀ j m, ‖f₁ j m‖ ≤ ‖W.C.co Z j m‖ := fun j m => ((S.C.sp _).2.1)
  have hb : ∀ j m, ‖f₂ j m‖ ≤ ‖W.C.co Z j m‖ := fun j m => ((S.C.sp _).2.2.1)
  have tZ := ((W.C.rg (W.C.co Z)).1 ⟨Z, rfl⟩).2
  have hbd : ∀ (g : LaurentCoefficientFamily r' S.K), (∀ j m, ‖g j m‖ ≤ ‖W.C.co Z j m‖) → W.C.co (W.C.of g) = g := fun g hg =>
    laurent_coeff_of_eq W.C.toLr g ⟨‖Z‖, fun j m => (hg j m).trans (norm_co_le_norm W.C.toLr Z j m)⟩ fun j => by
      have := (tZ j).norm; rw [norm_zero] at this
      exact tendsto_zero_iff_norm_tendsto_zero.2
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun m => norm_nonneg _) (fun m => hg j m))
  have c₁ := hbd f₁ ha
  have c₂ := hbd f₂ hb
  have hhc := ((W.C.ft Z).2.2.2).1 hh
  have hfix : ∀ (g : S.K →+ S.K) (hc : W.C.co (W.C.of fun j m => g (W.C.co Z j m)) = fun j m => g (W.C.co Z j m)),
      W.C.h (W.C.of fun j m => g (W.C.co Z j m)) = W.C.of fun j m => g (W.C.co Z j m) := by
    intro g hc
    refine ((W.C.ft _).2.2.2).2 ⟨fun j i hi => ?_, fun p hp => ?_⟩
    · rw [hc]; show g _ = 0; rw [hhc.1 j i hi, map_zero]
    · have h2 := hhc.2 p hp
      simp only [po] at h2 ⊢
      rw [hc]; show g _ = 0; rw [h2, map_zero]
  refine ⟨W.C.of f₁, W.C.of f₂, fun j m => ?_, fun j m => ?_, hfix S.C.a c₁, hfix S.C.b c₂, ?_, ?_, ?_⟩
  · show W.C.co (W.C.of f₁) j m ∈ RationalPart S S.C.A
    rw [c₁]
    exact Subring.mem_inf.2 ⟨(S.C.sp (f₁ j m)).2.2.2.1.2 ((S.C.sp (W.C.co Z j m)).2.2.2.2.2.1),
      a_mem_coeffSubringSeries S.C k.1.toSubring (isClosed_finiteExtension_padicComplex k) (integer_image_mem_toSubring S) (hZ j m)⟩
  · show W.C.co (W.C.of f₂) j m ∈ RationalPart S S.C.B
    rw [c₂]
    exact Subring.mem_inf.2 ⟨(splitting_b_mem_B_and_co_zero S.C _).1, b_mem_coeffSubringSeries S.C k.1.toSubring (isClosed_finiteExtension_padicComplex k) (integer_image_mem_toSubring S) (hZ j m)⟩
  · apply laurent_eq_of_coeff_eq W.C.toLr
    funext j m
    show W.C.co Z j m = W.C.co (W.C.of f₁ + W.C.of f₂) j m
    rw [map_add, Pi.add_apply, Pi.add_apply, c₁, c₂]
    have := (S.C.sp (W.C.co Z j m)).1
    rw [hS j m, add_zero] at this
    exact this.symm
  · exact (W.C.nr _ ‖Z‖ (norm_nonneg _)).2 fun j i => by rw [c₁]; exact (ha j i).trans (norm_co_le_norm W.C.toLr Z j i)
  · exact (W.C.nr _ ‖Z‖ (norm_nonneg _)).2 fun j i => by rw [c₂]; exact (hb j i).trans (norm_co_le_norm W.C.toLr Z j i)
end PadicSections.G.LocalCurveModels.Q
