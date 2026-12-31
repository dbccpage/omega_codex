import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r}

theorem picardSystem_image_unique (X : ModelInDiscsAtInfinity M τ S.C) {y : ℕ → Pic Ω F} {z z' : S.Z} (h : X.PicardSequenceMapsTo y z) (h' : X.PicardSequenceMapsTo y z') : z = z' := by
  apply Subtype.ext; funext n; apply Subtype.ext
  obtain ⟨a, ha⟩ := h n; obtain ⟨a', ha'⟩ := h' n
  show S.at z n = S.at z' n
  rw [ha, ha']

theorem prime_pow_nsmul_component_eq_component_zero (z : S.Z) (n : ℕ) : (l ^ n • z.1 n : S.C.toCe.G 1) = z.1 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hz := z.2
    have : (l • z.1 (n + 1) : S.C.toCe.G 1) = z.1 n := by
      have h2 := congrFun hz n
      simp [CompatibleDivisionSequences] at h2
      exact sub_eq_zero.mp h2
    rw [pow_succ, mul_smul, this, ih]

end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r}

theorem exists_picardSystem_of_levelComponent_zero (hD2 : D2) (X : ModelInDiscsAtInfinity M τ S.C) (z : S.Z) (h0 : S.at z 0 = 0) : ∃ y : ℕ → Pic Ω F, X.PicardSequenceMapsTo y z := by
  have H := (hD2 l Ω κ F b M k r S.D S.K τ S.C X).1
  have hy : ∀ n, S.at z n ∈ X.io.range := by
    intro n
    obtain ⟨δ, -, hδ⟩ := H n
    refine (hδ (S.at z n) (z.1 n).2 ?_).2
    have := congrArg Subtype.val (prime_pow_nsmul_component_eq_component_zero z n)
    simpa [Sv.at, Ce.at] using this.trans h0
  choose y hy using hy
  exact ⟨fun n => (y n).1, fun n => ⟨(y n).2, (hy n).symm⟩⟩

end PadicSections.G.LocalCurveModels
