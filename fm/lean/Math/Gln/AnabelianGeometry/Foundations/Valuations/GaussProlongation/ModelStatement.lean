import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussProlongation.Statement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def M0_Ex : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (t : F),
  IsFunField Ω F → Transcendental Ω t → ∃ U : ValuationSubring F, LiesOverGaussPoint₂ b t U
def M0_Fin : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (t : F),
  IsFunField Ω F → Transcendental Ω t → {U : ValuationSubring F | LiesOverGaussPoint₂ b t U}.Finite
def M0_Res : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (t : F)
  (U : ValuationSubring F), IsFunField Ω F → Transcendental Ω t → LiesOverGaussPoint₂ b t U →
  ∃ (K : Type) (_ : Field K) (_ : Algebra κ K) (R : U →+* K), IsFunField κ K ∧ IsLocalHom R ∧ Function.Surjective R ∧
    ∀ (c : b.O) h, R ⟨algebraMap Ω F c, h⟩ = algebraMap κ K (b.r c)

theorem transcendentalGivesGaussModel_of_finite (he : M0_Ex) (hf : M0_Fin) (hr : M0_Res) : TranscendentalGivesGaussModel := by
  intro l _ Ω κ F _ _ _ _ b t hF ht
  have hfin := hf l Ω κ F b t hF ht
  haveI := hfin.fintype
  let e := Fintype.equivFin {U : ValuationSubring F | LiesOverGaussPoint₂ b t U}
  have hres : ∀ i : Fin (Fintype.card {U : ValuationSubring F | LiesOverGaussPoint₂ b t U}), ∃ (K : Type) (_ : Field K) (_ : Algebra κ K)
      (R : (e.symm i).1 →+* K), IsFunField κ K ∧ IsLocalHom R ∧ Function.Surjective R ∧
      ∀ (c : b.O) h, R ⟨algebraMap Ω F c, h⟩ = algebraMap κ K (b.r c) :=
    fun i => hr l Ω κ F b t (e.symm i).1 hF ht (e.symm i).2
  choose K hK hA R hR using hres
  obtain ⟨U0, hU0⟩ := he l Ω κ F b t hF ht
  refine ⟨⟨t, Fintype.card {U : ValuationSubring F | LiesOverGaussPoint₂ b t U}, K, hK, hA, fun i => (e.symm i).1, R,
    ⟨hF, ht, fun i i' h => e.symm.injective (Subtype.ext h), fun U => ⟨fun hU => ⟨e ⟨U, hU⟩, by simp⟩,
      fun ⟨i, hi⟩ => hi ▸ (e.symm i).2⟩⟩, fun i => hR i⟩, rfl, ?_⟩
  exact Fintype.card_pos_iff.2 ⟨⟨U0, hU0⟩⟩
end PadicSections.G.LocalCurveModels
