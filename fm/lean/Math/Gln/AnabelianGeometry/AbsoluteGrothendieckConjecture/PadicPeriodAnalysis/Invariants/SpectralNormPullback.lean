import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SeminormSmoothing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerConstantComponentNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.SpectralNormProperties

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

noncomputable section

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem snorm_eq_smoothingFun (S : W4Base p Cp G) (n : ℕ) {E : Type*} [Field E] (μ : RingSeminorm E)
    (Θ : S.A n ⊤ →+* E) (hq : ∀ x : S.A n ⊤, S.qnorm x = μ (Θ x)) :
    ∀ x : S.A n ⊤, S.snorm x = smoothingFun μ (Θ x) := by
  intro x
  rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_eq S n x]
  unfold smoothingFun
  congr 1
  funext k
  rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.levelQuotientSeminorm_apply, hq, map_pow]

theorem supNormMultiplicative_of_embedding (S : W4Base p Cp G) (hW : W4Norm S)
    (H : ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
      ∃ (L E : Type) (_ : NontriviallyNormedField L) (_ : IsUltrametricDist L) (_ : CompleteSpace L)
        (_ : Field E) (_ : Algebra L E) (_ : FiniteDimensional L E) (μ : RingSeminorm E)
        (Θ : S.A n ⊤ →+* E), μ 1 = 1 ∧ IsNonarchimedean μ ∧
        (∀ (c : L) (x : E), μ (c • x) = ‖c‖ * μ x) ∧ Function.Injective Θ ∧
        ∀ x : S.A n ⊤, S.qnorm x = μ (Θ x)) :
    KummerSupNormMultiplicative S := by
  intro _ F _ _ n hT
  obtain ⟨L, E, _, _, _, _, _, _, μ, Θ, hμ1, hna, hsm, hinj, hq⟩ := H n hT
  have hsm' := smoothingFun_mul_and_eq_zero L E μ hμ1 hna hsm
  have heq := snorm_eq_smoothingFun S n μ Θ hq
  refine ⟨?_, snorm_mono_zero_eq_gauss₃ S hW F, ?_⟩
  · intro x hx y hy
    have hx' : x ∈ S.A n ⊤ := S.levelAlgebra_mono_subfield n le_top hx
    have hy' : y ∈ S.A n ⊤ := S.levelAlgebra_mono_subfield n le_top hy
    have := heq (⟨x, hx'⟩ * ⟨y, hy'⟩)
    rw [map_mul, hsm'.1, ← heq, ← heq] at this
    exact this
  · intro x hx h0
    have hx' : x ∈ S.A n ⊤ := S.levelAlgebra_mono_subfield n le_top hx
    have h1 := heq ⟨x, hx'⟩
    rw [show S.snorm (⟨x, hx'⟩ : S.A n ⊤) = 0 from h0] at h1
    have h2 := hsm'.2 _ h1.symm
    have h3 : (⟨x, hx'⟩ : S.A n ⊤) = 0 := hinj (by rw [h2, map_zero])
    exact congrArg Subtype.val h3

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm
