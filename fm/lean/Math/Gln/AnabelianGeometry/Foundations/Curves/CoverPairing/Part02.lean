import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.IsotypicPartStatements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.UnramifiedTransitive
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.PushforwardFibre
import Gln.AnabelianGeometry.Foundations.Curves.CanonicalRing.ExactOrderSpan

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

namespace CoverPairingPart02

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem overPl {C Cm : Cv k Ω} (j : C.F →ₐ[Ω] Cm.F) (V : C.CurvePlace₂) :
    ∃ W : Cm.CurvePlace₂, W.1.comap (j : C.F →+* Cm.F) = V.1 := by
  letI : Algebra C.F Cm.F := j.toRingHom.toAlgebra
  haveI : IsScalarTower Ω C.F Cm.F := IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  exact PadicSections.G.exists_place_comap_eq₅ (K := Ω) V

theorem und_eq {C Cm : Cv k Ω} (j : C.F →ₐ[Ω] Cm.F) (V : C.CurvePlace₂) (W : Cm.CurvePlace₂)
    (h : W.1.comap (j : C.F →+* Cm.F) = V.1) : und j W = V := by
  have hex : ∃ V' : C.CurvePlace₂, V'.1 = W.1.comap (j : C.F →+* Cm.F) := ⟨V, h.symm⟩
  unfold und
  rw [dif_pos hex]
  apply Subtype.ext
  rw [Classical.choose_spec hex, h]

theorem pu_sub {C Cm : Cv k Ω} (j : C.F →ₐ[Ω] Cm.F) {D E : C.Dv} {D' E' : Cm.Dv}
    (hD : ZarhinThetaJacobians.IsDivisorPullback₂ j D D') (hE : ZarhinThetaJacobians.IsDivisorPullback₂ j E E') : ZarhinThetaJacobians.IsDivisorPullback₂ j (D - E) (D' - E') := by
  intro W V t u hWV ht hu
  have ht0 : t ≠ 0 := fun h0 => B.Voc_unif_ne_zero V ht (by rw [h0, map_zero])
  have hjt : W.1.valuation (j t) ≠ 0 := by
    simpa using (map_ne_zero j).2 ht0
  have hu0 : W.1.valuation u ≠ 0 := B.Voc_unif_ne_zero W hu
  rw [Finsupp.sub_apply, Finsupp.sub_apply, zpow_sub₀ hjt, zpow_sub₀ hu0, hD W V t u hWV ht hu,
    hE W V t u hWV ht hu]

theorem down {C Cm : Cv k Ω} {G : Type} [Group G] (j : C.F →ₐ[Ω] Cm.F) (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F))
    (hCov : Cov C Cm j ρ) {f : C.F} (hf : f ≠ 0) {E : C.Dv} {E' : Cm.Dv} (hPu : ZarhinThetaJacobians.IsDivisorPullback₂ j E E')
    (hdiv : B.IsDivOf Ω Cm.F (j f) E') : B.IsDivOf Ω C.F f E := by
  intro V t ht
  obtain ⟨W, hW⟩ := overPl j V
  have hund := und_eq j V W hW
  have hu : B.IsUnif W (j t) := hCov.2.1 W t (hund ▸ ht)
  have ht0 : t ≠ 0 := fun h0 => B.Voc_unif_ne_zero V ht (by rw [h0, map_zero])
  have h1 := hPu W V t (j t) hW ht hu
  have h2 := hdiv W (j t) hu
  have hg0 : t ^ E V ≠ 0 := zpow_ne_zero _ ht0
  have key : W.1.valuation (j f) = W.1.valuation (j (t ^ E V)) := by
    rw [h2, map_zpow₀, map_zpow₀]
    exact h1.symm
  have e1 := (ValuationComparison₂.le_iff (j : C.F →+* Cm.F) V.1 W.1 hW f (t ^ E V) hg0).2 (le_of_eq key)
  have e2 := (ValuationComparison₂.le_iff (j : C.F →+* Cm.F) V.1 W.1 hW (t ^ E V) f hf).2 (le_of_eq key.symm)
  rw [← map_zpow₀]
  exact le_antisymm e1 e2

theorem coverPairing_lemma2 {C Cm : Cv k Ω} (j : C.F →ₐ[Ω] Cm.F) {D : C.Dv} {D' : Cm.Dv}
    (hD : ZarhinThetaJacobians.IsDivisorPullback₂ j D D') (a : ℕ) : ZarhinThetaJacobians.IsDivisorPullback₂ j (a • D) (a • D') := by
  intro W V t u hWV ht hu
  rw [Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, nsmul_eq_mul, mul_comm (a : ℤ),
    mul_comm (a : ℤ), zpow_mul, zpow_mul, hD W V t u hWV ht hu]

end CoverPairingPart02

theorem coverPairing_lemma1 : EigenfunctionDivisorClassMultiple := by
  intro p k Ω _ _ _ hp hU C Cm hC hCm G _ _ j ρ hCov χ₁ χ₂ a D₁ D₂ hχ hK₁ hK₂
  obtain ⟨y₁, Dy₁, hy₁, hE₁, hd₁, hP₁⟩ := hK₁
  obtain ⟨y₂, Dy₂, hy₂, hE₂, hd₂, hP₂⟩ := hK₂
  have hy₂a : y₂ ^ a ≠ 0 := pow_ne_zero _ hy₂
  have hzd : B.IsDivOf Ω Cm.F (y₁ / y₂ ^ a) (Dy₁ - a • Dy₂) :=
    DivisorUniquenessFibre.div_quot hd₁ (isDivOf_pow₇ hd₂ a) hy₂a
  have hinv : ∀ g, ρ g (y₁ / y₂ ^ a) = y₁ / y₂ ^ a := by
    intro g
    rw [map_div₀, map_pow, hE₁ g, hE₂ g, hχ, MonoidHom.pow_apply, Units.val_pow_eq_pow_val,
      Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow]
    have hc : algebraMap Ω Cm.F (((χ₂ g : Ωˣ) : Ω) ^ a) ≠ 0 :=
      (map_ne_zero _).2 (pow_ne_zero _ (Units.ne_zero _))
    exact mul_div_mul_left _ _ hc
  obtain ⟨f, hf⟩ := (hCov.2.2.2.2 (y₁ / y₂ ^ a)).2 hinv
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact div_ne_zero hy₁ hy₂a (by rw [← hf]; exact map_zero j)
  have hPu : ZarhinThetaJacobians.IsDivisorPullback₂ j (D₁ - a • D₂) (Dy₁ - a • Dy₂) :=
    CoverPairingPart02.pu_sub j hP₁ (CoverPairingPart02.coverPairing_lemma2 j hP₂ a)
  refine ⟨f, hf0, CoverPairingPart02.down j ρ hCov hf0 hPu ?_⟩
  have : j f = y₁ / y₂ ^ a := hf
  rw [this]; exact hzd

end PadicSections.G.Mv
