import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TameCoverForms.PullbackInvariant
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.FrobeniusInterpolation
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.AlgebraicBaseChange
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

def TameCoverKodairaSpencerZeroEach : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C₂ C₁ : Cv k Ω, C₂.IsCurveModel → C₁.IsCurveModel → ∀ (G : Type) [CommGroup G] [Fintype G], ¬ p ∣ Fintype.card G →
  ∀ (j : C₂.F →ₐ[Ω] C₁.F) (ρ : G →* (C₁.F ≃ₐ[Ω] C₁.F)), Cov C₂ C₁ j ρ →
  ∀ (Δ₂ : CoordinateDerivation₂ C₂) (Δ₁ : CoordinateDerivation₂ C₁), Δ₁.t₀ = j Δ₂.t₀ →
  ∀ (L : Subfield k) (F₂ : Subfield C₂.F), SL p L → IsFormOver₂ C₂ L F₂ →
    (∀ D : Ω → Ω, DerOn (iO L) D → IsKodairaSpencerMapAlongForm Δ₂ L F₂ D 0) →
  ∃ F₃ : Subfield C₁.F, IsFormOver₂ C₁ L F₃ ∧ ∀ D : Ω → Ω, DerOn (iO L) D →
    ∃ ks₁ : C₁.F → Ω, IsKodairaSpencerMapAlongForm Δ₁ L F₃ D ks₁ ∧ ∀ q ∈ B.LSp (2 • Δ₁.K₀), ks₁ q = 0

theorem covZ2_of_kd1_kd2_ksE_mp0 (hKd1 : CoverDifferentialsSecondProperty) (hKd2 : CoverDifferentialsThirdProperty) (hKsE : KsE) (hMp0 : FunctionFieldMapProperties) : TameCoverKodairaSpencerZeroEach := by
  intro p k Ω _ _ _ hp hU C₂ C₁ hC₂ hC₁ G _ _ hcard j ρ hCov Δ₂ Δ₁ hΔ L F₂ hSL hF₂ h0
  haveI : IsAlgClosed Ω := hU.2.2.1
  haveI : CharP k p := hU.1
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hG0 : ((Fintype.card G : ℕ) : Ω) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff Ω p]; exact hcard
  obtain ⟨F₃, hF₃, hk⟩ := hKd2 p k Ω hp hU C₂ C₁ hC₂ hC₁ Δ₂ G hcard j ρ hCov Δ₁ hΔ mul_comm L F₂ hSL hF₂
  refine ⟨F₃, hF₃, fun D hD => ?_⟩
  obtain ⟨ks₁, hks₁, hlin, -⟩ := (hKsE p k Ω hp hU C₁ hC₁ Δ₁ L F₃ hSL hF₃).1 D hD
  obtain ⟨hj, hinv⟩ := hk D 0 ks₁ hD (h0 D hD) hks₁
  refine ⟨ks₁, hks₁, fun q hq => ?_⟩
  have hK₀ : ZarhinThetaJacobians.IsDivisorPullback₂ j Δ₂.K₀ Δ₁.K₀ := (hKd1 p k Ω hp hU C₂ C₁ hC₂ hC₁ Δ₂ G hcard j ρ hCov Δ₁ hΔ).2.1
  have h2K : ZarhinThetaJacobians.IsDivisorPullback₂ j (2 • Δ₂.K₀) (2 • Δ₁.K₀) := CoverPairingPart02.coverPairing_lemma2 j hK₀ 2
  have hMp := (hMp0 p k k Ω hp hU C₂ C₁ hC₂ hC₁ j hCov.1).2.1
  have hst : ∀ g, ρ g q ∈ B.LSp (2 • Δ₁.K₀) := fun g => by
    have := PadicSections.G.IteratedFixedPowers.map_mem_LSp_of_push_eq hC₁.1 (ka (ρ g))
      (push_pullback_eq_self j ρ hCov hMp hC₂.1 hC₁.1 h2K g) hq
    exact this
  have hks0 : ks₁ 0 = 0 := by
    have := hlin 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _) 1
    rw [smul_zero, add_zero, one_mul] at this
    have h2 : ks₁ 0 + ks₁ 0 = ks₁ 0 + 0 := by rw [add_zero]; exact this.symm
    exact add_left_cancel h2
  have hadd : ∀ (s : Finset G), ks₁ (∑ g ∈ s, ρ g q) = ∑ g ∈ s, ks₁ (ρ g q) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hks0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hm : ∑ g ∈ s, ρ g q ∈ B.LSp (2 • Δ₁.K₀) := Submodule.sum_mem _ fun g _ => hst g
      have := hlin (ρ a q) (hst a) _ hm 1
      rw [one_smul, one_mul] at this
      rw [this, ih]
  set S := ∑ g : G, ρ g q with hS
  have hSinv : ∀ h : G, ρ h S = S := fun h => by
    rw [hS, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => ?_)
    simp [← AlgEquiv.mul_apply, ← map_mul]
  obtain ⟨q₀, hq₀⟩ := (hCov.2.2.2.2 S).2 hSinv
  have hSmem : S ∈ B.LSp (2 • Δ₁.K₀) := Submodule.sum_mem _ fun g _ => hst g
  have hq₀m : q₀ ∈ B.LSp (2 • Δ₂.K₀) := tameCoverForms_lemma1 j ρ hCov h2K (by
    have : j q₀ = S := hq₀
    rw [this]; exact hSmem)
  have e1 : ks₁ S = 0 := by
    have := hj q₀ hq₀m
    have hjq : j q₀ = S := hq₀
    rw [hjq] at this
    rw [this]; simp
  have e2 : ks₁ S = (Fintype.card G : Ω) * ks₁ q := by
    rw [hS, hadd, Finset.sum_congr rfl (fun g _ => hinv g q hq), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  rw [e1] at e2
  exact (mul_eq_zero.mp e2.symm).resolve_left hG0

end PadicSections.G.Mv
