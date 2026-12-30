import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem chi_ne_zero₄ {l : ℕ} [Fact l.Prime] (σ : Au l) : chi σ ≠ 0 := by
  unfold chi
  exact ((Units.isUnit _).map zc).ne_zero

theorem legendre_parameter_rationality {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
    {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε) :
    (E.la : ℂ_[l]) ∈ k.1 ∧ (E.la : ℂ_[l]) ^ l ^ 2 = E.la ∧ E.D.Γ = {(0, 0)} ∧
      ∀ p i, (E.D.a p 0 i : ℂ_[l]) ∈ Subring.closure {(E.la : ℂ_[l])} := by
  have hp : (E.la : ℂ_[l]) ^ l ^ 2 = E.la := by
    have := congrArg (fun x : IntegerSubring₃ k => (x : ℂ_[l])) E.ok.2.2.1
    simpa using this
  refine ⟨E.ok.2.2.2.1 _ hp, hp, E.ok.2.2.2.2.2.1.1, fun p i => ?_⟩
  have h := E.ok.2.2.2.2.2.1.2.1 p i
  have h2 : (IntegerSubring₃ k).subtype (E.D.a p 0 i) ∈ (Subring.closure {E.la}).map (IntegerSubring₃ k).subtype := ⟨_, h, rfl⟩
  rw [RingHom.map_closure, Set.image_singleton] at h2
  exact h2

theorem isPeriod_lg_comp_of_equivariant {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type}
    [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε) (S : Sv P r)
    (V : Submodule ℚ_[l] S.Z) (gV : Au l → V →ₗ[ℚ_[l]] V) (j : CoverHom E S)
    (hgV : ∀ σ, IsIsometryFixingField k σ → ∀ z, (gV σ z).1 = S.V.g σ z)
    (hj : ∀ σ, IsIsometryFixingField k σ → j ∘ₗ S.V.g σ = E.V.g σ ∘ₗ j) :
    P.IsPeriod₂ gV ((E.V.lg (0, 0)).comp (j ∘ₗ V.subtype).toAddMonoidHom) := by
  intro x
  have hp := (E.V.pe (0, 0)).1
  refine ⟨(hp (j x.1)).1, fun c => ?_, fun σ hσ => ?_⟩
  · show E.V.lg (0, 0) (j (c • x).1) = _
    rw [Submodule.coe_smul, map_smul]
    exact (hp (j x.1)).2.1 c
  · show E.V.lg (0, 0) (j (gV σ x).1) = P.ac σ (E.V.lg (0, 0) (j x.1))
    rw [hgV σ hσ x]
    have := LinearMap.congr_fun (hj σ hσ) x.1
    simp only [LinearMap.comp_apply] at this
    rw [this]
    exact (hp (j x.1)).2.2 σ hσ

theorem bijective_of_det_eq_chi_pow {l : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V]
    (g : ℕ) (φ : V →ₗ[ℚ_[l]] V) (σ : Au l) (h : algebraMap _ ℂ_[l] (LinearMap.det φ) = chi σ ^ g) : Function.Bijective φ := by
  have hd : LinearMap.det φ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h
    exact pow_ne_zero g (chi_ne_zero₄ σ) h.symm
  exact (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))

theorem periods_li_reindex {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
    {M I I' : Type} [AddCommGroup M] [Module ℚ_[l] M] [Fintype I] [Fintype I'] (e : I ≃ I') (w : I → M →+ R)
    (h : P.PeriodsIndependent w) : P.PeriodsIndependent fun i => w (e.symm i) := by
  intro c hc
  have h0 := h (fun t => c (e t)) (fun x => by
    rw [← hc x, ← Equiv.sum_comp e.symm]
    simp)
  funext i
  simpa using congrFun h0 (e.symm i)

end PadicSections.G.LocalCurveModels
