import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem card_le_two_mul_finrank_of_equivariant (hC3 : C3) (hBd : Bd) (hG4 : G4) {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ B : Type}
    [NormedCommRing R] [Field Ω] [Field κ] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
    (E : El P b a ε) (Y : TiltedEllipticCover E B) {M : Type} [AddCommGroup M] [Module ℚ_[l] M] [FiniteDimensional ℚ_[l] M] {I : Type}
    [Fintype I] (g : Au l → M →ₗ[ℚ_[l]] M) (j : I → M →ₗ[ℚ_[l]] E.toSv.Z)
    (hg : ∀ σ, IsIsometryFixingField k σ → Function.Bijective (g σ)) (hj : ∀ i σ, IsIsometryFixingField k σ → j i ∘ₗ g σ = E.V.g σ ∘ₗ j i)
    (hli : LinearIndependent ℚ_[l] j) : Fintype.card I ≤ 2 * Module.finrank ℚ_[l] M := by
  have hok := E.ok
  have hWk := hok.2.2.2.2.2.1
  have hpow : (E.la : ℂ_[l]) ^ l ^ 2 = E.la := by
    have := congrArg Subtype.val hok.2.2.1
    simpa using this
  have hlk : (E.la : ℂ_[l]) ∈ k.1 := hok.2.2.2.1 _ hpow
  have hco : ∀ p i, ((E.D.a p 0 i : IntegerSubring₃ k) : ℂ_[l]) ∈ Subring.closure {(E.la : ℂ_[l])} := by
    intro p i
    have h1 := hWk.2.1 p i
    have h2 := (Subring.mem_map (f := (IntegerSubring₃ k).subtype)).2 ⟨_, h1, rfl⟩
    rw [RingHom.map_closure, Set.image_singleton] at h2
    exact h2
  have hLf := (hG4 l f 0 k ρ R Ω κ Ω B P b a ε E Y).1
  obtain ⟨-, J, hcard, hLi⟩ := hC3 l f k ρ R E.K M I P E.D E.C E.V E.la ε j hWk.1 hlk hpow hco hLf hli
  have hPe : ∀ i : J, P.IsPeriod₂ g ((E.V.lg (0, 0)).comp (j i).toAddMonoidHom) := by
    intro i x
    obtain ⟨h1, h2, h3⟩ := (E.V.pe (0, 0)).1 (j i x)
    refine ⟨h1, fun c => ?_, fun σ hσ => ?_⟩
    · simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul]
      exact h2 c
    · simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe]
      rw [← LinearMap.comp_apply, hj i σ hσ, LinearMap.comp_apply]
      exact h3 σ hσ
  have hJ := (hBd l f k ρ R M J P g (fun i : J => (E.V.lg (0, 0)).comp (j i).toAddMonoidHom) hg hPe hLi).1
  rw [Fintype.card_coe] at hJ
  omega

end PadicSections.G.LocalCurveModels
