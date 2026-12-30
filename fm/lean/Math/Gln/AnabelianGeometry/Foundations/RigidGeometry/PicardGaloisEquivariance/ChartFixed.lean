import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.Twist
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.DiscTransport
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ValuesAtPushedPlace
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.Expansions
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section Pl
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F}
  {C : PolarGapLaurentChart D ℂ_[l] K}

theorem mem_V_of_mem_integralOverChart (M : GaussModel b F) (w : M.SpecialFibrePlace) (i : Fin M.n) (a : F) (ha : a ∈ IntegralOverChart b (M.ch w)) : a ∈ M.V i := by
  have hG : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩
  have ht : (M.V i).valuation M.t = 1 := by
    have h1 := hG.2 0 (zero_mem _)
    rwa [map_zero, sub_zero] at h1
  refine mem_valuationSubring_of_isIntegral_closure (M.V i) _ ?_ a ha
  intro z hz
  rcases hz with rfl | ⟨c, hc, rfl⟩
  · unfold GaussModel.ch
    split_ifs
    · exact (ValuationSubring.valuation_le_one_iff _ _).1 ht.le
    · refine (ValuationSubring.valuation_le_one_iff _ _).1 ?_
      rw [map_inv₀, ht, inv_one]
  · exact (hG.1 c).2 hc

theorem exists_symm_algebraMap_eq_mem_iff (X : ModelInDiscsAtInfinity M τ C) (σ : Au l) (hσ : IsIsometryFixingField k σ) (c : Ω) :
    ∃ c', (τ σ).σ.symm (algebraMap Ω F c) = algebraMap Ω F c' ∧ (c ∈ b.O ↔ c' ∈ b.O) := by
  obtain ⟨c', hc'⟩ := (τ σ).keep_symm c
  refine ⟨c', hc', ?_⟩
  obtain ⟨c'', h1, h2⟩ := X.pl.1.1.cst σ hσ c'
  have h3 : c'' = c := by
    apply (algebraMap Ω F).injective
    rw [← h1, ← hc', RingEquiv.apply_symm_apply]
  subst h3
  rw [b.ok.2.2.1, b.ok.2.2.1, h2, hσ.1]

theorem symm_ch_eq_self (X : ModelInDiscsAtInfinity M τ C) (σ : Au l) (hσ : IsIsometryFixingField k σ) (w : M.SpecialFibrePlace) :
    (τ σ).σ.symm (M.ch w) = M.ch w := by
  have ht : (τ σ).σ.symm M.t = M.t := by
    rw [RingEquiv.symm_apply_eq]; exact ((X.pl.1.2 σ hσ).1).symm
  unfold GaussModel.ch
  split_ifs
  · exact ht
  · rw [map_inv₀, ht]
end Pl
end PadicSections.G.LocalCurveModels
