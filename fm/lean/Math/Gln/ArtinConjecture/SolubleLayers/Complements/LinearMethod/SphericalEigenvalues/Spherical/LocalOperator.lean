import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Spherical.DoubleCosets
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LevelComparison
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.SphericalTraceIntegrality
open ArtinGalois.Fam Module
variable {B : Base} {D : Datum B} {c : Coef B} {w : RamanujanSelberg.Pl D.K} {φ : RamanujanSelberg.G D.K D.N → ℂ} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N}

variable (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w)
include hw

theorem exists_op {W} {C : ArtinGalois.Fam.Cx D c (RamifiedHeckeFunction D c W)} (ok : D.SatisfiesStandingConditions) (spec : C.Spec2 W) (t) : ∃ (hh : RamifiedHeckeFunction D c W) (a : c.O), a ≠ 0 ∧
    ∀ {n} {χ : Arith D} {φ f σ l}, IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → IsForm n χ φ → EvF (c := c) n χ φ f → ArtinGalois.Aut.Loc w φ σ → Eig (RamanujanSelberg.KO w D.N) t σ.π l →
      C.hdim (f.comp (prT D c n)) D.β ≠ 0 → ∃ d, C.hdim (f.comp (prT D c n)) D.β = d * finrank ℂ (FixedVectorsOfSet σ (Ucg (D := D) w)) ∧
        C.TrOn (f.comp (prT D c n)) hh (d * (a * B.iC.symm l * finrank ℂ (FixedVectorsOfSet σ (RamanujanSelberg.KO w D.N)))) := by
  obtain ⟨h0, hh, a, a0, is, lift, tr⟩ := exists_loc hw c W t
  refine ⟨hh, a, a0, fun {n χ φ f σ l} fin m form ev loc eig ne => ?_⟩
  obtain ⟨ϖ, hϖ, c₀, h₁⟩ := Partner.cmpHIn B D c W C ok.2 ok.1 spec n χ f φ fin m form.2.1 form.1 loc.1 ev
  obtain ⟨c₁, h₂⟩ := hopLoc Partner.complexHeckeComparisonAtPoint₂ Partner.p2 ArtinGalois.CuspidalCohomologyInputs.flathOpenLevel_holds B D c W ok.2 ok.1 n χ f φ fin m form loc.1 ev ϖ hϖ
  obtain ⟨o, ψ, hψ, ι, into, onto, ker, op⟩ := h₁ _ (le_max_left c₀ c₁)
  obtain ⟨d, T, hT, dim, st, e⟩ := h₂ _ (le_max_right c₀ c₁) o ψ hψ w hw h0 is hh lift σ loc
  obtain ⟨hd, k⟩ := ArtinGaloisProofs.HeckeTraceComparison.trOn_of C f ι (UnitPartEigenspace o D.β) into onto ker hh _ st (op hh) fun x m => (ArtinGaloisProofs.f7_71.mem_genEigenspace_iff C n f x).1 (ArtinGaloisProofs.f7_71.coboundaries_le_genEigenspace C n f m)
  replace hd := hd.trans dim
  rw [e, tr σ T l hT eig (.of_finrank_pos (Nat.pos_of_ne_zero (right_ne_zero_of_mul (hd ▸ ne)))), map_mul, map_mul, map_natCast, RingEquiv.symm_apply_apply] at k
  exact ⟨d, hd, k⟩
end ArtinSoluble.SphericalTraceIntegrality
