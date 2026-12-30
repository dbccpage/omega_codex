import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.ThirdPlace
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.SphericalInertiaTraces

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedFrobeniusForm
open LocalGlobalTorsion.T.TwistedTraceFamily
section frob
open ModularityOverCMFields.CharacterValuesAtFrobenius
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : LocalGlobalTorsion.PGL2HeckeData F E}

theorem theta_frob {ι : Ql l ≃+* ℂ} {ρb : Rep 2 (kl l)} {ab : Pl F → kl l} {c : LocalGlobalTorsion.Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}
    {θ : LocalGlobalTorsion.RC F (OE E')} {Θ : G → c.T.Rˣ} {w : Pl F} {P : Ideal Zb} {φ : G} (hP : LocalGlobalTorsion.UnramifiedPieceHypotheses ι ρb ab c w₀ X)
    (art : LocalGlobalTorsion.IsArtinGaloisCharacter F Θ (c.eta θ)) (hX : w ∉ X) (hl : w ∉ UnitaryTraceFormula.ovP F l) (hθ : θ.Unr w) (hOv : TameTaylorWilesSystems.Ov w P)
    (hφ : IsFrob F P φ) : Θ φ⁻¹ = c.eta θ w (D.ϖ w) := by
  have hv := (TameTaylorWilesSystems.T.rc F w P hOv).2.2.2 φ hφ
  have n0 : TameTaylorWilesSystems.rc w P φ⁻¹ ≠ 0 := fun e => by
    rw [e, map_zero] at hv; exact WithZero.exp_ne_zero hv.symm
  have hf : φ⁻¹ ∈ loc F P := inv_mem (LocalLiftingRing.B.frob_loc inferInstance hOv.1 hφ)
  rw [art.2.2 w P φ⁻¹ hOv hf n0]
  have hu : Valued.v (((Units.mk0 _ n0 : (Fv w)ˣ)) : Fv w) = Valued.v ((D.ϖ w : (Fv w)ˣ) : Fv w) := by
    rw [Units.val_mk0, hv]; exact (hP.ok.unif w).symm
  have h1 := loc_eq c.ψ (hP.pc.unr w hX hl) _ _ hu
  have h2 := loc_eq θ hθ _ _ hu
  rw [Units.val_mk0] at h1 h2
  rw [LocalGlobalTorsion.Pc.eta, LocalGlobalTorsion.Pc.eta, h1, h2]

theorem frobeniusCharacterValues_unramified (hC : ConjugationActionOnPlaces) : FrobeniusCharacterValues := by
  intro l _ ι E E' F _ _ D ρb ab c w₀ X θ Θ s e w P φ hP art hs hs' he hE hw hcw hθ hθ' hOv hφ
  obtain ⟨-, -, hcj⟩ := hC F s hs hs'
  obtain ⟨hOv', hφ', -⟩ := hcj w P hOv
  have hB : w ∉ D.B := fun h => hw (Finset.mem_union_left _ h)
  have hX : w ∉ X := fun h => hw (Finset.mem_union_right _ h)
  have hl : w ∉ UnitaryTraceFormula.ovP F l := fun h => hB (hP.ok.sub.2.2 h)
  have hB' : cP (E := F) w ∉ D.B := fun h => hB (by simpa [UnitaryLift.conjPlace_conjPlace₆] using hP.ok.cj.1 _ h)
  have hX' : cP (E := F) w ∉ X := fun h => hX (by simpa [UnitaryLift.conjPlace_conjPlace₆] using hP.xc _ h)
  have hl' : cP (E := F) w ∉ UnitaryTraceFormula.ovP F l := fun h => hB' (hP.ok.sub.2.2 h)
  have e1 : algebraMap (OE E') c.T.R (PolarisedDeformation.integralCyclotomicChar E' φ⁻¹) * (qw w : c.T.R) = 1 := by
    have := congrArg (algebraMap (OE E') c.T.R) (ModularityOverCMFields.CharacterValuesAtFrobenius.eps_q (E' := E') hOv hl hφ)
    simpa using this
  refine ⟨e1, theta_frob hP art hX hl hθ hOv hφ, ?_⟩
  have e2 : Θ (s * φ⁻¹ * s⁻¹) = c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)) := by
    have := theta_frob hP art hX' hl' hθ' hOv' (hφ' φ hφ)
    rwa [show (s * φ * s⁻¹)⁻¹ = s * φ⁻¹ * s⁻¹ by group] at this
  have e3 : (e φ⁻¹ : c.T.R) = (qw w : c.T.R) ^ 2 := by
    have h := hE φ⁻¹
    calc (e φ⁻¹ : c.T.R) = (e φ⁻¹ : c.T.R) * (algebraMap (OE E') c.T.R (PolarisedDeformation.integralCyclotomicChar E' φ⁻¹) * (qw w : c.T.R)) ^ 2 := by
          rw [e1, one_pow, mul_one]
      _ = ((e φ⁻¹ : c.T.R) * algebraMap (OE E') c.T.R (PolarisedDeformation.integralCyclotomicChar E' φ⁻¹) ^ 2) * (qw w : c.T.R) ^ 2 := by ring
      _ = (qw w : c.T.R) ^ 2 := by rw [h, one_mul]
  rw [cjT, Units.val_mul, e3, e2]
end frob

section inert
open ModularityOverCMFields.ArtinMapInertia

theorem inertiaCharacterValues_unramified (hC : ConjugationActionOnPlaces) : InertV := by
  intro l _ ι E E' F _ _ D ρb ab c w₀ X θ Θ s e v P n hP hA hs hs' he hE hX h1 h2 h3 hO hn
  have hu : c.ψ.Unr v := hP.pc.unr v hX h1
  have hcX : cP (E := F) v ∉ X := fun h => hX (by simpa [UnitaryLift.conjPlace_conjPlace₆] using hP.xc _ h)
  have hu' : c.ψ.Unr (cP (E := F) v) := hP.pc.unr _ hcX h2
  have hv := (TameTaylorWilesSystems.T.rc F v P hO).1 n hn
  have hε : PolarisedDeformation.integralCyclotomicChar E' n = 1 := Subtype.ext (LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hO.1 (not_mem hO h1) hn.1)
  have hen : e n = 1 := Units.ext (by simpa [hε] using hE n)
  refine ⟨hv, Theta_eq_theta_on_inertia_of_unramified hA hu hO hn, hen, fun hθ => ?_⟩
  obtain ⟨-, -, hc⟩ := hC F s hs hs'
  obtain ⟨hO', -, hi⟩ := hc v P hO
  have hm := hi n hn
  have hT : Θ (s * n * s⁻¹) = 1 := Units.ext (by
    rw [Theta_eq_theta_on_inertia_of_unramified hA hu' hO' hm, hθ _ ((TameTaylorWilesSystems.T.rc F _ _ hO').1 _ hm)]
    simp)
  simp [cjT, hen, hT]

end inert

theorem traceInertiaInvariance_unramified : TraceInertiaInvariance₂ := by
  intro l _ ι E E' F _ _ D ρb ab c w₀ X θ R Θ J r σ t v P n g hP hG hv hl hcl hO hn hg
  refine ModularityOverCMFields.SphericalInertiaTrace.t_eq hG.fam hP.fd (mul_mem hg hn.2) hg fun j => ?_
  obtain ⟨Pi, -, -, sp, -, -, -, -, fr⟩ := hG.pi j
  have h0 : v ≠ w₀ := fun e => hl (e ▸ hP.w0)
  have h1 : v ≠ cP (E := F) w₀ := fun e => hcl (by
    have h2 : cP (E := F) (cP (E := F) w₀) = w₀ := AutomorphyLiftingStatement.cPl_cPl w₀
    rw [e, h2]; exact hP.w0)
  have hu := (fr v ⟨P, hO.1, hO.2.symm⟩ hl (sp v hv h0 h1)).1 n hn
  rw [(hG.fam.rep j).1 g hg n hn.2, hu, mul_one]
end LocalGlobalTorsion.T.UnramifiedFrobeniusForm
