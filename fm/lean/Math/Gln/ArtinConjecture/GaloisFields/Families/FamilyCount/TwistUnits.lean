import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.UnramifiedCharacter
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.Polarization
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.CentralCharacterBound
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Fam.F8B_hk2

variable {k : Fld} [NumberField k] [IsCMField k]

theorem member_pol_tw (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) {Tw : Tower2 k} {e : ℕ} {t t' : Tw.Dat} {f f' : RamanujanSelberg.Form k}
    (hf : f.n = Tw.N) (hf' : f'.n = Tw.N) (hm : Tw.Member e t f) (hm' : Tw.Member e t' f') {w w' : RamanujanSelberg.Pl k}
    (hc : UnitaryTraceFormula.IsConjugatePlace w w') (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f'.n)
    (l1 : ArtinGalois.Aut.Loc w f.φ σ) (l2 : ArtinGalois.Aut.Loc w f'.φ σ')
    (hi : ArtinGalois.AutomorphicHeckeAnalysis.UnrTw (hf ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) (hf' ▸ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N))
    (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w') f.n) (τ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w') f'.n) (l3 : ArtinGalois.Aut.Loc w' f.φ τ) (l4 : ArtinGalois.Aut.Loc w' f'.φ τ') :
    ArtinGalois.AutomorphicHeckeAnalysis.UnrTw (hf ▸ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w') Tw.N) (hf' ▸ τ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w') Tw.N) := by
  have hp := hm.1.2.2
  have hp' := hm'.1.2.2
  obtain ⟨n1, p1, φ1, c1⟩ := f
  obtain ⟨n2, p2, φ2, c2⟩ := f'
  simp only at hf hf' σ σ' τ τ' l1 l2 l3 l4 hi hp hp' ⊢
  subst hf
  subst hf'
  obtain ⟨χ, hχ, htw⟩ := hi
  obtain ⟨χ', hχ', -, htw'⟩ := pr.polLoc k _ p1 φ1 φ2 c1 c2 w w' σ σ' τ τ' χ hp hp' hc l1 l2 l3 l4 hχ htw
  exact ⟨χ', hχ', htw'⟩

theorem twAt_all (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) {Tw : Tower2 k} {H : Finset (RamanujanSelberg.Pl k)}
    (hcov : ∀ w ∈ Tw.Sd, w ∈ H ∨ ∃ w₀ ∈ H, UnitaryTraceFormula.IsConjugatePlace w₀ w) {e : ℕ} {t t' : Tw.Dat}
    (h : ArtinGalois.AutomorphicHeckeAnalysis.TwAt Tw H e t t') {f f' : RamanujanSelberg.Form k} (hf : f.n = Tw.N) (hf' : f'.n = Tw.N)
    (hm : Tw.Member e t f) (hm' : Tw.Member e t' f') (w : RamanujanSelberg.Pl k) (hw : w ∈ Tw.Sd)
    (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f'.n) (l : ArtinGalois.Aut.Loc w f.φ σ) (l' : ArtinGalois.Aut.Loc w f'.φ σ') :
    ArtinGalois.AutomorphicHeckeAnalysis.UnrTw (hf ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) (hf' ▸ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) := by
  have tr := pr.tree
  obtain ⟨f1, f1', hf1, hf1', hm1, hm1', hH⟩ := h
  have atH : ∀ w ∈ H, ∀ (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f'.n), ArtinGalois.Aut.Loc w f.φ σ →
      ArtinGalois.Aut.Loc w f'.φ σ' → ArtinGalois.AutomorphicHeckeAnalysis.UnrTw (hf ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) (hf' ▸ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) := by
    intro w hw σ σ' l l'
    obtain ⟨ρ, ρ', lρ, lρ', ⟨χ, hχ, htw⟩⟩ := hH w hw
    exact ⟨χ, hχ, isTw_of_iso_tw (key_iso tr hm hm1 hf hf1 w σ ρ l lρ)
      (isTw_tw_iso htw (key_iso tr hm1' hm' hf1' hf' w ρ' σ' lρ' l'))⟩
  rcases hcov w hw with hwH | ⟨w₀, hw₀, hc⟩
  · exact atH w hwH σ σ' l l'
  · obtain ⟨ρ, lρ⟩ := comp_ex tr f (member_sph hm) w₀
    obtain ⟨ρ', lρ'⟩ := comp_ex tr f' (member_sph hm') w₀
    exact member_pol_tw pr hf hf' hm hm' hc ρ ρ' lρ lρ' (atH w₀ hw₀ ρ ρ' lρ lρ') σ σ' l l'

theorem units_eq {Tw : Tower2 k} {f f' : RamanujanSelberg.Form k} (hf : f.n = Tw.N)
    (hf' : f'.n = Tw.N) {c c' : (RamanujanSelberg.Ad k)ˣ →* Circle} (hc : Cen f.φ c) (hc' : Cen f'.φ c') (w : RamanujanSelberg.Pl k)
    (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f'.n) (l : ArtinGalois.Aut.Loc w f.φ σ) (l' : ArtinGalois.Aut.Loc w f'.φ σ')
    (h : ArtinGalois.AutomorphicHeckeAnalysis.UnrTw (hf ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) (hf' ▸ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N))
    (u : (w.adicCompletionIntegers k)ˣ) :
    c (uF w (Units.map (w.adicCompletionIntegers k).subtype.toMonoidHom u)) =
      c' (uF w (Units.map (w.adicCompletionIntegers k).subtype.toMonoidHom u)) := by
  obtain ⟨χ, hχ, htw⟩ := h
  have h1 := isCentralCharacter_cast hf σ (isCentralCharacter_local_component f w σ l)
  have h2 := isCentralCharacter_cast hf' σ' (isCentralCharacter_local_component f' w σ' l')
  have hu : Valued.v (((Units.map (w.adicCompletionIntegers k).subtype.toMonoidHom u : (w.adicCompletion k)ˣ)) :
      w.adicCompletion k) = 1 := (integers_isUnit_iff (x := LocalCorrespondence.lf w)).1 u.isUnit
  have := isTw_cc htw h1 h2 (Units.map (w.adicCompletionIntegers k).subtype.toMonoidHom u)
  rw [hχ _ hu, one_pow, mul_one] at this
  have this' := congrArg (fun z : ℂˣ => (z : ℂ)) this
  simp only [MonoidHom.comp_apply] at this'
  apply Circle.ext
  rw [uF_apply_eq_loc, eq_centralCharacter_of_scalar_mul f.cusp hc, eq_centralCharacter_of_scalar_mul f'.cusp hc']
  exact this'.symm

end ArtinGaloisProofs.FamilyCount
