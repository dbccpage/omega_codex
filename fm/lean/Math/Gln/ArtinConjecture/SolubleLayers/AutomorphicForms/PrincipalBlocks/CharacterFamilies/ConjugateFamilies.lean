import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.PrincipalBlocks.Defs
namespace ArtinSoluble.X.PrincipalBernsteinBlock.Blk
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac Matrix

theorem inFam_of {F : Type} [Field F] [NumberField F] {v : Pl F} {n} (𝔤 : Fam n v) (sc : 𝔤.IsSupercuspidalFamily₂) {V : Type} [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ (GL (Fin n) (Fv F v)) V} (sm : Smooth τ) (hi : Irred τ) (θ : Representation ℂ (MM 𝔤) 𝔤.Y) (sθ : Smooth θ) (cu : (StandardLeviDatum 𝔤).Cusp θ)
    (p) (g : LocalHarmonicAnalysis.Jac.Gd (m0 𝔤) (m0 𝔤) p) (eq : ∀ m ∈ (StandardLeviDatum 𝔤).G0, ∀ y, sz 𝔤 0 (cw (L0 𝔤).gm (L0 𝔤).gm g m) y = θ m y) (q : LocalHarmonicAnalysis.Jac.SubQ ((L0 𝔤).X θ) τ) : InFam 𝔤 τ := by
  obtain ⟨ρ, T, hT⟩ := exists_irreducibleUnitaryCuspidal_equiv (sz_smooth 𝔤 0) (sz_irr 𝔤 0) (sz_cusp 𝔤 sc 0)
  obtain ⟨μ, L, i⟩ := (L0 𝔤).inS' ρ sθ cu (Submodule.eq_top_iff'.2 <| T.surjective.forall.2 fun y => typ_le_typF (𝒯 := ρ.cls (L0 𝔤).gm) ⟨p, g⟩ <|
    IsSubgroupEquivariant.apply_mem_typ_of_Eq0 (ρ := ρ.cls (L0 𝔤).gm ⟨p, g⟩) (π := θ) (T := T.toLinearMap) (fun m hm y => (hT _ (cw_mem_G0 (L0 𝔤).gm (L0 𝔤).gm g hm) y).trans (eq m hm _)) y) hi q
  obtain ⟨s, hs⟩ := not_forall.1 (mt iSup_eq_bot.2 i)
  obtain ⟨κ, L', e⟩ := exists_typ_nJ_ne_bot_of_pull L s.2 (fun _ => rfl) hs
  obtain ⟨W, _, _, σ, a, b, c, d⟩ := TT.all (L0 𝔤) L' 𝔤.β.surj (blk_eq (hb0 𝔤)) hi (L'.tt sm hi e)
  obtain ⟨z, S, e1, e2⟩ := exists_sz hT sc a b c
  exact ⟨z, (((cmp_eq _ (equivariant_normalizedTwist e1)).subquotient_of_injective (cmp_inj _ _ e2)).trans d)⟩
end ArtinSoluble.X.PrincipalBernsteinBlock.Blk
