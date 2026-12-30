import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.SystemExistence
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
set_option autoImplicit false
open Filter
noncomputable section
namespace ArtinGaloisProofs.LocalEigenvectorSpan

theorem main {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) (w : RamanujanSelberg.Pl F) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n)
    (K' : Subgroup (GL (Fin f.n) (w.adicCompletion F))) (θ : GL (Fin f.n) (w.adicCompletion F) → ℂ)
    (φ' : RamanujanSelberg.G F f.n → ℂ) (hloc : ArtinGalois.Aut.Loc w f.φ σ) (hsp : φ' ∈ ArtinGalois.Aut.SatakeSpan f.φ) (h0 : φ' ≠ 0)
    (hop : IsOpen {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h})
    (hK : ∀ g ∈ K', ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = θ g * φ' h) :
    ∃ a : σ.V, a ≠ 0 ∧ ∀ g ∈ K', σ.π g a = θ g • a := by
  have hsph : ArtinGalois.Aut.Sph f.φ := hloc.1
  obtain ⟨⟨hc, -⟩, -⟩ := ArtinGaloisProofs.F8B_cen.cen_main f.cusp hsph hsp h0
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 f.cusp.ne
  have G := ArtinGaloisProofs.F8B_cen.good_of_mem f.cusp hsph hg0 hsp
  obtain ⟨πf, -, hLf⟩ := RamanujanSelberg.down F f
  obtain ⟨π, -, hL⟩ := RamanujanSelberg.down F (⟨f.n, f.pos, φ', hc⟩ : RamanujanSelberg.Form F)
  have hsat : ∀ᶠ u in cofinite, RamanujanSelberg.satR π u = RamanujanSelberg.satR πf u := by
    filter_upwards [hsph, G.sat] with u hb h2
    obtain ⟨b, hb⟩ := hb
    exact ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F f.n φ' π u hL).1 b (h2 b hb)).2.trans
      ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F f.n f.φ πf u hLf).1 b hb).2.symm
  obtain ⟨E1, hE1⟩ := (RamanujanSelberg.strongMultiplicityOneSatake_holds F f.n π πf f.pos hsat w).1
  obtain ⟨E0, hE0⟩ := ArtinGaloisProofs.FlathLocalFixedLines.loc_link f.pos hloc hLf
  have hE0' : ∀ g (z : σ.V), E0 (σ.π g z) = (πf.loc w).π g (E0 z) := hE0
  obtain ⟨y, hy, hA⟩ := hL.1 w hop
  have eig : ∀ g ∈ K', (π.loc w).π g y = θ g • y := by
    intro g hg
    have := hA (Fin 2) ![1, -θ g] ![g, 1] (fun x => by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, mul_one, hK g hg x]
      ring)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_smul,
      Module.End.one_apply, neg_smul] at this
    exact add_neg_eq_zero.mp this
  refine ⟨E0.symm (E1 y), fun h => hy (E1.injective ((E0.symm.injective (h.trans (map_zero _).symm)).trans
    (map_zero _).symm)), fun g hg => E0.injective ?_⟩
  rw [hE0', LinearEquiv.apply_symm_apply, ← hE1, eig g hg, map_smul, map_smul, LinearEquiv.apply_symm_apply]

end ArtinGaloisProofs.LocalEigenvectorSpan
