import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BernsteinTypes.MaximalCompactValuations
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
noncomputable section
namespace ArtinGaloisProofs.SphericalIffUnramified

theorem mem_fix {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (S : Set (GL (Fin n) x.K)) (y : σ.V) :
    y ∈ ArtinGalois.Fam.FixedVectorsOfSet σ S ↔ ∀ g ∈ S, σ.π g y = y := by
  unfold ArtinGalois.Fam.FixedVectorsOfSet
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  exact forall₂_congr fun g _ => sub_eq_zero

theorem main {B : ArtinGalois.Fam.Base} (D : ArtinGalois.Fam.Datum B) (w : RamanujanSelberg.Pl D.K) (φ : RamanujanSelberg.G D.K D.N → ℂ)
    (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) (hl : ArtinGalois.Aut.Loc w φ σ) :
    ArtinGalois.Fam.FixedVectorsOfSet σ (ArtinGalois.Fam.IntegralGeneralLinear₃ D w) ≠ ⊥ ↔ ArtinGalois.Fam.UnrAt w φ := by
  have hn : 0 < D.N := B.fp.out.pos
  obtain ⟨π, -, hL⟩ : ∃ π : AutomorphicRepresentationsGL.Cusp D.K (Fin D.N), π.Unitary ∧ RamanujanSelberg.Link φ π :=
    RamanujanSelberg.down D.K (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.mkF hn φ hc)
  obtain ⟨e0, he0⟩ := RegularReciprocity.WeilDeligneComparison₂.loc_link RamanujanSelberg.down RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.hkL RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.strongMultiplicityOneSatake_holds hn hs hl.2 π hL
  let e : σ.V ≃ₗ[ℂ] (π.loc w).Y := e0
  have he : ∀ g (y : σ.V), e (σ.π g y) = (π.loc w).π g (e y) := he0
  have hK := (RamanujanSelberg.hkL D.K D.N w).1
  have hGO : ∀ k, k ∈ ArtinGalois.Fam.IntegralGeneralLinear₃ D w ↔ k ∈ RamanujanSelberg.KO w D.N := fun k => by rw [mem_maximalCompact_iff_valuation_le_one₂]; rfl
  constructor
  · intro h
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have fix := (mem_fix σ _ y).1 hy
    have hsph : (π.loc w).Sph := ⟨e y, fun h0 => hy0 (e.injective (h0.trans (map_zero e).symm)),
      fun k hk => by rw [← he, fix k ((hGO k).2 (hK ▸ hk))]⟩
    exact ⟨_, ArtinGaloisProofs.StrongMultiplicityOneSatake₂.satakeAt_of_spherical_component hn ⟨hc, hs⟩ π hL w hsph⟩
  · rintro ⟨a, ψ, hψ, hψ0, hsat⟩ hbot
    have hψc := (ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds D.K D.N φ hn ⟨hc, hs⟩ ψ hψ hψ0).1.1
    have hπ : ∀ v a, RamanujanSelberg.Sat v φ a → RamanujanSelberg.satR π v = a := fun v a ha =>
      ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds D.K D.N φ π v hL).1 a ha).2
    obtain ⟨y, hy0, hy⟩ := ArtinGaloisProofs.FixedLocalEigenvectors.loc_vec hn hs hψ hψc π hπ w (RamanujanSelberg.KO w D.N) (RamanujanSelberg.hkL D.K D.N w).2.1 hsat.2.1
    have hm : e.symm y ∈ ArtinGalois.Fam.FixedVectorsOfSet σ (ArtinGalois.Fam.IntegralGeneralLinear₃ D w) := (mem_fix σ _ _).2 fun k hk =>
      e.injective (by rw [he, e.apply_symm_apply]; exact hy k ((hGO k).1 hk))
    rw [hbot, Submodule.mem_bot] at hm
    exact hy0 (by simpa using congrArg e hm)

end ArtinGaloisProofs.SphericalIffUnramified

theorem ArtinGalois.Fam.sphUnr_holds : ArtinGalois.Fam.SphUnr := by
  unfold ArtinGalois.Fam.SphUnr
  intro B D c _ w _ φ hc hs σ hl
  exact ArtinGaloisProofs.SphericalIffUnramified.main D w φ hc hs σ hl
