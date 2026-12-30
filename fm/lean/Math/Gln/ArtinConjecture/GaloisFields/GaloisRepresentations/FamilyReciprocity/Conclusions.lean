import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FamilyReciprocity.ModelComparison
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef F0 Loci FamilyThroughAnchor Axis Lies Off WeightGroup Dg)
open ArtinSoluble.Main

theorem m_out_holds : ArtinGalois.ReciprocityTheoremAssembly.M_out := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.M_out
  intro hF hS hcoord hfam B Δ Bz c G M hL hDF hfix ρ hρ w hwp hwfix φ hφ
  have hgr : BelongsToGroundField (toReciprocityData Δ) G.A := ⟨G.datumOf, G.initialFamilyOf, G.isOmega₂⟩
  have hfit : ArtinGalois.ReciprocityTheoremAssembly.Fits (toReciprocityData Δ) G.A M.S := ⟨M.fits.E, M.fits.P, M.fits.F, M.fits.K, M.fits.ω, M.fits.rot, M.fits.c_L, M.fits.R, M.fits.d, M.fits.ξ⟩
  have norms_le_uniformBound : Big (toReciprocityData Δ) c := fun D A h => hL.ψ D A h.1 h.2.1
  have u : ∀ w : RamanujanSelberg.Pl G.D.K,
      (B.p : NumberField.RingOfIntegers G.D.K) ∈ w.asIdeal → ¬ G.D.LiesAbovePlaceSet₂ G.D.P w → ArtinGalois.Fam.UnrAt w G.φ0 :=
    fun w _ _ => (hF.familyAxis B G.D G.A c G.φ0 G.seed).1.2 w
  obtain ⟨k, hk⟩ := (hcoord hF B).1 c
  obtain ⟨m, ⟨b⟩⟩ := (hcoord hF B).2.1 G.D
  obtain ⟨e, he⟩ := ((hcoord hF B).2.2.1 c k hk (WeightGroup G.D × Dg G.D) m b.b).2
  obtain ⟨X, ⟨l⟩⟩ := hfam hF hS B (toReciprocityData Δ) G.D G.A M.S hgr hfit c
    ⟨G.D.S0, subset_rfl, G.D.qS, G.D.nn, G.D.hnn, G.φ0, G.𝔊, G.fam, u⟩ k m b e hk he
  let x : Pt (toReciprocityData Δ) := ⟨G.D, G.A, hgr, c, G.𝔊, G.φ0, G.seed, G.fam, G.axis, M.S, hfit, k, hk, m, b, e, he, X, l⟩
  have hH : ∀ v ∉ M.S.pR, X.H v = (M.Y.H v).map (M.e.trans l.eT.symm).toRingHom :=
    ArtinGaloisProofs.ReciprocityModelComparison.H_eq M hS hgr hfit u X l
  let σ : M.Y.𝕋 ≃+* X.T := M.e.trans l.eT.symm
  have hρ' : ArtinGalois.ReciprocityTheoremAssembly.IsRho X (ρ.map σ.toRingHom) := by
    refine ⟨fun n => ?_, fun g h hh => ?_, fun g g' hg' => ?_, fun v hv hd hR g hg => ?_⟩
    · simp only [Det.map_poly, Polynomial.coeff_map]
      exact ArtinGaloisProofs.ReciprocityModelComparison.isCont_equiv σ (hρ.cont n)
    · simp only [Det.map_poly]
      rw [hρ.level g h hh]
    · simp only [Det.map_poly]
      rw [← hρ.polarised g, show M.S.cK g = g' from Subtype.ext (by simp [hg'])]
    · simp only [Det.map_poly]
      rw [hρ.frob v hR hv hd g hg, hH v (fun h => h.elim hv.1 hR)]
  have hwR : w ∉ M.S.pR := fun h => h.elim hwp fun hR => (M.S.R_deep w hR).1 hwfix
  let ι : M.Y.𝕋 →+* AlgebraicClosure (FractionRing M.Y.𝕋) := algebraMap _ _
  have hι : Function.Injective ι := by
    show Function.Injective (algebraMap M.Y.𝕋 (AlgebraicClosure (FractionRing M.Y.𝕋)))
    rw [IsScalarTower.algebraMap_eq M.Y.𝕋 (FractionRing M.Y.𝕋) (AlgebraicClosure (FractionRing M.Y.𝕋))]
    exact (algebraMap (FractionRing M.Y.𝕋) _).injective.comp (IsFractionRing.injective _ _)
  obtain ⟨α, β, h1, h2, h3⟩ := hfix x norms_le_uniformBound hDF (ρ.map σ.toRingHom) hρ' w ⟨hwfix, hwp⟩ φ hφ
    (AlgebraicClosure (FractionRing M.Y.𝕋)) (ι.comp σ.symm.toRingHom) (hι.comp σ.symm.injective)
  have hc : (ι.comp σ.symm.toRingHom).comp σ.toRingHom = ι := by ext t; simp
  refine ⟨α, β, ?_, ?_, h3⟩
  · rw [← h1, hH w hwR, Polynomial.map_map, hc]
  · rw [← h2, Det.map_poly, Polynomial.map_map, hc]

theorem n_TopFive_holds : ArtinGalois.ReciprocityTheoremAssembly.N_TopFive := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.N_TopFive
  intro hF hS h02 h111 hsk hext hco hfam hax henl hbc hw h1 h2 h3 h4 h5 h6 hout htop hrec hmout B Δ Bz hM hfive
    c hL G hDF M
  obtain ⟨hex, hre⟩ := hrec hF hS hext hco B Δ Bz hM
  exact hmout hF hS hco hfam B Δ Bz c G M hL hDF
    (htop hF hS h02 h111 hsk hext hco hfam hax henl hbc hw h1 h2 h3 h4 h5 h6 hout B (toReciprocityData Δ) hex hre hfive)

theorem n_R02_holds : ArtinGalois.ReciprocityTheoremAssembly.ReciprocityAssemblyFromLemmas := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.ReciprocityAssemblyFromLemmas
  intro hF hS hext hco henl hbc htop h13 ha3 ha4 hgw h133 h143 hth hsys hmc h6 h7 B Bz Δ hz1 hz2 hz3 hm hrec c
    hL G hDF M
  have hfit : Bz.Fits := M.base
  have hM : Models Δ Bz := ⟨hm, fun c G M => (hrec c G M).r01.hasRho⟩
  refine htop B Δ Bz hM ?_ c hL G hDF M
  intro D₀ 𝓦 r hlaw
  obtain ⟨θ, hθ⟩ := hth B (toReciprocityData Δ) Bz hfit hz2 D₀ 𝓦 r
  have meas : Meas 𝓦 := ⟨θ, hsys hF hS hext hco henl hbc B Δ Bz hfit hz1 hz2 hz3 D₀ 𝓦 r hlaw θ hθ,
    hmc hF hS hext hco henl hbc B Δ Bz hfit hz1 hz2 hz3 D₀ 𝓦 r hlaw θ hθ hm hrec,
    fun {i' i} => h6 hF hS hext hco henl hbc B Δ Bz hfit hz1 hz2 hz3 D₀ 𝓦 r hlaw θ hθ i' i,
    h7 hF hS hext hco henl hbc B Δ Bz hfit hz1 hz2 hz3 D₀ 𝓦 r hlaw θ hθ⟩
  exact ⟨h133 h13 ha3 hgw B.p 𝓦 hlaw meas, fun 𝔰 => h143 h13 ha4 B.p 𝓦 hlaw 𝔰 meas⟩

end ArtinGalois.ReciprocityTheoremAssembly
