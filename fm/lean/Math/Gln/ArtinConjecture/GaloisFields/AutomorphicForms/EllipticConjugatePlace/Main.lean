import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EllipticConjugatePlace.RightTranslates
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EllipticConjugatePlace.LocalEigenvectors
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TraceCongruence
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Matrix
noncomputable section

theorem ArtinGalois.GL.f_conj_holds : ArtinGalois.GL.F_conj := by
  unfold ArtinGalois.GL.F_conj ArtinGalois.GL.EllConj
  intro hTC _ k _ _ f e w w' hPol hopen hconj hEll
  obtain ⟨he2, ϖ, ψ₀, β, φ', hϖ, hψ₀, hirr, hspan, hne, heig⟩ := hEll
  have he1 : 0 < e - 1 := by omega
  have hsph : ArtinGalois.Aut.Sph f.φ := hPol.1
  have hφ'sp : φ' ∈ ArtinGalois.Aut.SatakeSpan f.φ := ArtinGaloisProofs.EllipticFormTranslates.mem_space_of_inSpan hsph f.cusp hspan
  obtain ⟨eT, hE⟩ := RamanujanSelberg.exists_adelicModelComparison k f.n
  obtain ⟨πT, _, hR⟩ := (hTC k f.n eT f.pos hE).1 f.φ f.cusp hsph
  have hc' : RamanujanSelberg.IsCuspForm φ' := ArtinGaloisProofs.B3span.isCuspForm_of_mem_spanOfForm eT hE πT hR hφ'sp hne
  obtain ⟨π', _, hL'⟩ := RamanujanSelberg.down k ⟨f.n, f.pos, φ', hc'⟩
  obtain ⟨π₁, _, hL₁⟩ := RamanujanSelberg.down k f
  obtain ⟨π, ⟨_, _, hcd⟩, -, hπs, -⟩ := AutomorphyLifting.AdequacyTraceCongruence.model f hPol.2.1 hPol.2.2
  have hsatπ' : ∀ v a, RamanujanSelberg.Sat v φ' a → RamanujanSelberg.satR π' v = a := fun v a h =>
    ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k f.n φ' π' v hL').1 a h).2
  have hsatπ₁ : ∀ v a, RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.satR π₁ v = a := fun v a h =>
    ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k f.n f.φ π₁ v hL₁).1 a h).2
  have hsatπ : ∀ v a, RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.satR π v = a := fun v a h => (hπs v a h).2
  have hae' : ∀ᶠ v in cofinite, RamanujanSelberg.satR π' v = RamanujanSelberg.satR π v := by
    filter_upwards [hsph, ArtinGaloisProofs.B3span.eventually_satake_of_mem_spanOfForm hφ'sp] with v ⟨a, ha⟩ hv
    rw [hsatπ' v a (hv a ha), hsatπ v a ha]
  have hae₁ : ∀ᶠ v in cofinite, RamanujanSelberg.satR π v = RamanujanSelberg.satR π₁ v := by
    filter_upwards [hsph] with v ⟨a, ha⟩
    rw [hsatπ v a ha, hsatπ₁ v a ha]
  have hop' : IsOpen {x | ∀ g, φ' (g * RamanujanSelberg.finitePlaceEmbedding w x) = φ' g} :=
    ArtinGaloisProofs.EllipticFormTranslates.stab_open hϖ he2 (fun X g hg x => heig X g hg x)
  obtain ⟨y, hy0, hyA⟩ := hL'.1 w hop'
  obtain ⟨E1, hE1⟩ := (RamanujanSelberg.strongMultiplicityOneSatake_holds k f.n π' π f.pos hae' w).1
  have hy₁ : ∀ (g : GL (Fin f.n) (w.adicCompletion k)) X, ArtinGaloisProofs.EllipticFormTranslates.IsCongruenceElement ϖ (e - 1) g X →
      (π.loc w).π g (E1 y) = ψ₀ (Matrix.trace (β * X.map (IsLocalRing.residue _))) • E1 y := by
    intro g X hX
    rw [← hE1, ArtinGaloisProofs.EllipticFormTranslates.eig_of_ann hyA (heig X g hX), map_smul]
  set c : k ≃+* k := (IsCMField.complexConj k).toRingEquiv with hc
  have hex := ((LocalCoefficients.conj k k c f.n).2 π).exists
  have hIC : AutomorphicRepresentationsGL.IsConj c (π.cj c) π := by
    rw [AutomorphicRepresentationsGL.Cusp.cj, dif_pos hex]; exact hex.choose_spec
  have hpl : ∀ a : 𝓞 k, a ∈ w'.asIdeal ↔ RingOfIntegers.mapRingHom c.toRingHom a ∈ w.asIdeal := by
    intro a
    refine (hconj (RingOfIntegers.mapRingHom c.toRingHom a) a ?_).symm
    show (a : k) = IsCMField.complexConj k (c (a : k))
    simp [hc]
  obtain ⟨cl, hI, -, hLc⟩ := LocalCoefficients.locConj k k c f.n (π.cj c) π w' w hIC hpl
  rw [hcd] at hLc
  let ρd : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin f.n) w') := ⟨(π.loc w').Y, (π.loc w').π.comp SymplecticTransfer.starGLHom⟩
  have hd : π.dual.IsLoc w' ρd := (LocalCoefficients.locF_holds k f.n π w').2.2.2.2.2.2.1 ρd ⟨LinearEquiv.refl ℂ _, fun g y => rfl⟩
  obtain ⟨F1, hF1⟩ := (LocalCoefficients.locF_holds k f.n π.dual w').2.2.1 _ hLc
  obtain ⟨F2, hF2⟩ := (LocalCoefficients.locF_holds k f.n π.dual w').2.2.1 _ hd
  set y₂ : (π.loc w').Y := F2.symm (F1 (E1 y)) with hy₂def
  have hy₂ : ∀ (g : GL (Fin f.n) (w'.adicCompletion k)) X,
      ArtinGaloisProofs.EllipticFormTranslates.IsCongruenceElement ϖ (e - 1) (Matrix.GeneralLinearGroup.map cl.toRingHom g) X →
      (π.loc w').π (SymplecticTransfer.starGL g) y₂ = ψ₀ (Matrix.trace (β * X.map (IsLocalRing.residue _))) • y₂ := by
    intro g X hX
    apply F2.injective
    have a1 := hF2 g y₂
    have a2 := hF1 g (E1 y)
    have a3 := hy₁ _ X hX
    simp only [hy₂def, LinearEquiv.apply_symm_apply] at a1 ⊢
    rw [map_smul, LinearEquiv.apply_symm_apply]
    refine a1.trans ?_
    rw [← a2]
    exact (congrArg F1 a3).trans (map_smul F1 _ _)
  set ϖ' : (w'.adicCompletion k)ˣ := Units.map cl.symm.toRingHom.toMonoidHom ϖ with hϖ'def
  have hϖ' : RamanujanSelberg.Unif w' ϖ' := ArtinGaloisProofs.EllipticFormTranslates.unif_symm cl hI hϖ
  have hcl : cl ϖ'.val = ϖ.val := cl.apply_symm_apply _
  set ψ₁ := ArtinGaloisProofs.EllipticFormTranslates.negTransportAddChar (ArtinGaloisProofs.EllipticFormTranslates.rc cl hI) ψ₀
  set β₁ := ArtinGaloisProofs.EllipticFormTranslates.reverseTransposeTransport (ArtinGaloisProofs.EllipticFormTranslates.rc cl hI) β
  have hy₂' : ∀ h ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w' (Fin f.n) (e - 1), (π.loc w').π h y₂ = ArtinGaloisProofs.EllipticFormTranslates.chi ϖ' (e - 1) ψ₁ β₁ h • y₂ := by
    intro h hh
    obtain ⟨X', hX'⟩ := (ArtinGaloisProofs.EllipticFormTranslates.mem_principalCongruenceSubgroupGL_iff₂ hϖ' he1 h).1 hh
    obtain ⟨Z, hZ, hZr⟩ := ArtinGaloisProofs.EllipticFormTranslates.isCongruenceElement_starGL hϖ' he1 hX'
    have hXc := ArtinGaloisProofs.EllipticFormTranslates.isCongruenceElement_map cl hI hcl hZ
    have := hy₂ (SymplecticTransfer.starGL h) _ hXc
    rw [SymplecticTransfer.starGL_starGL] at this
    have hr : (Z.map (ArtinGaloisProofs.EllipticFormTranslates.clO cl hI)).map (IsLocalRing.residue _) =
        (Z.map (IsLocalRing.residue _)).map (ArtinGaloisProofs.EllipticFormTranslates.rc cl hI) := by
      refine Matrix.ext fun i j => ?_
      exact ArtinGaloisProofs.EllipticFormTranslates.rc_res cl hI (Z i j)
    rw [hr, hZr, ArtinGaloisProofs.EllipticFormTranslates.chr_eq] at this
    rw [this, ArtinGaloisProofs.EllipticFormTranslates.chi_eq hX']
  obtain ⟨G, hG⟩ := (RamanujanSelberg.strongMultiplicityOneSatake_holds k f.n π π₁ f.pos hae₁ w').1
  have hy0' : G y₂ ≠ 0 := by
    simp only [hy₂def, ne_eq, LinearEquiv.map_eq_zero_iff]
    exact hy0
  have hy₃ : ∀ h ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w' (Fin f.n) (e - 1),
      (π₁.loc w').π h (G y₂) = ArtinGaloisProofs.EllipticFormTranslates.chi ϖ' (e - 1) ψ₁ β₁ h • G y₂ := by
    intro h hh
    rw [← hG, hy₂' h hh, map_smul]
  obtain ⟨y₀, hy₀, hA₀⟩ := hL₁.1 w' hopen
  obtain ⟨φ'', hsp, hne'', heig''⟩ := ArtinGaloisProofs.B3span.lift (φ := f.φ) hopen (RamanujanSelberg.satakeLocalComponentProperties_holds k f.n π₁ w').1 hy₀ hA₀
    (SymplecticTransfer.PrincipalCongruenceSubgroupGL w' (Fin f.n) (e - 1)) (SymplecticTransfer.principalCongruenceSubgroupGL_compact _) (ArtinGaloisProofs.EllipticFormTranslates.chi ϖ' (e - 1) ψ₁ β₁) hy0' hy₃
  refine ⟨he2, ϖ', ψ₁, β₁, φ'', hϖ', ArtinGaloisProofs.EllipticFormTranslates.negTransportAddChar_ne_one _ hψ₀, ArtinGaloisProofs.EllipticFormTranslates.irreducible_charpoly_reverseTransposeTransport _ hirr, hsp, hne'',
    fun X g hg x => ?_⟩
  have hgK : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w' (Fin f.n) (e - 1) := (ArtinGaloisProofs.EllipticFormTranslates.mem_principalCongruenceSubgroupGL_iff₂ hϖ' he1 g).2 ⟨X, hg⟩
  rw [heig'' g hgK x, ArtinGaloisProofs.EllipticFormTranslates.chi_eq hg]
