import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FamilyReciprocity.GroundField
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FamilyReciprocity.RepresentationTransport
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FamilyReciprocity.SplitPlaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FamilyReciprocity.OnAxis
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ReciprocityGaloisIdentification
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef F0 Off)
open ArtinSoluble.Main

variable {B : Base} {Δ : Data B} {Bz : Z.Base B.p}

theorem setEx (hF : FIn) (hC : K_coord) (hM : Models Δ Bz) : SetEx (toReciprocityData Δ) := by
  intro D A hA
  obtain ⟨c, hc, -⟩ := (hC hF B).2.2.2 (toReciprocityData Δ) ⟨⊥, inferInstance⟩ ∅
  have hD := hA.1
  have ⟨_, _, _, _, _, s0, ns, neat, _⟩ := hD
  obtain ⟨φ, hφ, -⟩ := hF.axisCharacterTheorem₂ B D A 1 ns neat s0 .one
  have seed : ArtinGalois.Fam.Seed A c φ := ⟨⟨ns, neat⟩, s0, hc D A hA, hφ⟩
  obtain ⟨𝔊, h𝔊⟩ := hF.up.ex B D c seed.1
  obtain ⟨⟨f⟩, ha⟩ := (hF.familyAxis B D A c φ seed).2 𝔊 h𝔊
  let G : Ground Δ c := ⟨D, hA.1, A, hA.2.1, hA.2.2, 𝔊, φ, seed, f, (ha f).2.1.some⟩
  obtain ⟨M⟩ := hM.1 c G
  exact ⟨M.S, fitsOf M.fits⟩

theorem ex (hext : K_ext) (hM : Models Δ Bz) (x : Pt (toReciprocityData Δ)) :
    ∃ ρ, DeterminantProperties x.X ρ ∧ OnAxis x.l x.a ρ := by
  obtain ⟨M⟩ := hM.1 x.c (ground x)
  have hR := hM.2 x.c (ground x) M
  have hs := same hext x M
  obtain ⟨ρM, hρ, hu⟩ := hR.existsUnique
  refine ⟨tr hs (φM x M) ρM, ⟨isRho_tr hs _ (hH x M hs) hρ, uniq_tr hs _ (hH x M hs) hu,
    fun 𝔭 _ h => rep_tr hs _ (hR.e ρM hρ) 𝔭 h⟩, onAxis x M hs ρM (hR.a ρM hρ)⟩

theorem bc (hext : K_ext) (hM : Models Δ Bz) (x x' : Pt (toReciprocityData Δ)) (f : x'.𝓕.TT →+* x.𝓕.TT)
    (hE : Ext x.S x'.S) (hf : IsLocalHom f)
    (hHT : ∀ w' w, Off x'.D w' → Off x.D w → (∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.LiesOverWithResidueDegree (w' n) (w n) 1) →
      (x'.𝓕.FamilyHeckePolynomial w').map f = x.𝓕.FamilyHeckePolynomial w)
    (ρ : Det x.S.GK (ZMod B.p) x.X.T) (ρ' : Det x'.S.GK (ZMod B.p) x'.X.T) (h : IsRho x.X ρ) (h' : IsRho x'.X ρ')
    (g' : x'.S.GK) (g : x.S.GK) (hgg : (g : 𝔾 B.p) = g') :
    (ρ'.poly g').map (f.comp x'.l.eT.toRingHom) = (ρ.poly g).map x.l.eT.toRingHom := by
  obtain ⟨M⟩ := hM.1 x.c (ground x)
  obtain ⟨M'⟩ := hM.1 x'.c (ground x')
  have hR := hM.2 x.c (ground x) M
  have hR' := hM.2 x'.c (ground x') M'
  have hs := same hext x M
  have hs' := same hext x' M'
  obtain ⟨ρM, hρ, hu⟩ := hR.existsUnique
  obtain ⟨ρM', hρ', hu'⟩ := hR'.existsUnique
  obtain rfl := uniq_tr hs _ (hH x M hs) hu ρ h
  obtain rfl := uniq_tr hs' _ (hH x' M' hs') hu' ρ' h'
  have hKK : x'.S.K ≤ x.S.K := by rw [hE.K]; exact inf_le_left
  have hle : M'.S.K ≤ M.S.K := by rw [← hs.K, ← hs'.K]; exact hKK
  have hc : M'.S.c * M.S.c⁻¹ ∈ M.S.K := by
    rw [← hs.K]
    have hk1 : x'.S.c⁻¹ * M'.S.c ∈ x.S.K := hKK hs'.c
    have e : M'.S.c * M.S.c⁻¹ = x.S.c * ((x.S.c⁻¹ * x'.S.c) * (x'.S.c⁻¹ * M'.S.c) * (x.S.c⁻¹ * M.S.c)⁻¹) * x.S.c⁻¹ := by
      group
    rw [e]
    exact x.S.conj_mem_K x.S.c_mem_F (mul_mem (mul_mem hE.c hk1) (inv_mem hs.c))
  have hbc : M.Y.IsBaseChange M'.Y (M.e.symm.toRingHom.comp (f.comp M'.e.toRingHom)) := by
    refine ⟨hle, hc, fun g _ => by rw [← hs'.ω, ← hs.ω, hE.ω], fun g hg => ?_, ?_, hEq hext x x' M M' f hE hHT⟩
    · have hgx' : g ∈ x'.S.K := (hs'.mem_K g).2 hg
      have hF' : g ∈ x'.S.F := x'.S.K_le_F hgx'
      have hF : g ∈ x.S.F := x.S.K_le_F (hKK hgx')
      have hMF' : g ∈ M'.S.F := (M'.fits.F g).2 ((x'.fits.F g).1 hF')
      have hMF : g ∈ M.S.F := (M.fits.F g).2 ((x.fits.F g).1 hF)
      rw [M'.fits.rot g hMF', M.fits.rot g hMF, ← x'.fits.rot g hF', ← x.fits.rot g hF, hE.rot g hF']
    · refine ⟨fun a ha => ?_⟩
      have h1 : IsUnit (f (M'.e a)) := by simpa using ha.map M.e.toRingHom
      have h2 := hf.map_nonunit _ h1
      simpa using h2.map M'.e.symm.toRingHom
  have key := congrArg (fun d => d.poly (hs'.eG g')) ((hR.a ρM hρ).baseChange M'.S M'.Y _ hbc ρM' hρ')
  have e3 : Subgroup.inclusion hbc.le (hs'.eG g') = hs.eG g := Subtype.ext hgg.symm
  simp only [Det.map_poly, Det.comp_poly] at key
  rw [e3] at key
  rw [tr_poly, tr_poly, Polynomial.map_map, Polynomial.map_map, ← key, Polynomial.map_map]
  congr 1
  ext a
  simp [φM]

end ArtinGaloisProofs.ReciprocityGaloisIdentification
