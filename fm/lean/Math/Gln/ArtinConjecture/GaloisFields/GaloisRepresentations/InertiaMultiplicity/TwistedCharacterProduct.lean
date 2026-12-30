import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.CharacterBaseChange
set_option autoImplicit false
open scoped Classical Pointwise
open Matrix NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.e_e53
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.Par ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.Aut ArtinGalois.E ArtinGalois.BaseChangeIntermediate
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] {r : LocalCorrespondence.Rec}

theorem mulChar (hm : Main) (ho : Ops) (hB : ArtinGalois.BaseChangeIntermediate.Base) (hL : ∃ a ε, LocalCorrespondence.IsLocalLanglandsData a ε r) {f g : RamanujanSelberg.Form M} (hf : Sph f.φ)
    (hg : Sph g.φ) (hg1 : g.n = 1) {cf cg : Fam M} (hcf : OfForm r f cf) (hcg : OfForm r g cg) :
    ∃ (h : RamanujanSelberg.Form M) (η : Fam M), Sph h.φ ∧ h.n = f.n ∧ EqAtAlmostAllPlaces (cuspFormDatum h) (cuspFormDatum f * cuspFormDatum g) ∧ IsTensorFamily₃ cf cg η ∧ OfForm r h η := by
  obtain ⟨h, hh, hn, hd⟩ := (hB.tw M).1 f g hf hg hg1
  obtain ⟨a, ε, hl⟩ := hL
  obtain ⟨η, hη⟩ := ((ho.1 a ε r hl M M).1 cf cg).1
  exact ⟨h, η, hh, hn, hd, hη, (hm.compTw a ε r hl M f h cf η hcf hh).2 g cg hg1 hcg hη hd⟩

variable [Algebra K M] (hm : Main) (hB : ArtinGalois.BaseChangeIntermediate.Base) (ho : Ops) (hL : ∃ a ε, LocalCorrespondence.IsLocalLanglandsData a ε r)
include hm hB ho hL

theorem neDeg0 {χ : RamanujanSelberg.Form K} (hχ : Sph χ.φ) (hn : χ.n = 1) {c : Fam K} (hc : OfForm r χ c) {Sg : Finset ℕ}
    (had : ∀ (g : M ≃ₐ[ℚ] M) (ξ : RamanujanSelberg.Form M), (∃ x : K, g (algebraMap K M x) ≠ algebraMap K M x) → ξ.n = 1 → Sph ξ.φ →
      ConjTw g (res M (cuspFormDatum χ)) (res M (cuspFormDatum χ) * cuspFormDatum ξ) → ∀ l ∈ Sg, ∀ w : RamanujanSelberg.Pl M, (l : 𝓞 M) ∈ w.asIdeal → ¬ Unr w ξ.φ)
    (g : M ≃ₐ[ℚ] M) (s : K →+* M) (hs : ∀ x, g (s x) = algebraMap K M x) (hne : s ≠ algebraMap K M)
    {cs cM : Fam M} (hcs : letI := s.toAlgebra; Res c cs) (hcM : Res c cM)
    {l : ℕ} (hl : l ∈ Sg) {w : RamanujanSelberg.Pl M} (hw : (l : 𝓞 M) ∈ w.asIdeal) :
    ∃ w₀, deg w₀ = 0 ∧ chr (cs.fin w) w₀ ≠ chr (cM.fin w) w₀ := by
  obtain ⟨χM, hχM, hM1, hMd, hMo⟩ := exists_baseChange_character hm hB ho hL hχ hn hc hcM
  obtain ⟨χs, hχs, hs1, hsd, hso⟩ : ∃ χs : RamanujanSelberg.Form M, Sph χs.φ ∧ χs.n = 1 ∧
      EqAtAlmostAllPlaces (cuspFormDatum χs) (letI := s.toAlgebra; res M (cuspFormDatum χ)) ∧ OfForm r χs cs := by
    letI := s.toAlgebra
    exact exists_baseChange_character hm hB ho hL hχ hn hc hcs
  obtain ⟨χd, ĉ, hd, hd1, hdu, hdo, hinv⟩ := dualPair hm ho hL hB.tw hχM hM1 hMo
  obtain ⟨ξ, η, hξ, hξ1, hξd, hη, hξo⟩ := mulChar hm ho hB hL hχs hd hd1 hso hdo
  have hmv : ∃ x : K, g (algebraMap K M x) ≠ algebraMap K M x := by
    by_contra hcn
    push_neg at hcn
    exact hne (RingHom.ext fun x => g.injective ((hs x).trans (hcn x).symm))
  have hct : ConjTw g (res M (cuspFormDatum χ)) (res M (cuspFormDatum χ) * cuspFormDatum ξ) := by
    show ∀ᶠ w : RamanujanSelberg.Pl M in cofinite, _
    filter_upwards [hsd, hMd, hinv, hξd] with u h1 h2 h3 h4 u' hu m hm'
    rw [resConj g s hs _ u u' hu, Pi.mul_apply, Pi.mul_apply, h4 m hm', Pi.mul_apply, Pi.mul_apply, ← h2 m hm', ← h1 m hm',
      mul_left_comm]
    have h5 := h3 m hm'
    simp only [Pi.mul_apply, Pi.one_apply] at h5
    rw [h5, mul_one]
  obtain ⟨a, ε, hl'⟩ := hL
  have hun : ¬ (η.fin w).Unr := fun hu =>
    had g ξ hmv (hξ1.trans hs1) hξ hct l hl w hw (((hB.nearPar a ε r hl' M) ξ η hξo).2.2.1 w |>.1 hu)
  have hηn : η.n = 1 := (formDat hm ho ⟨a, ε, hl'⟩ hξ hξo).1.symm.trans (hξ1.trans hs1)
  have hcM1 : cM.n = 1 := (formDat hm ho ⟨a, ε, hl'⟩ hχM hMo).1.symm.trans hM1
  have hcs1 : cs.n = 1 := (formDat hm ho ⟨a, ε, hl'⟩ hχs hso).1.symm.trans hs1
  obtain ⟨hĉ1, hĉ⟩ := famDual hcM1 hdu
  obtain ⟨w₀, h0, h1⟩ := notUnr hm.llc.2.1 hηn hun
  refine ⟨w₀, h0, fun he => h1 (Units.ext ?_)⟩
  rw [chrTr hηn, family_tr_eq_chr_mul_of_ten hĉ1 hη w w₀, hĉ, ← chrTr hcs1, he]
  simp

end ArtinGaloisProofs.e_e53
