import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.CentralCharacterValues
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
noncomputable section
namespace ArtinGaloisProofs.F8B_hk2
open ArtinGalois.Fam.F8B_hk2 ArtinGalois.Aut
open LocalCorrespondence (lf)

theorem centralCharacter_of_mem_formSpace (hS : ArtinGalois.Fam.NonzeroMembersCuspidalSameSpace) {K : DworkFamily.St.Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (hn : 0 < n)
    (hφ : ArtinGalois.Fam.IsAlmostSphericalCuspForm φ) {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hc : Cen φ c) : ∀ ψ ∈ SatakeSpan φ, Cen ψ c := by
  intro ψ hψ z
  by_cases h0 : ψ = 0
  · subst h0; intro g; simp
  have hφs : φ ∈ SatakeSpan φ := self_mem_formSpace hφ.2 hφ.1
  obtain ⟨a, ha⟩ := ((hS K n φ hn hφ ψ hψ h0).1).1.cen z
  have hφ0 : φ ≠ 0 := hφ.1.ne
  obtain ⟨g1, hg1⟩ := ne_at h0
  have hcz : ∀ g, φ (RamanujanSelberg.blockScalarDiagonal n z * g) = (c z : ℂ) * φ g := hc z
  suffices e : a = c z by intro g; rw [ha, e]
  by_cases hs : φ + ψ = 0
  · have hψ' : ψ = -φ := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hs
    have h1 := ha g1
    rw [hψ'] at h1 hg1
    simp only [Pi.neg_apply, hcz, mul_neg, neg_inj] at h1 hg1
    have hg1' : φ g1 ≠ 0 := neg_ne_zero.1 hg1
    exact (mul_right_cancel₀ hg1' h1.symm)
  obtain ⟨b, hb⟩ := ((hS K n φ hn hφ (φ + ψ) (Submodule.add_mem _ hφs hψ) hs).1).1.cen z
  have key : ∀ g, ((c z : ℂ) - b) * φ g = (b - a) * ψ g := fun g => by
    have := hb g
    simp only [Pi.add_apply, hcz, ha] at this
    linear_combination this
  by_contra hne
  by_cases hba : b = a
  · subst hba
    obtain ⟨g, hg⟩ := ne_at hφ0
    have := key g
    rw [sub_self, zero_mul] at this
    exact hne (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hg)).symm
  · have hba' : b - a ≠ 0 := sub_ne_zero.2 hba
    have hψv : ∀ g, ψ g = ((c z : ℂ) - b) / (b - a) * φ g := fun g => by
      rw [div_mul_eq_mul_div, key g, mul_div_cancel_left₀ _ hba']
    have h1 := ha g1
    rw [hψv, hψv, hcz] at h1
    have h2 : (c z : ℂ) * ψ g1 = a * ψ g1 := by rw [hψv]; linear_combination h1
    exact hne (mul_right_cancel₀ hg1 h2).symm

section sat
variable {K : Type} [Field K] [NumberField K]

theorem gl_one_mul_comm₄ {A : Type} [CommRing A] (s t : GL (Fin 1) A) : s * t = t * s := by
  rw [ArtinGaloisProofs.HeckeCharacterOfForm.gl1 s, ArtinGaloisProofs.HeckeCharacterOfForm.gl1 t, ← ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_mul₄, ← ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_mul₄, mul_comm]

theorem det_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (k : GL (Fin 1) A) :
    GeneralLinearGroup.det (GeneralLinearGroup.map f k) = Units.map f.toMonoidHom (GeneralLinearGroup.det k) :=
  Units.ext (by simp)

theorem characterForm_mul_localEmbedding {c : (RamanujanSelberg.Ad K)ˣ →* Circle} {w : RamanujanSelberg.Pl K}
    (hu : ∀ u : (w.adicCompletionIntegers K)ˣ, c (uF w (Units.map (w.adicCompletionIntegers K).subtype.toMonoidHom u)) = 1)
    (k : GL (Fin 1) (w.adicCompletion K)) (hk : k ∈ RamanujanSelberg.KO w 1) (g : RamanujanSelberg.G K 1) :
    toG c (g * RamanujanSelberg.finitePlaceEmbedding w k) = toG c g := by
  obtain ⟨k0, rfl⟩ := hk
  rw [characterForm_mul]
  have : toG c (RamanujanSelberg.finitePlaceEmbedding w (GeneralLinearGroup.map (w.adicCompletionIntegers K).subtype k0)) = 1 := by
    simp only [toG, det_jFin]
    rw [det_map]
    have := hu (GeneralLinearGroup.det k0)
    rw [this]; rfl
  rw [this, mul_one]

theorem satake_characterForm {c : (RamanujanSelberg.Ad K)ˣ →* Circle} {w : RamanujanSelberg.Pl K} (α : ℂ)
    (hu : ∀ u : (w.adicCompletionIntegers K)ˣ, c (uF w (Units.map (w.adicCompletionIntegers K).subtype.toMonoidHom u)) = 1)
    (hp : ∀ ϖ, RamanujanSelberg.Unif w ϖ → (c (uF w ϖ) : ℂ) = α) : RamanujanSelberg.Sat w (toG c) {α} := by
  refine ⟨by simp, fun k hk g => characterForm_mul_localEmbedding hu k hk g, fun ϖ hϖ i hi g => ?_⟩
  rw [ArtinGaloisProofs.HeckeCharacterOfForm.hecke_cen w _ (fun k => gl_one_mul_comm₄ _ _) _ (fun k hk g => characterForm_mul_localEmbedding hu k hk g) g]
  interval_cases i
  · simp [ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_zero, Multiset.esymm]
  · rw [characterForm_mul]
    simp only [toG, det_jFin, ArtinGaloisProofs.HeckeCharacterOfForm.det_diagonalUnit_fin_one]
    rw [hp ϖ hϖ]
    simp [Multiset.esymm, Multiset.powersetCard_one, mul_comm]

end sat
theorem satakeAt_characterForm_prod {K : DworkFamily.St.Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hk : IsUnitaryHeckeCharacter₆ c)
    (hcs : ∀ ψ ∈ SatakeSpan φ, Cen ψ c) {w : RamanujanSelberg.Pl K} {a : Multiset ℂ} (h : ArtinGalois.Fam.SatAt w φ a) :
    ArtinGalois.Fam.SatAt w (toG c) {a.prod} := by
  obtain ⟨ψ, hψ, hne, hs⟩ := h
  have hc := hcs ψ hψ
  refine ⟨toG c, self_mem_formSpace (spherical_characterForm hk) (isCuspForm_characterForm hk), (isCuspForm_characterForm hk).ne, satake_characterForm _ ?_ ?_⟩
  · exact fun u => cen_unit hc hne w hs.2.1 u
  · exact fun ϖ hϖ => cen_unif hc hne hs ϖ hϖ
end ArtinGaloisProofs.F8B_hk2
