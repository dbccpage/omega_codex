import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MackeyFormula.IndexBijection
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MackeyFormulaFamilies
open ArtinGalois.Par ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

section fin
variable {F K₁ K₂ : Type} [Field F] [NumberField F] [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
  [Algebra F K₁] [Algebra F K₂]

theorem fin_part (hS : LocalCorrespondence.LocalDataNonempty) (hI : ArtinGalois.InducedFamilyCharacter.IndTr) (d : Dec F K₁ K₂) (φ₁ : Fam K₁) (φ : Fam F) (ψ : Fam K₂)
    (θ : Fin d.r → Fam K₂) (h1 : Ind φ₁ φ) (h2 : Res φ ψ) (ρ : ∀ i, @Fam (d.M i) _ (d.nf i))
    (h3 : ∀ i, letI := d.nf i; letI := d.a₁ i; letI := d.a₂ i; Res φ₁ (ρ i) ∧ Ind (ρ i) (θ i))
    (w : RamanujanSelberg.Pl K₂) : (ψ.fin w).tr = ∑ i, ((θ i).fin w).tr := by
  funext g
  rw [Finset.sum_apply]
  obtain ⟨e₂, he₂⟩ := hS.2.2 F K₂ w
  obtain ⟨g₀, hg₀, -⟩ := hS.2.1 _ _ e₂ g
  obtain ⟨hn, hres, -⟩ := h2
  rw [tr_res (hres w e₂ he₂) hg₀, tr_cast]
  obtain ⟨T, hT, hTd⟩ := (hI F K₁ (w.under (𝓞 F))).2 φ₁ φ g₀ h1
  rw [hT]
  have hi : ∀ i, ∃ T' : (d.M i →+* (lf w).Kb) → ℂ,
      (letI := d.nf i; letI := d.a₂ i; ((θ i).fin w).tr g =
        ∑ᶠ τ ∈ {τ : d.M i →+* (lf w).Kb | ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver w τ ∧ ∀ y, g.1.1 (τ y) = τ y}, T' τ) ∧
      (letI := d.nf i; letI := d.a₂ i; ∀ (τ : d.M i →+* (lf w).Kb) (t : RamanujanSelberg.Pl (d.M i)) (e' : LocalCorrespondence.Ext (lf w) (lf t)) g',
        ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver w τ → ArtinGalois.InducedFamilyCharacter.Def τ e' → e'.Im g' g → T' τ = ((ρ i).fin t).tr g') := fun i => by
    letI := d.nf i; letI := d.a₁ i; letI := d.a₂ i
    exact (hI K₂ (d.M i) w).2 (ρ i) (θ i) g (h3 i).2
  choose T' hT' hT'd using hi
  simp_rw [hT']
  haveI : ∀ i, Fintype (d.M i →+* (lf w).Kb) := fun i => by letI := d.nf i; infer_instance
  let σ₂ : K₂ →+* (lf w).Kb := (algebraMap (lf w).K (lf w).Kb).comp (algebraMap K₂ (lf w).K)
  have hg₀' : ∀ z, g₀.1.1 (e₂.b.symm z) = e₂.b.symm (g.1.1 z) := fun z => by
    apply e₂.b.injective
    rw [hg₀, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  refine sum_match _ (fun i τ => letI := d.nf i; letI := d.a₂ i; ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver w τ ∧ ∀ y, g.1.1 (τ y) = τ y) T T'
    (fun i τ => letI := d.a₁ i; (e₂.b.symm.toRingHom).comp (τ.comp (algebraMap K₁ (d.M i)))) ?_ ?_ ?_
  · intro i τ hτ
    letI := d.nf i; letI := d.a₁ i; letI := d.a₂ i
    obtain ⟨hτO, hτf⟩ := hτ
    have hO : ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver (w.under (𝓞 F)) ((e₂.b.symm.toRingHom).comp (τ.comp (algebraMap K₁ (d.M i)))) := by
      intro a
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [d.comm i a, hτO (algebraMap F K₂ a), ← he₂ a, ← e₂.comm, RingEquiv.symm_apply_apply]
    refine ⟨⟨hO, fun y => ?_⟩, ?_⟩
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [hg₀', hτf]
    · obtain ⟨t, e', ht, he'O, he'D, hfix⟩ := (hI K₂ (d.M i) w).1 τ hτO
      obtain ⟨g'', hg''⟩ := (hfix g).1 hτf
      rw [hT'd i τ t e' g'' hτO he'D hg'']
      obtain ⟨e₃, he₃⟩ := hS.2.2 K₁ (d.M i) t
      obtain ⟨g''', hg''', -⟩ := hS.2.1 _ _ e₃ g''
      obtain ⟨hn', hres', -⟩ := (h3 i).1
      rw [tr_res (hres' t e₃ he₃) hg''', tr_cast]
      have hu : (t.under (𝓞 K₁)).under (𝓞 F) = w.under (𝓞 F) := by rw [under_tower (d.comm i) t, ht]
      obtain ⟨e₄, he₄⟩ : ∃ e : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf (t.under (𝓞 K₁))), e.Over := by
        rw [← hu]; exact hS.2.2 F K₁ _
      obtain ⟨e, he⟩ := mk_ext e₂ e' e₃ e₄ (agree (e'.f.comp e₂.f) (e₃.f.comp e₄.f) (e'.cont.comp e₂.cont)
        (e₃.cont.comp e₄.cont) fun a => by
          simp only [RingHom.comp_apply]
          rw [he₂ a, he'O, he₄ a, he₃, d.comm i a])
      refine (hTd _ _ e g''' hO ?_ ?_).symm
      · intro y
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
        rw [he, RingEquiv.apply_symm_apply, he'D, ← he₃, ← e₃.comm, RingEquiv.symm_apply_apply]
      · intro z
        rw [he, he, hg₀ z, hg'' (e₂.b z)]
        apply e₃.b.injective
        rw [RingEquiv.apply_symm_apply, hg''', RingEquiv.apply_symm_apply]
  · intro i j τ τ' hτ hτ' he
    let σ₁ : K₁ →+* (lf w).Kb := letI := d.a₁ i; τ.comp (algebraMap K₁ (d.M i))
    have hcompat : σ₁.comp (algebraMap F K₁) = σ₂.comp (algebraMap F K₂) := by
      letI := d.nf i; letI := d.a₁ i; letI := d.a₂ i
      ext a
      simp only [σ₁, σ₂, RingHom.comp_apply]
      rw [d.comm i a]
      exact hτ.1 _
    have h1' : (letI := d.a₁ j; τ'.comp (algebraMap K₁ (d.M j))) = σ₁ := by
      ext y
      have := RingHom.congr_fun he y
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at this
      exact (e₂.b.symm.injective this).symm
    exact (d.univ _ σ₁ σ₂ hcompat).unique ⟨rfl, by ext b; exact hτ.1 b⟩ ⟨h1', by ext b; exact hτ'.1 b⟩
  · intro σ hσ
    obtain ⟨hσO, hσf⟩ := hσ
    let σ₁ : K₁ →+* (lf w).Kb := (e₂.b.toRingHom).comp σ
    have hcompat : σ₁.comp (algebraMap F K₁) = σ₂.comp (algebraMap F K₂) := by
      ext a
      simp only [σ₁, σ₂, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [hσO a, e₂.comm, he₂ a]
    obtain ⟨⟨i, τ⟩, ⟨h₁, h₂⟩, huniq⟩ := d.univ _ σ₁ σ₂ hcompat
    letI := d.nf i; letI := d.a₁ i; letI := d.a₂ i
    have hO : ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver w τ := fun b => RingHom.congr_fun h₂ b
    refine ⟨i, τ, ⟨hO, fun m => ?_⟩, ?_⟩
    · let τ' : d.M i →+* (lf w).Kb := g.1.1.toAlgHom.toRingHom.comp τ
      have e1 : τ'.comp (algebraMap K₁ (d.M i)) = σ₁ := by
        ext y
        have hy := RingHom.congr_fun h₁ y
        simp only [τ', σ₁, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at hy ⊢
        rw [hy]
        show g.1.1 (e₂.b (σ y)) = e₂.b (σ y)
        rw [← hg₀, hσf]
      have e2 : τ'.comp (algebraMap K₂ (d.M i)) = σ₂ := by
        ext b
        have hb := RingHom.congr_fun h₂ b
        simp only [τ', σ₂, RingHom.comp_apply] at hb ⊢
        rw [hb]
        exact g.1.1.commutes _
      have hh := huniq ⟨i, τ'⟩ ⟨e1, e2⟩
      rw [Sigma.mk.inj_iff] at hh
      exact RingHom.congr_fun (eq_of_heq hh.2) m
    · ext y
      have hy := RingHom.congr_fun h₁ y
      simp only [σ₁, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at hy ⊢
      rw [hy, RingEquiv.symm_apply_apply]
end fin
end ArtinGaloisProofs.MackeyFormulaFamilies
