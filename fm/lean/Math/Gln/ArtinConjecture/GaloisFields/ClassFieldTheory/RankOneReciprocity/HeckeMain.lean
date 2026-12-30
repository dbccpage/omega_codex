import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.UnramifiedCharacters
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RankOneReciprocity.HeckeMonodromyVanishes
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RankOneReciprocity.HeckeComplexConjugations
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RankOneReciprocity.Automorphy
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.LocalComponent
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open ArtinGaloisProofs.F8B_hecke

theorem heckeCharOfUnramifiedAlmostEverywhere_holds : HeckeCharOfUnramifiedAlmostEverywhere := by
  intro hU B K _ _ ψ k hR hD hk
  let μ : (Qb →+* Ql B.p) → Multiset ℤ := fun j => {-(k j)}
  obtain ⟨φ, e, hcu, hW, hA⟩ := aut_of hU B K ψ k hR hD
  obtain ⟨c, -, hc1, -, hφc⟩ := ArtinGaloisProofs.HeckeCharacterOfForm.char_of_form hcu
  have h1 : φ 1 ≠ 0 := fun h0 => hcu.ne (funext fun g => by rw [hφc g, h0, zero_mul]; rfl)
  have hS : ArtinGalois.Aut.Sph φ := ArtinGaloisProofs.e_r1.sph_one ArtinGalois.LocalGlobalCompatibilityInputs.hkForm_holds ⟨1, one_pos, φ, hcu⟩ rfl
  have hInfE : ∀ σ, RamanujanSelberg.HasInfinitesimalCharacter (tau (K := K) B.iC σ) φ {-(e : ℂ) / 2 + k σ} := by
    intro σ
    have h := hW σ
    have hm : ((μ σ).map fun m : ℤ => (((1 : ℕ) : ℂ) - 1 - e) / 2 - m) = {-(e : ℂ) / 2 + k σ} := by
      simp only [μ, Multiset.map_singleton]
      congr 1
      push_cast
      ring
    rw [hm] at h
    exact h
  have he0 : e = 0 := e_zero B.iC k hφc hc1 h1 hk e hInfE
  subst he0
  have hInf : ∀ σ, RamanujanSelberg.HasInfinitesimalCharacter (tau (K := K) B.iC σ) φ {(k σ : ℂ)} := fun σ => by
    have := hInfE σ
    simpa using this
  have hRA : UnitaryTraceFormula.RegAlgTw ⟨1, one_pos, φ, hcu⟩ 0 := by
    intro τ
    obtain ⟨t, ht⟩ := ext_emb K τ
    have he : tau (K := K) B.iC (B.iC.symm.toRingHom.comp t) = τ := by
      rw [← ht]; ext x; simp
    refine ⟨{(k (B.iC.symm.toRingHom.comp t) : ℂ)}, he ▸ hInf _, Multiset.nodup_singleton _,
      fun z hz => ⟨k (B.iC.symm.toRingHom.comp t), ?_⟩⟩
    rw [Multiset.mem_singleton] at hz
    subst hz
    simp
  refine ⟨φ, hcu, belongs_one (rank_one_monodromy_vanishes B.p) B.iC hcu (Or.inr inferInstance) hRA hS hR hA,
    fun σ w hw => ⟨fun h => complexParameter_at_place B.iC k hφc hc1 h1 hk hS hcu hInf σ w hw h, fun h => ?_⟩⟩
  obtain ⟨c', hcc, hc'⟩ := cc_for (B.iC.toRingHom.comp σ)
  have hks := hk σ c' hcc hc'
  have he : tau (K := K) B.iC (σ.comp (c' : Qb →+* Qb)) = w.embedding := by
    rw [tau_conj B.iC σ hc', show tau (K := K) B.iC σ = ComplexEmbedding.conjugate w.embedding from h]
    ext x
    simp
  have := complexParameter_at_place B.iC k hφc hc1 h1 hk hS hcu hInf _ w hw he
  have hkk : k (σ.comp (c' : Qb →+* Qb)) = -k σ := by omega
  rw [hkk] at this
  simpa using this

end ArtinGalois.Fam
