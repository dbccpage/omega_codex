import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.GaloisOperators
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.Continuity
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped WithZero
noncomputable section
namespace ArtinGaloisProofs.CompletionEmbeddingUniformizer
open ArtinGalois.Fam

theorem comap_liesOver_of_liesOver {B : Base} (D : Datum B) {j : Fin D.r} {n : ℕ} {w : RamanujanSelberg.Pl D.K} (hov : PlaceLiesAbove w (D.q j n)) :
    WeilDeligneTheory.F.PlaceLiesOverAlong₂ (IntermediateField.inclusion D.hFK).toRingHom (D.q j n) w := by
  obtain ⟨P, _, h1, h2⟩ := hov
  rw [WeilDeligneTheory.F.PlaceLiesOverAlong₂, ← h1, ← h2]
  ext x
  rw [Ideal.mem_comap, Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap]
  have : algebraMap (𝓞 D.K) DworkFamily.St.Zb
      (RingOfIntegers.mapRingHom (IntermediateField.inclusion D.hFK).toRingHom x) =
      algebraMap (𝓞 D.F) DworkFamily.St.Zb x := RingOfIntegers.ext rfl
  rw [this]

end ArtinGaloisProofs.CompletionEmbeddingUniformizer

theorem ArtinGalois.Fam.eUnif_holds : ArtinGalois.Fam.EUnif := by
  unfold ArtinGalois.Fam.EUnif
  intro B D j n w hov
  have h := ArtinGaloisProofs.CompletionEmbeddingUniformizer.comap_liesOver_of_liesOver D hov
  refine ⟨?_, fun e e' he he' => ?_⟩
  · obtain ⟨f, hf⟩ := h.ex
    exact ⟨f, hf.2⟩
  · obtain ⟨E, hE, hv⟩ := ArtinGaloisProofs.CompletionEmbeddingUniformizer.val_e h e he
    obtain ⟨E', hE', hv'⟩ := ArtinGaloisProofs.CompletionEmbeddingUniformizer.val_e h e' he'
    have hee : e = e' :=
      WeilDeligneTheory.F.Ex.uniq ⟨ArtinGaloisProofs.CompletionEmbeddingUniformizer.cont_e hE hv, he⟩ ⟨ArtinGaloisProofs.CompletionEmbeddingUniformizer.cont_e hE' hv', he'⟩
    refine ⟨?_, by rw [hee]⟩
    rw [hv, D.hunif]
    refine pow_lt_one₀ zero_le ?_ hE
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
