import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedTrace.EmbeddingInjective
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducedTraceFormula
open LocalCorrespondence (lf)
open CharactersWithLocalConditions

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

instance ext_fintype (v : RamanujanSelberg.Pl F) : Fintype (v.Extension (𝓞 K)) := Fintype.ofFinite _

theorem card_emb (v : RamanujanSelberg.Pl F) :
    Nat.card {σ : K →+* (lf v).Kb // ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver v σ} = Module.finrank F K := by
  let _ : Algebra F (lf v).Kb := ((algebraMap (lf v).K (lf v).Kb).comp (algebraMap F (lf v).K)).toAlgebra
  have e : {σ : K →+* (lf v).Kb // ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver v σ} ≃ (K →ₐ[F] (lf v).Kb) :=
    { toFun := fun σ => { σ.1 with commutes' := fun a => σ.2 a }
      invFun := fun f => ⟨f.toRingHom, fun a => f.commutes a⟩
      left_inv := fun σ => rfl
      right_inv := fun f => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]

theorem deg_u (hL : LocalCorrespondence.LLC) {v : RamanujanSelberg.Pl F} (u : v.Extension (𝓞 K)) :
    (eE hL u).deg = u.1.asIdeal.ramificationIdx (𝓞 F) * u.1.asIdeal.inertiaDeg (𝓞 F) := by
  obtain ⟨w, hw⟩ := u
  subst hw
  exact (ArtinGaloisProofs.e_deg.deg_eq w _ (over_eE hL _)).1

theorem sum_ramificationIdx_mul_inertiaDeg_extension (v : RamanujanSelberg.Pl F) :
    ∑ u : v.Extension (𝓞 K), u.1.asIdeal.ramificationIdx (𝓞 F) * u.1.asIdeal.inertiaDeg (𝓞 F) =
      Module.finrank F K := by
  have := v.isMaximal
  rw [← Ideal.sum_ramification_inertia (R := 𝓞 F) (S := 𝓞 K) (K := F) (L := K) (p := v.asIdeal) v.ne_bot]
  have hlo : ∀ u : v.Extension (𝓞 K), u.1.asIdeal.LiesOver v.asIdeal := fun u =>
    ⟨(congrArg HeightOneSpectrum.asIdeal u.2).symm⟩
  refine Finset.sum_bij (fun u _ => u.1.asIdeal) (fun u _ => ?_) (fun a _ b _ h => ?_) (fun P hP => ?_)
    (fun u _ => ?_)
  · exact (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 K)).2 ⟨u.1.isPrime, hlo u⟩
  · exact Subtype.ext (HeightOneSpectrum.ext h)
  · have hP' := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 K)).1 hP
    have hne : P ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver v.ne_bot hP'
    let w : RamanujanSelberg.Pl K := ⟨P, hP'.1, hne⟩
    have hw : w.under (𝓞 F) = v := by
      apply HeightOneSpectrum.ext
      exact hP'.2.over.symm
    exact ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩
  · have := hlo u
    have := u.1.isMaximal
    show _ = Ideal.ramificationIdx' v.asIdeal u.1.asIdeal * Ideal.inertiaDeg' v.asIdeal u.1.asIdeal
    rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal u.1.asIdeal v.ne_bot,
      Ideal.inertiaDeg'_eq_inertiaDeg v.asIdeal u.1.asIdeal]

section bij
variable (hL : LocalCorrespondence.LLC) {v : RamanujanSelberg.Pl F} (M : LocalCorrespondence.LocalFieldModel (lf v))

theorem quo_card (u : v.Extension (𝓞 K)) : Nat.card (Quo hL M u) = (eE hL u).deg := by
  rw [(weil_group_fixer_holds _ _ (eE hL u) M (ExtensionModel hL M u) (point_le_extensionModel hL M u) (extensionModel_embedding_compat hL M u)).2.1]
  rfl

theorem deg_pos (u : v.Extension (𝓞 K)) : 0 < (eE hL u).deg := by
  rw [deg_u]
  have := u.1.isPrime
  exact Nat.mul_pos (Ideal.ramificationIdx_pos _ (𝓞 F)) (Ideal.inertiaDeg_pos _ (𝓞 F))

instance quo_finite (u : v.Extension (𝓞 K)) : Finite (Quo hL M u) :=
  Nat.finite_of_card_ne_zero (by rw [quo_card]; exact (deg_pos hL u).ne')

theorem card_sig : Nat.card (Σ u : v.Extension (𝓞 K), Quo hL M u) = Module.finrank F K := by
  rw [Nat.card_sigma, ← sum_ramificationIdx_mul_inertiaDeg_extension v]
  exact Finset.sum_congr rfl fun u _ => by rw [quo_card, deg_u]

instance emb_finite (v : RamanujanSelberg.Pl F) : Finite {σ : K →+* (lf v).Kb // ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver v σ} :=
  Nat.finite_of_card_ne_zero (by rw [card_emb]; exact Module.finrank_pos.ne')

def cosetEmbeddingOverPlace (p : Σ u : v.Extension (𝓞 K), Quo hL M u) : {σ : K →+* (lf v).Kb // ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver v σ} :=
  ⟨emb hL M p, cosetEmbedding_over_place hL M p⟩

theorem cosetEmbeddingOverPlace_bijective : Function.Bijective (cosetEmbeddingOverPlace hL M (K := K)) := by
  refine Function.Injective.bijective_of_nat_card_le (fun p q h => emb_inj hL M (congrArg Subtype.val h)) ?_
  rw [card_emb, card_sig]
end bij

end ArtinGaloisProofs.InducedTraceFormula
