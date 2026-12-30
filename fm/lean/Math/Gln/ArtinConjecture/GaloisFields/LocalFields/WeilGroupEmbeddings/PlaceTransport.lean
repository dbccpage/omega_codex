import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupEmbeddings.PlaceStatement
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinInduction.EmbeddingsOverPlaces
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.EmbeddingRange
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.PlaceOfEmbedding
open DworkFamily.St (Fld Qb AbsGaloisRat Gal)
open LocalCorrespondence (lf)
open WeilDeligneTheory.F (FinitePlaceCompletion PlaceLiesOverAlong₂ Ex)

lemma barEquiv {A B : Type} [Field A] [Field B] (g : A ≃+* B) :
    ∃ G : AlgebraicClosure A ≃+* AlgebraicClosure B, ∀ a, G (algebraMap A _ a) = algebraMap B _ (g a) :=
  ⟨IsAlgClosure.equivOfEquiv (AlgebraicClosure A) (AlgebraicClosure B) g,
    fun a => IsAlgClosure.equivOfEquiv_algebraMap _ _ g a⟩

def tr {M : Fld} [NumberField M] (σ : M ≃+* M) (u0 : RamanujanSelberg.Pl M) : RamanujanSelberg.Pl M where
  asIdeal := u0.asIdeal.comap (RingOfIntegers.mapRingHom σ.toRingHom)
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro hb
    have hs : Function.Surjective (RingOfIntegers.mapRingHom σ.toRingHom) := fun y =>
      ⟨RingOfIntegers.mapRingHom σ.symm.toRingHom y, by ext; simp⟩
    apply u0.ne_bot
    rw [← Ideal.map_comap_of_surjective _ hs u0.asIdeal, hb, Ideal.map_bot]

lemma over_transport {M : Fld} [NumberField M] (σ : M ≃+* M) (u0 : RamanujanSelberg.Pl M) :
    PlaceLiesOverAlong₂ σ.symm.toRingHom u0 (tr σ u0) := by
  unfold PlaceLiesOverAlong₂ tr
  ext x
  simp only [Ideal.mem_comap]
  have : RingOfIntegers.mapRingHom σ.toRingHom (RingOfIntegers.mapRingHom σ.symm.toRingHom x) = x := by
    ext; simp
  rw [this]

theorem core (K M : Fld) [NumberField K] [NumberField M] (h : K ≤ M) [Normal ℚ M]
    (v : RamanujanSelberg.Pl K) (j : Qb →+* (lf v).Kb) (hj : RegularReciprocity.St.Over v j) :
    letI := ArtinGalois.alg h
    ∃ u : RamanujanSelberg.Pl M, ∃ e : LocalCorrespondence.Ext (lf v) (lf u), e.Over ∧ RegularReciprocity.St.Over u (e.b.toRingHom.comp j) := by
  let _ := ArtinGalois.alg h
  obtain ⟨u0, hu0⟩ := ArtinGaloisProofs.e_e51.exists_over (F := K) (K := M) v
  subst hu0
  obtain ⟨e0, he0⟩ := WeilDeligneDictionary.WeilDeligneExtensionRestriction.ex_ext (F := K) u0
  obtain ⟨i0, hi0⟩ := ArtinGaloisProofs.ArtinInductionFamilies.exists_over M u0
  have hj1 : RegularReciprocity.St.Over (u0.under (𝓞 K)) (e0.b.symm.toRingHom.comp i0) := by
    intro a
    show e0.b.symm (i0 (a : Qb)) = _
    rw [RingEquiv.symm_apply_eq, e0.comm, he0 a]
    exact hi0 (algebraMap K M a)
  obtain ⟨τ, hτ, hjτ⟩ := ArtinGalois.Fam.LocalArtinImage.embSame_holds K _ _ j hj1 hj
  let σ : M ≃ₐ[ℚ] M := τ.restrictNormal M
  have hσ : ∀ x : M, ((σ x : M) : Qb) = τ (x : Qb) := fun x => AlgEquiv.restrictNormal_commutes τ M x
  have hfix : ∀ a : K, σ.symm (algebraMap K M a) = algebraMap K M a := by
    intro a
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [hσ]
    exact ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ (a : Qb) a.2).symm
  let σr : M ≃+* M := σ.toRingEquiv
  obtain ⟨g, hg⟩ := WeilDeligneTheory.F.PlaceLiesOverAlong₂.equiv (over_transport σr u0)
  obtain ⟨G, hG⟩ := barEquiv g
  refine ⟨tr σr u0, ⟨g.toRingHom.comp e0.f, hg.1.comp e0.cont, e0.b.trans G, fun a => ?_⟩, fun a => ?_, fun a => ?_⟩
  · show G (e0.b _) = _
    rw [e0.comm, hG]
    rfl
  · show g (e0.f _) = _
    rw [he0 a]
    exact (hg.2 _).trans (congrArg _ (hfix a))
  · show G (e0.b (j (a : Qb))) = _
    rw [hjτ, show τ (a : Qb) = ((σ a : M) : Qb) from (hσ a).symm]
    show G (e0.b (e0.b.symm (i0 ((σ a : M) : Qb)))) = _
    rw [RingEquiv.apply_symm_apply, hi0, hG]
    rw [show g (algebraMap M (lf u0).K (σ a)) = _ from hg.2 (σ a)]
    congr 2
    exact σ.symm_apply_apply a
end ArtinGaloisProofs.PlaceOfEmbedding
