import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.BlockMinors
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.RegularVanishing
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.KuriharaNumbers
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SufficientSets.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Congruences
namespace ArtinSoluble.R.Divides
open Setting Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : Set (Place p)} [IsFiniteZpModule p (Cl D.K.toSubgroup S)] {X : Slice D}

theorem exists_auxiliaryPrimes_kurihara_notMem (hX : X.Laws) (t b : Bool) (hS : D.IsLarge S) (hc : D.CStable S) {y : D.Pt X.toSliceRing}
    (hy : D.MemOpenSet y) (x : Ideal (Iwasawa X.Λbar (Cl D.K.toSubgroup S))) [x.IsPrime] (hx : x.height ≤ 1)
    (hxy : x ≤ y.asIdeal.comap (push X.Λbar (D.clToΓ hS.pPlaces_subset))) :
    ∃ Q I d e, IsFraction Q t b X hS.pPlaces_subset I d e ∧ mapCoeff _ (Ideal.Quotient.mk X.𝔓) d ∉ x ∧
      (∀ q ∈ Q, toCl _ S q.φK = 1) ∧ ∀ L : D.Layer, Inside S L → L.Sufficient y Q := by
  obtain ⟨k, _, _, hk⟩ : ∃ (k : Type) (_ : Field k) (_ : Algebra (Iwasawa X.Λbar (Cl D.K.toSubgroup S)) k),
    RingHom.ker (algebraMap _ k) = x := ⟨x.ResidueField, inferInstance, inferInstance, x.ker_algebraMap_residueField⟩
  let T := ((y.asIdeal.comap (mapCoeff _ (Ideal.Quotient.mk X.𝔓))).comap (push X.Λ (D.clToΓ hS.pPlaces_subset))).primeCompl
  obtain ⟨A, _, _, _⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra (Iwasawa X.Λ (Cl D.K.toSubgroup S)) A),
    IsLocalization T A := ⟨Localization T, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨_, 𝓕, h𝓕, hsim⟩ := hy.exists_generic
  have hP := hsim.and (h𝓕.cl hS.toIsPrimeSet)
  obtain ⟨J, hJ, hJP, hl, hne⟩ := hS.exists_galVec_ne_zero k (X := X) hc (toCl _ S) (fun _ h => h) (D.classGroupToMinusQuotient S)
    (fun _ => rfl) (D.clToΓ hS.pPlaces_subset) (D.clToΓ_toCl _) (hk ▸ hx) (fun a ha => hxy (hk.le ha)) hy h𝓕 hsim hP t b
  obtain ⟨Q, hJQ, hQ, hQP, hsuf⟩ := h𝓕.exists_sufficient_level hy hS.toIsLevel hP (fun _ h => h.1) hJ hJP
  have th : (X.sys t b).Through S (fun q : Q => q.1.toMarked) (algebraMap _ A) :=
    through hX t b hS.toIsGoodModulus hy hQ (fun q h => (hQP q h).1)
      (fun r hr => IsLocalization.map_units (M := T) A ⟨r, hr⟩) fun q h => by rw [(hQP q h).2, map_one, map_one]
  let ι : J ↪ Q := Subtype.impEmbedding _ _ hJQ
  obtain ⟨⟨d, e⟩, hde⟩ := IsLocalization.surj T
    ((X.sys t b).kurihara S (fun q : Q => q.1.toMarked) (algebraMap _ A) (Finset.univ.map ι))
  have lift : ∀ (B : Type) [CommRing B] (f : Iwasawa X.Λ (Cl D.K.toSubgroup S) →+* B), (∀ s : T, IsUnit (f s)) →
    ∃ g : A →+* B, g.comp (algebraMap _ A) = f := fun B _ f h => ⟨_, IsLocalization.lift_comp h⟩
  refine ⟨Q, Finset.univ.map ι, d, e, fun B _ f hf => ?_, fun hd => ?_, fun q h => (hQP q h).2,
    fun L hL => hsuf L (hL.splits hQ fun q h => (cl_coe q.φK).trans (hQP q h).2).split hL.unram⟩
  · obtain ⟨g, rfl⟩ := lift B f fun s => hf _ fun h => s.2 (show _ ∈ y.asIdeal from bot_le (a := y.asIdeal) h)
    exact ⟨_, th.isKurihara.map g, by simp [← hde, mul_comm]⟩
  · obtain ⟨g, hg⟩ := lift k ((algebraMap _ k).comp (mapCoeff _ (Ideal.Quotient.mk X.𝔓))) fun s =>
      isUnit_iff_ne_zero.2 fun h => s.2 (by simpa [push_mapCoeff] using hxy (hk.le h))
    obtain ⟨v, hv⟩ := hX.kurihara_truth hS.toIsModulus g (RingHom.id _) (fun r => congr($hg r)) rfl
      (th.comp ι.injective) hl
    have h1 := (congrArg g hde).trans (congr($hg d).trans (hk.ge hd))
    rw [map_mul, ← th.kurihara_comp, hv] at h1
    exact mul_ne_zero (mul_ne_zero v.ne_zero hne) ((IsLocalization.map_units A e).map g).ne_zero h1

end ArtinSoluble.R.Divides
