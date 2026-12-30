import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.Contragredient
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.PlacesBelow
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DescentsToralLevelZero
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)

theorem over_place_of_le {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') (P : Ideal Zb) (hP : P.IsMaximal) :
    WeilDeligneTheory.F.PlaceLiesOverAlong₂ (AutomorphicRepresentationsGL.incl h) (PolarisedDeformation.pt k P hP).v (PolarisedDeformation.pt k' P hP).v := by
  ext x
  show algebraMap (𝓞 k') Zb (RingOfIntegers.mapRingHom (AutomorphicRepresentationsGL.incl h) x) ∈ P ↔ algebraMap (𝓞 k) Zb x ∈ P
  rw [show algebraMap (𝓞 k') Zb (RingOfIntegers.mapRingHom (AutomorphicRepresentationsGL.incl h) x) = algebraMap (𝓞 k) Zb x from
    RingOfIntegers.ext rfl]

theorem neat_datum_of_intermediate_field (B : Base) (D : Datum B) (A : F0 D) (hOK : D.SatisfiesStandingConditions) (hS0 : D.S0p) (K1 : Fld) [NumberField K1]
    (h : A.Mid K1) : (D.noR K1 h.1.1).Neat := by
  obtain ⟨w0, ⟨v, hv, hov⟩, htf⟩ := hOK.2
  obtain ⟨P, hPm, hPw⟩ := ArtinGaloisProofs.LevelGaloisStability.exists_over w0
  have := hPm
  have hvP : v.asIdeal = P.under (𝓞 D.F) :=
    ((ArtinGaloisProofs.LevelGaloisStability.ov_iff_asIdeal_eq_dn D.hFK w0 v).1 hov).trans (ArtinGaloisProofs.LevelGaloisStability.under_dn D.hFK hPw).symm
  have hp : (B.p : Zb) ∈ P := by
    have : (B.p : 𝓞 D.F) ∈ v.asIdeal := (hS0 v).1 hv.1
    rw [hvP, Ideal.under_def, Ideal.mem_comap, map_natCast] at this
    exact this
  have hspl := A.spl P ⟨hPm, hp⟩
  have hKt : Gal (D.K ⊔ A.Mt) ≤ Gal K1 := IntermediateField.fixingSubgroup_antitone h.2
  have hKt0 : Gal (D.K ⊔ A.Mt) ≤ Gal D.K := IntermediateField.fixingSubgroup_antitone le_sup_left
  have hF1 : D.F ≤ K1 := le_sup_right.trans h.1.1
  obtain rfl : w0 = ⟨P.under (𝓞 D.K), inferInstance, CharactersWithLocalConditions.under_ne_bot D.K P⟩ := HeightOneSpectrum.ext hPw.symm
  let w1 : RamanujanSelberg.Pl K1 := ⟨P.under (𝓞 K1), inferInstance, CharactersWithLocalConditions.under_ne_bot K1 P⟩
  let vF : RamanujanSelberg.Pl D.F := ⟨P.under (𝓞 D.F), inferInstance, CharactersWithLocalConditions.under_ne_bot D.F P⟩
  obtain ⟨e1, he1a, n1, hn1, hv1⟩ : ∃ e : vF.adicCompletion D.F ≃+* w1.adicCompletion K1,
      (∀ x : D.F, e (algebraMap D.F _ x) = algebraMap K1 _ (IntermediateField.inclusion hF1 x)) ∧
      ∃ n : ℕ, n ≠ 0 ∧ ∀ b, Valued.v (e b) = Valued.v b ^ n := by
    obtain ⟨e, he⟩ := HilbertGaloisRepresentation.HilbertFormLemmas.iso_dec hF1 P hPm (hspl.trans hKt)
    obtain ⟨n, hn, hv⟩ := WeilDeligneTheory.F.Ex.val he (over_place_of_le hF1 P hPm)
    exact ⟨e, he.2, n, hn, hv⟩
  obtain ⟨e0, he0a, n0, hn0, hv0⟩ : ∃ e : vF.adicCompletion D.F ≃+*
      (⟨P.under (𝓞 D.K), inferInstance, CharactersWithLocalConditions.under_ne_bot D.K P⟩ : RamanujanSelberg.Pl D.K).adicCompletion D.K,
      (∀ x : D.F, e (algebraMap D.F _ x) = algebraMap D.K _ (IntermediateField.inclusion D.hFK x)) ∧
      ∃ n : ℕ, n ≠ 0 ∧ ∀ b, Valued.v (e b) = Valued.v b ^ n := by
    obtain ⟨e, he⟩ := HilbertGaloisRepresentation.HilbertFormLemmas.iso_dec D.hFK P hPm (hspl.trans hKt0)
    obtain ⟨n, hn, hv⟩ := WeilDeligneTheory.F.Ex.val he (over_place_of_le D.hFK P hPm)
    exact ⟨e, he.2, n, hn, hv⟩
  refine ⟨w1, ⟨v, hv, P, hPm, rfl, hvP.symm⟩, ?_⟩
  intro k hk m hm hkm
  let f := e0.toRingHom.comp e1.symm.toRingHom
  have e : ∀ b, f (e1 b) = e0 b := fun b => by simp [f]
  have hval : ∀ z z', Valued.v (f z) ≤ Valued.v (f z') ↔ Valued.v z ≤ Valued.v z' := by
    intro z z'
    obtain ⟨a, rfl⟩ := e1.surjective z
    obtain ⟨a', rfl⟩ := e1.surjective z'
    rw [e, e, hv0, hv0, hv1, hv1, pow_le_pow_iff_left₀ zero_le zero_le hn0,
      pow_le_pow_iff_left₀ zero_le zero_le hn1]
  have hval1 : ∀ z, Valued.v (f z) ≤ 1 ↔ Valued.v z ≤ 1 := fun z => by
    simpa using hval z 1
  have hkw : ∀ x : D.F, f (baseToCompletion (D := D.noR K1 h.1.1) w1 x) = baseToCompletion (D := D) _ x := by
    intro x
    have : baseToCompletion (D := D.noR K1 h.1.1) w1 x = e1 (algebraMap D.F _ x) := (he1a x).symm
    rw [this, e]
    exact he0a x
  let k' : GL (Fin D.N) ((⟨P.under (𝓞 D.K), inferInstance, CharactersWithLocalConditions.under_ne_bot D.K P⟩ : RamanujanSelberg.Pl D.K).adicCompletion D.K) :=
    Units.map f.mapMatrix.toMonoidHom k
  have hk'v : ∀ i j, k'.val i j = f (k.val i j) := fun i j => rfl
  have hk'i : ∀ i j, (k'⁻¹).val i j = f ((k⁻¹).val i j) := fun i j => rfl
  have hk' : k' ∈ Ucg (D := D) _ := by
    obtain ⟨h1, h2, h3⟩ := hk
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · rw [hk'v]; exact (hval1 _).2 (h1 i j)
    · rw [hk'i]; exact (hval1 _).2 (h2 i j)
    · obtain ⟨x, hx, hxv⟩ := h3 i j
      refine ⟨x, hx, ?_⟩
      have : k'.val i j - (if i = j then 1 else 0) = f (k.val i j - if i = j then 1 else 0) := by
        rw [hk'v, map_sub]; split_ifs <;> simp
      rw [this, ← hkw, hval]
      exact hxv
  have h1 := htf k' hk' m hm (by rw [← map_pow, hkm, map_one])
  refine Units.ext (Matrix.ext fun i j => ?_)
  have hb : k'.val i j = (1 : GL (Fin D.N) _).val i j := congrArg (fun u : GL (Fin D.N) _ => u.val i j) h1
  rw [hk'v] at hb
  apply f.injective
  rw [hb]
  simp only [Units.val_one, Matrix.one_apply]
  split_ifs <;> simp

end ArtinGaloisProofs.DescentsToralLevelZero
