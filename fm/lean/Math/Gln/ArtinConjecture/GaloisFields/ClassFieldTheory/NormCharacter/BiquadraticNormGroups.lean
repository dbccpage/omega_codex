import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.IdeleNorms
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.PrescribedNorm
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.CyclicDescent
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.Existence
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting

open NumberField IsDedekindDomain AutomorphicRepresentationsGL CharactersWithLocalConditions
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ArtinGaloisProofs.CharacterNormComposite

theorem idx_two {F k : Fld} (d : Qb) (hF : d ∉ F) (hd : d ^ 2 ∈ F) (hk : d ∈ k)
    (gen : ∀ g ∈ Gal F, g d = d → g ∈ Gal k) : (Gal k).relIndex (Gal F) = 2 := by
  obtain ⟨s, hs, hs'⟩ : ∃ s ∈ Gal F, s d ≠ d := by
    by_contra! c
    exact hF (mem_of_fixed c)
  have pm : ∀ g ∈ Gal F, g d = d ∨ g d = -d := fun g hg => by
    refine eq_or_eq_neg_of_sq_eq_sq _ _ ?_
    rw [← map_pow]
    exact CharactersWithLocalConditions.mem_Gal.1 hg _ hd
  have iff : ∀ g ∈ Gal F, (g ∈ Gal k ↔ g d = d) := fun g hg => ⟨fun m => CharactersWithLocalConditions.mem_Gal.1 m _ hk, gen g hg⟩
  have hs2 : s d = -d := (pm s hs).resolve_left hs'
  have hn : -d ≠ d := fun e => hs' (hs2.trans e)
  unfold Subgroup.relIndex
  rw [Subgroup.index_eq_two_iff]
  refine ⟨⟨s, hs⟩, fun b => ?_⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.coe_mul, iff _ (mul_mem b.2 hs), iff _ b.2,
    AlgEquiv.mul_apply, hs2, map_neg]
  rcases pm _ b.2 with e | e <;> simp [e, hn]

theorem pull_fld {F₀ F k K : Fld} [NumberField F₀] [NumberField F] [NumberField k] [NumberField K]
    (h0 : F₀ ≤ F) (hk : F₀ ≤ k) (hK : F ≤ K) (i0 : (Gal k).relIndex (Gal F₀) = 2)
    (i1 : (Gal K).relIndex (Gal F) = 2) (inf : ∀ g ∈ Gal F, g ∈ Gal k → g ∈ Gal K)
    (y : IdeleGroup₃ F) (x : (F₀)ˣ) (u : IdeleGroup₃ k) (h : LocalCoefficients.Lift.nN h0 y = principalIdele₂ F₀ x * LocalCoefficients.Lift.nN hk u) :
    ∃ (a : (F)ˣ) (b : IdeleGroup₃ K), y = principalIdele₂ F a * LocalCoefficients.Lift.nN hK b := by
  obtain ⟨s0, σ0, η0, C0⟩ := AutomorphicRepresentationsGL.CM.cyc_two (AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity) hk i0
  obtain ⟨χ0, k0, a0⟩ := C0.eta
  have hc0 : Continuous χ0 := AutomorphicRepresentationsGL.cont_fin (N := k) inferInstance fun g hg => (k0 g).2 hg
  obtain ⟨s1, σ1, η1, C1⟩ := AutomorphicRepresentationsGL.CM.cyc_two (AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity) hK i1
  obtain ⟨χ1, k1, a1⟩ := C1.eta
  have hc1 : Continuous χ1 := AutomorphicRepresentationsGL.cont_fin (N := K) inferInstance fun g hg => (k1 g).2 hg
  have t : η0.χ (LocalCoefficients.Lift.nN hk u) = 1 := by
    show (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm hk η0).χ u = 1
    have hc' : Continuous (χ0.comp (Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti hk))) :=
      hc0.comp (continuous_inclusion (CharactersWithLocalConditions.Gal_anti hk))
    obtain ⟨g, e⟩ := WeilDeligneTheory.F.toAb_surj (WeilDeligneTheory.globalArtinMap₂ k u)
    rw [AutomorphicTensorProduct.isArt_res hk hc0 a0, WeilDeligneTheory.F.hecke_spec hc' u g e]
    have : χ0 (Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti hk) g) = 1 := (k0 _).2 g.2
    simp [this]
  have t' : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h0 η0).χ y = 1 := by
    show η0.χ (LocalCoefficients.Lift.nN h0 y) = 1
    rw [h, map_mul, η0.triv, one_mul, t]
  have hc' : Continuous (χ0.comp (Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti h0))) :=
    hc0.comp (continuous_inclusion (CharactersWithLocalConditions.Gal_anti h0))
  obtain ⟨g, e⟩ := WeilDeligneTheory.F.toAb_surj (WeilDeligneTheory.globalArtinMap₂ F y)
  rw [AutomorphicTensorProduct.isArt_res h0 hc0 a0, WeilDeligneTheory.F.hecke_spec hc' y g e] at t'
  have m0 : (g : G) ∈ Gal k := (k0 (Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti h0) g)).1 (by simpa using t')
  have e1 : χ1 g = 1 := (k1 g).2 (inf _ g.2 m0)
  have t1 : η1.χ y = 1 := by
    rw [a1, WeilDeligneTheory.F.hecke_spec hc1 y g e]
    simp [e1]
  obtain ⟨a, b, hb, e2⟩ := ((AutomorphicTensorProduct.cycN' C1 Nat.prime_two).ker y).1 t1
  obtain ⟨w, rfl⟩ := (LocalCoefficients.Lift.nN_range (BaseChangeAndInduction.Q.galOver C1) b).1 hb
  exact ⟨a, w, e2⟩

section abstract

variable {F₀ F k K : Type} [Field F₀] [NumberField F₀] [Field F] [NumberField F]
variable [Field k] [NumberField k] [Field K] [NumberField K]
variable [Algebra F₀ F] [Algebra F₀ k] [Algebra F K] [Algebra k K]

theorem pull (sq : ∀ x : F₀, algebraMap F K (algebraMap F₀ F x) = algebraMap k K (algebraMap F₀ k x))
    (d : k) (d2 : ∃ e : F₀, algebraMap F₀ k e = d ^ 2) (d0 : ∀ e : F₀, algebraMap F₀ k e ≠ d)
    (dF : ∀ e : F, algebraMap F K e ≠ algebraMap k K d)
    (genk : ∀ x : k, ∃ u v : F₀, x = algebraMap F₀ k u + algebraMap F₀ k v * d)
    (genK : ∀ x : K, ∃ u v : F, x = algebraMap F K u + algebraMap F K v * algebraMap k K d)
    (y : IdeleGroup₃ F) (x : F₀ˣ) (u : IdeleGroup₃ k) (h : nmI F₀ y = principalIdele₂ F₀ x * nmI F₀ u) :
    ∃ (a : Fˣ) (b : IdeleGroup₃ K), y = principalIdele₂ F a * nmI F b := by
  let ι : K →ₐ[ℚ] Qb := IsAlgClosed.lift
  let ιk : k →ₐ[ℚ] Qb := ι.comp (algebraMap k K).toRatAlgHom
  let ιF : F →ₐ[ℚ] Qb := ι.comp (algebraMap F K).toRatAlgHom
  let ι0 : F₀ →ₐ[ℚ] Qb := ιk.comp (algebraMap F₀ k).toRatAlgHom
  let eK : K ≃+* ι.fieldRange := (AlgEquiv.ofInjectiveField ι).toRingEquiv
  let ek : k ≃+* ιk.fieldRange := (AlgEquiv.ofInjectiveField ιk).toRingEquiv
  let eF : F ≃+* ιF.fieldRange := (AlgEquiv.ofInjectiveField ιF).toRingEquiv
  let e0 : F₀ ≃+* ι0.fieldRange := (AlgEquiv.ofInjectiveField ι0).toRingEquiv
  have : NumberField ι.fieldRange := .of_ringEquiv K _ eK
  have : NumberField ιk.fieldRange := .of_ringEquiv k _ ek
  have : NumberField ιF.fieldRange := .of_ringEquiv F _ eF
  have : NumberField ι0.fieldRange := .of_ringEquiv F₀ _ e0
  have h0 : ι0.fieldRange ≤ ιF.fieldRange := by
    rintro _ ⟨z, rfl⟩
    exact ⟨algebraMap F₀ F z, congrArg ι (sq z)⟩
  have hk : ι0.fieldRange ≤ ιk.fieldRange := by
    rintro _ ⟨z, rfl⟩
    exact ⟨algebraMap F₀ k z, rfl⟩
  have hK : ιF.fieldRange ≤ ι.fieldRange := by
    rintro _ ⟨z, rfl⟩
    exact ⟨algebraMap F K z, rfl⟩
  have i0 : (Gal ιk.fieldRange).relIndex (Gal ι0.fieldRange) = 2 := by
    refine idx_two (ιk d) ?_ ?_ ⟨d, rfl⟩ fun g hg hgd => ?_
    · rintro ⟨e, he⟩
      exact d0 e (ιk.injective he)
    · obtain ⟨e, he⟩ := d2
      exact ⟨e, (congrArg ιk he).trans (map_pow ιk d 2)⟩
    · refine CharactersWithLocalConditions.mem_Gal.2 ?_
      rintro _ ⟨z, rfl⟩
      obtain ⟨p, q, rfl⟩ := genk z
      have hp := CharactersWithLocalConditions.mem_Gal.1 hg _ ⟨p, rfl⟩
      have hq := CharactersWithLocalConditions.mem_Gal.1 hg _ ⟨q, rfl⟩
      show g (ιk _) = ιk _
      rw [map_add, map_mul, map_add, map_mul, hgd]
      exact congrArg₂ _ hp (congrArg (· * ιk d) hq)
  have genG : ∀ g ∈ Gal ιF.fieldRange, g (ιk d) = ιk d → g ∈ Gal ι.fieldRange := fun g hg hgd => by
    refine CharactersWithLocalConditions.mem_Gal.2 ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨p, q, rfl⟩ := genK z
    have hp := CharactersWithLocalConditions.mem_Gal.1 hg _ ⟨p, rfl⟩
    have hq := CharactersWithLocalConditions.mem_Gal.1 hg _ ⟨q, rfl⟩
    show g (ι _) = ι _
    rw [map_add, map_mul, map_add, map_mul, show ι (algebraMap k K d) = ιk d from rfl, hgd]
    exact congrArg₂ _ hp (congrArg (· * ιk d) hq)
  have i1 : (Gal ι.fieldRange).relIndex (Gal ιF.fieldRange) = 2 := by
    refine idx_two (ιk d) ?_ ?_ ⟨algebraMap k K d, rfl⟩ genG
    · rintro ⟨e, he⟩
      exact dF e (ι.injective he)
    · obtain ⟨e, he⟩ := d2
      refine ⟨algebraMap F₀ F e, (congrArg ι (sq e)).trans ?_⟩
      rw [he, map_pow, map_pow]
      rfl
  let _ := (AutomorphicRepresentationsGL.incl h0).toAlgebra
  let _ := (AutomorphicRepresentationsGL.incl hk).toAlgebra
  let _ := (AutomorphicRepresentationsGL.incl hK).toAlgebra
  have cF : ∀ z, eF (algebraMap F₀ F z) = algebraMap ι0.fieldRange ιF.fieldRange (e0 z) :=
    fun z => Subtype.ext (congrArg ι (sq z))
  have ck : ∀ z, ek (algebraMap F₀ k z) = algebraMap ι0.fieldRange ιk.fieldRange (e0 z) :=
    fun z => Subtype.ext rfl
  have cK : ∀ z, eK (algebraMap F K z) = algebraMap ιF.fieldRange ι.fieldRange (eF z) :=
    fun z => Subtype.ext rfl
  have hyp : LocalCoefficients.Lift.nN h0 (cjI eF y) =
      principalIdele₂ _ (Units.map e0.toRingHom.toMonoidHom x) * LocalCoefficients.Lift.nN hk (cjI ek u) := by
    show nmI ι0.fieldRange (cjI eF y) = _ * nmI ι0.fieldRange (cjI ek u)
    rw [ideleNorm_ideleTransport eF e0 cF, ideleNorm_ideleTransport ek e0 ck, h, ← ideleTransport_principal]
    exact map_mul (ideleConjHom e0) _ _
  obtain ⟨a, b, e⟩ := pull_fld h0 hk hK i0 i1
    (fun g hg hg' => genG g hg (CharactersWithLocalConditions.mem_Gal.1 hg' _ ⟨d, rfl⟩)) _ _ _ hyp
  refine ⟨Units.map eF.symm.toRingHom.toMonoidHom a, cjI eK.symm b, ?_⟩
  have e' := congrArg (cjI eF.symm) e
  rw [ideleTransport_trans, RingEquiv.self_trans_symm, ideleTransport_refl] at e'
  rw [e']
  refine (map_mul (ideleConjHom eF.symm) _ _).trans (congrArg₂ _ (ideleTransport_principal _ _) ?_)
  show cjI eF.symm (nmI ιF.fieldRange b) = nmI F (cjI eK.symm b)
  refine (ideleNorm_ideleTransport eK.symm eF.symm (fun z => ?_) b).symm
  apply eK.injective
  rw [eK.apply_symm_apply, cK, eF.apply_symm_apply]

end abstract

end ArtinGaloisProofs.CharacterNormComposite
