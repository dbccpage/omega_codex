import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.Statements
import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.GroundField
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt IsFrob)
open ArtinGalois.Fam (PlaceLiesAbove Lies)
noncomputable section
namespace ArtinGaloisProofs.DatumExtensionRelation

abbrev mo {F F' : Fld} (h : F ≤ F') : 𝓞 F →+* 𝓞 F' :=
  NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom

theorem coe_integerRingMap {F F' : Fld} (h : F ≤ F') (y : 𝓞 F) : (((mo h y : 𝓞 F') : F') : Qb) = ((y : F) : Qb) := rfl

theorem integerRingMap_injective {F F' : Fld} (h : F ≤ F') : Function.Injective (mo h) := by
  intro a b hab
  have := congrArg (fun z : 𝓞 F' => ((z : F') : Qb)) hab
  simp only [coe_integerRingMap] at this
  exact RingOfIntegers.ext (Subtype.ext this)

theorem algebraMap_comp_integerRingMap {F F' : Fld} (h : F ≤ F') : (algebraMap (𝓞 F') Zb).comp (mo h) = algebraMap (𝓞 F) Zb :=
  RingHom.ext fun _ => RingOfIntegers.ext rfl

theorem under_eq_comap_integerRingMap {F F' : Fld} (h : F ≤ F') (P : Ideal Zb) :
    P.under (𝓞 F) = (P.under (𝓞 F')).comap (mo h) := by
  simp only [Ideal.under, Ideal.comap_comap, algebraMap_comp_integerRingMap]

theorem lies_of_lies_of_liesOver {F F' : Fld} (h : F ≤ F') {P : Ideal Zb} {v' : RamanujanSelberg.Pl F'} {v : RamanujanSelberg.Pl F}
    (hP : Lies P v') (hv : PlaceLiesAbove v' v) : Lies P v := by
  obtain ⟨Q, -, hQ', hQ⟩ := hv
  refine ⟨hP.1, ?_⟩
  rw [under_eq_comap_integerRingMap h, hP.2, ← hQ', ← under_eq_comap_integerRingMap h, hQ]

theorem liesOver_of_lies {F F' : Fld} {P : Ideal Zb} {v' : RamanujanSelberg.Pl F'} {v : RamanujanSelberg.Pl F}
    (hP : Lies P v') (hv : Lies P v) : PlaceLiesAbove v' v := ⟨P, hP.1, hP.2, hv.2⟩

theorem liesOver_unique₄ {F F' : Fld} (h : F ≤ F') {v' : RamanujanSelberg.Pl F'} {v₁ v₂ : RamanujanSelberg.Pl F}
    (h1 : PlaceLiesAbove v' v₁) (h2 : PlaceLiesAbove v' v₂) : v₁ = v₂ := by
  obtain ⟨Q1, -, a1, b1⟩ := h1
  obtain ⟨Q2, -, a2, b2⟩ := h2
  apply HeightOneSpectrum.ext
  rw [← b1, ← b2, under_eq_comap_integerRingMap h, under_eq_comap_integerRingMap h, a1, a2]

theorem exists_place_lies_of_le {F F' : Fld} (h : F ≤ F') {P : Ideal Zb} {v : RamanujanSelberg.Pl F} (hv : Lies P v) :
    ∃ v' : RamanujanSelberg.Pl F', Lies P v' := by
  haveI := hv.1.isPrime
  refine ⟨⟨P.under (𝓞 F'), Ideal.comap_isPrime _ _, ?_⟩, hv.1, rfl⟩
  intro h0
  apply v.ne_bot
  rw [← hv.2, under_eq_comap_integerRingMap h, h0]
  exact Ideal.comap_bot_of_injective _ (integerRingMap_injective h)

theorem frob_down {F F' : Fld} [NumberField F] [NumberField F'] (h : F ≤ F') {P : Ideal Zb} {v' : RamanujanSelberg.Pl F'}
    {v : RamanujanSelberg.Pl F} (hP : Lies P v') (hv : Lies P v)
    (hN : Ideal.absNorm v'.asIdeal = Ideal.absNorm v.asIdeal) {g : AbsGaloisRat} (hg : IsFrob F' P g) : IsFrob F P g := by
  refine ⟨ArtinGaloisProofs.F0_join.gal_anti h hg.1, fun x => ?_⟩
  have hq : DworkFamily.St.qN F P = DworkFamily.St.qN F' P := by
    unfold DworkFamily.St.qN
    rw [hv.2, hP.2, ← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      ← Ideal.absNorm_apply, hN]
  rw [hq]
  exact hg.2 x

theorem frob_dec {k : Fld} {P : Ideal Zb} (hP : P.IsMaximal) {g : AbsGaloisRat} (hg : IsFrob k P g) : g ∈ DecompositionGroupAt P := by
  have hq : DworkFamily.St.qN k P ≠ 0 := by
    intro h0
    have h1 := hg.2 0
    rw [h0, pow_zero, smul_zero, zero_sub, neg_mem_iff] at h1
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have le : ∀ x ∈ P, g • x ∈ P := fun x hx => by
    have := P.add_mem (hg.2 x) (P.pow_mem_of_mem hx _ (Nat.pos_of_ne_zero hq))
    rwa [sub_add_cancel] at this
  have hm : (g • P).IsMaximal := by
    rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)
  exact MulAction.mem_stabilizer_iff.2 (hm.eq_of_le hP.ne_top fun y hy => by
    have := le _ (Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 hy)
    rwa [smul_inv_smul] at this)

theorem fd_ground {F Ω F' : Fld} [FiniteDimensional ℚ F] (h : ArtinGalois.Data.Ground F Ω F') :
    FiniteDimensional ℚ F' := by
  obtain ⟨m, t, h0, hm, hs⟩ := h
  subst hm
  cases m with
  | zero => subst h0; infer_instance
  | succ k => exact ((hs k (Nat.lt_succ_self k)).2.choose_spec).2.1

theorem isTotallyReal_of_totReal (F0 : Fld) [NumberField F0] (h : ArtinGalois.Data.TotReal F0) : NumberField.IsTotallyReal F0 := by
  refine ⟨fun v => ?_⟩
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  ext x
  obtain ⟨Φ, hΦ⟩ := CharactersWithLocalConditions.exists_ext F0 v.embedding
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj Φ
  have hcc : RegularReciprocity.St.IsComplexConjugationElement c := ⟨Φ, fun z => by rw [hc]; rfl⟩
  have := hc x
  rw [h c hcc x x.2, hΦ] at this
  rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
  exact this.symm

theorem inf_bot (B : ArtinGalois.Fam.Base) (F' : Fld) (h : ArtinGalois.Data.TotReal F') : B.E ⊓ F' = ⊥ := by
  have hI : B.E ⊓ F' ≤ B.E := inf_le_left
  have hd := IntermediateField.finrank_dvd_of_le_right hI
  rw [B.dE] at hd
  rcases (Nat.dvd_prime Nat.prime_two).1 hd with h1 | h2
  · exact IntermediateField.finrank_eq_one_iff.1 h1
  · exfalso
    have hEI : B.E ⊓ F' = B.E := IntermediateField.eq_of_le_of_finrank_eq hI (h2.trans B.dE.symm)
    have hEF : B.E ≤ F' := hEI ▸ inf_le_right
    have tE : ArtinGalois.Data.TotReal B.E := fun c hc x hx => h c hc x (hEF hx)
    haveI := isTotallyReal_of_totReal B.E tE
    obtain ⟨w⟩ : Nonempty (InfinitePlace B.E) := inferInstance
    exact (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w)) (IsTotallyReal.isReal w)

theorem fin_p (F : Fld) [NumberField F] (p : ℕ) (hp : p ≠ 0) :
    {v : RamanujanSelberg.Pl F | (p : 𝓞 F) ∈ v.asIdeal}.Finite := by
  have hne : Ideal.span {(p : 𝓞 F)} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp
  exact (Ideal.finite_factors hne).subset fun v hv => Ideal.dvd_span_singleton.2 hv

end ArtinGaloisProofs.DatumExtensionRelation
