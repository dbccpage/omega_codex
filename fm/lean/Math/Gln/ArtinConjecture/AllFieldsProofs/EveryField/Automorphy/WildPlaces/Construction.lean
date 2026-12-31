import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.WildPlaces.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.WildPlacesOffBlock
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinAllFieldsProofs.EfAuto ArtinAllFieldsProofs.EfAuto.AlgebraicModule ArtinAllFieldsProofs.EfAuto.WildPlacesOffBlockParts

variable {p : ℕ} [Fact p.Prime]

theorem exists_isCompletion_inducedPlace (D : Setting p) (𝔫 : Sh.Num D.K) (x : ArtinSoluble.GQ) : ∃ 𝒦 : PField p, FiniteDimensional ℚ_[p] 𝒦 ∧ HasQuad 𝒦 ∧
    (∀ s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, s ∈ 𝒦.fixingSubgroup ↔
      ∀ a : 𝔫.fld, s (D.B.toZ.emb x a) = D.B.toZ.emb x a) ∧
    ∃ π : ArtinAllFields.Cx.Af 𝔫.K →+* 𝒦, BlockExistence.IsCompletionAt π (Sh.FieldType₂.under 𝔫.fld (D.B.toZ.inducedPlace x)) := by
  obtain ⟨𝒦, d, q, fix⟩ : ∃ 𝒦 : PField p, FiniteDimensional ℚ_[p] 𝒦 ∧ HasQuad 𝒦 ∧
      ∀ s, s ∈ 𝒦.fixingSubgroup ↔ D.B.toZ.loc x s ∈ 𝔫.fld.fixingSubgroup := by
    refine ⟨D.B.fld D.K.K (ArtinSoluble.ofAbsGaloisRat p x), inferInstance, inferInstance, fun s => ?_⟩
    rw [D.B.fixingSubgroup_fld]
    show D.B.dec _ s ∈ D.K.G ↔ _
    rw [D.B.dec_apply, D.B.dec₀_eq, ← D.B.toZ.dec_mul_left, one_mul, D.B.toZ.dec_apply, BlockExistence.mem_G 𝔫, ArtinSoluble.toAbsGaloisRat_ofAbsGaloisRat]
  obtain ⟨E, h⟩ := ArtinSoluble.X.PlacesAboveP₂.DoubleCosetPlaces.exists_completionIso fix
  refine ⟨𝒦, d, q, fun s => (fix s).trans (forall_congr' fun a => ?_), _, BlockExistence.IsCompletionAt.of_equiv (K := 𝔫.fld) E h.homeo.continuous⟩
  rw [← D.B.toZ.emb_loc]; exact (D.B.toZ.emb x).injective.eq_iff.symm

theorem conj_mem {K : IntermediateField ℚ Qb} [NumberField K] (emb : Qb →+* PadicAlgCl p) {𝒦 E : PField p}
    (fix : ∀ s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, s ∈ 𝒦.fixingSubgroup ↔ ∀ a : K, s (emb a) = emb a)
    (hE : ∀ (σ : Sh.FieldType₂ K →ₐ[ℚ] PadicAlgCl p) (a : Sh.FieldType₂ K), σ a ∈ E)
    (s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) {y : PadicAlgCl p} (hy : y ∈ 𝒦) : s y ∈ E := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
  intro r hr
  have hc : s⁻¹ * r * s ∈ 𝒦.fixingSubgroup := (fix _).2 fun a => by
    have h1 : r (s (emb a)) = s (emb a) :=
      (IntermediateField.mem_fixingSubgroup_iff E r).1 hr _ (hE (((s.toRingHom.comp (emb.comp K.val.toRingHom)) : Sh.FieldType₂ K →+* PadicAlgCl p).toRatAlgHom) a)
    simp [AlgEquiv.mul_apply, h1]
  have h2 := (IntermediateField.mem_fixingSubgroup_iff 𝒦 _).1 hc y hy
  simp only [AlgEquiv.mul_apply] at h2
  have h3 := congrArg s h2
  simpa using h3

theorem mem_of_mem_localIntegers {K : IntermediateField ℚ Qb} [NumberField K] (emb : Qb →+* PadicAlgCl p) {𝒦 E : PField p}
    (fix : ∀ s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, s ∈ 𝒦.fixingSubgroup ↔ ∀ a : K, s (emb a) = emb a)
    (hE : ∀ (σ : Sh.FieldType₂ K →ₐ[ℚ] PadicAlgCl p) (a : Sh.FieldType₂ K), σ a ∈ E) : ∀ a ∈ NormalClosureIntegers 𝒦, a ∈ E := by
  intro a ha
  have hn : a ∈ IntermediateField.normalClosure ℚ_[p] 𝒦 (PadicAlgCl p) := (Subring.mem_inf.1 ha).1
  suffices h : IntermediateField.normalClosure ℚ_[p] 𝒦 (PadicAlgCl p) ≤ E from h hn
  refine iSup_le fun f => ?_
  rintro _ ⟨y, rfl⟩
  have h1 : (f.liftNormal (PadicAlgCl p)) (y : PadicAlgCl p) = f y := AlgHom.liftNormal_commutes f (PadicAlgCl p) y
  show f y ∈ E
  rw [← h1]
  exact conj_mem emb fix hE (AlgEquiv.ofBijective (f.liftNormal (PadicAlgCl p))
    (Algebra.IsAlgebraic.algHom_bijective _)) y.2

theorem part1 : ExistsWildPlacesOffSet := by
  intro p _ D 𝔫 V
  choose x r e using fun u : EveryFieldAutomorphy.PrimeOutsideSet D => BlockExistence.exists_inducedPlace 𝔫 D.B u.1.2
  choose 𝒦 dim quad fix π c using fun u => exists_isCompletion_inducedPlace D 𝔫 (x u)
  choose ϖ f unif using fun u => exists_isUnif (𝒦 u)
  have : Finite (RankInduction₂.WildPrime D.K) := (ArtinAllFields.Gal.wildLev D.K).finite_primes
  let V' : An.Places p 𝔫.K := {
    ι := EveryFieldAutomorphy.PrimeOutsideSet D, fin := .ofFinite _, 𝒦, dim, quad, π, ϖ, q := _, unif
    pl := ⟨fun u => Sh.FieldType₂.under 𝔫.fld (D.B.toZ.inducedPlace (x u)), fun a b h =>
      Subtype.ext (Subtype.ext ((e a).symm.trans ((BlockExistence.prime_eq 𝔫 h).trans (e b))))⟩
    cont := fun u => (c u).1, onto := fun u => (c u).2, ker := fun u => (c u).3, s := fun u => ArtinAllFields.Gal.up u.1.1 }
  have hpl (u : EveryFieldAutomorphy.PrimeOutsideSet D) : 𝔫.pl u.1.1 0 = Sh.FieldType₂.under 𝔫.fld (D.B.toZ.inducedPlace (x u)) :=
    (congrArg (𝔫.pl · 0) (e u).symm).trans (𝔫.gen_const _ 0)
  refine ⟨V', Equiv.refl _, ?_, fun u => ⟨_, e u, hpl u⟩, fun u => rfl, fun E hE u => mem_of_mem_localIntegers _ (fix u) hE⟩
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨(BlockExistence.isCpl V' u).wild p, fun hw => u.2 ?_⟩
    rw [V.set_eq] at hw
    obtain ⟨P', hP', hP'w⟩ := hw
    exact BlockExistence.mem_V ((D.K.prime_place _).trans ((e u).symm.trans (BlockExistence.prime_eq 𝔫 hP'w.symm))) hP'
  · rintro ⟨hw, hV⟩
    obtain ⟨P, rfl⟩ := ArtinSoluble.C.Zeta.place_surjective_of_field 𝔫.fld w
    have hg : 𝔫.pl (D.K.prime (.ofQ p P)) 0 = Sh.FieldType₂.under 𝔫.fld P := 𝔫.gen_const P 0
    have hwild : ArtinAllFields.Gal.Wild (D.K.prime (.ofQ p P)) := (𝔫.stagePlace_wild _ 0).1.1 (by rw [hg]; exact hw)
    have hnot : (D.K.prime (.ofQ p P)).place ∉ D.V := fun m =>
      hV (by rw [V.set_eq]; exact ⟨P, BlockExistence.mem_V (D.K.prime_place _).symm m, rfl⟩)
    exact ⟨⟨⟨D.K.prime (.ofQ p P), hwild⟩, hnot⟩, (hpl _).symm.trans hg⟩

end ArtinAllFieldsProofs.EfAuto.WildPlacesOffBlock
