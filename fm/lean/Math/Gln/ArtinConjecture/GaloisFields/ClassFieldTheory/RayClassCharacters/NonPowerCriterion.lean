import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RayClassCharacters.PowerIndex
set_option autoImplicit false
noncomputable section
open ArtinSoluble ArtinGalois.ReciprocityTheoremAssembly
open scoped NumberField

namespace ArtinGaloisProofs.RayClassCharacter
open CharactersWithLocalConditions (Fld Gal)
open IsDedekindDomain

section Galois
variable {k : Fld} [NumberField k]

omit [NumberField k] in
theorem le_Gal_sup_adjoin {H : Subgroup GQ} (hk : H ≤ Gal k) {y0 : Qb} (hy : ∀ g ∈ H, g y0 = y0) :
    H ≤ Gal (k ⊔ IntermediateField.adjoin ℚ {y0}) := by
  intro g hg
  have hle : k ⊔ IntermediateField.adjoin ℚ {y0} ≤ IntermediateField.fixedField H := by
    refine sup_le (fun z hz => ?_) ?_
    · rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      exact CharactersWithLocalConditions.mem_Gal.1 (hk hσ) z hz
    · rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
      exact hy
  exact CharactersWithLocalConditions.mem_Gal.2 fun z hz => (IntermediateField.mem_fixedField_iff _ _).1 (hle hz) g hg

theorem exists_local_of_fixed (v : QPlace) {y0 : Qb} (hy : ∀ g ∈ CharactersWithLocalConditions.Dec v.ideal ⊓ Gal k, g y0 = y0) :
    ∃ t : (rayClassPrimeUnderPlace k v).adicCompletion k, ∀ (j : ℕ) (d : k),
      y0 ^ j = (d : Qb) ↔ t ^ j = algebraMap k ((rayClassPrimeUnderPlace k v).adicCompletion k) d := by
  set M : Fld := k ⊔ IntermediateField.adjoin ℚ {y0} with hMdef
  have hfd : FiniteDimensional ℚ M := by
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {y0}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y0)
    exact IntermediateField.finiteDimensional_sup _ _
  have : NumberField M := { to_finiteDimensional := hfd }
  have hkM : k ≤ M := le_sup_left
  have hyM : y0 ∈ M := (le_sup_right : IntermediateField.adjoin ℚ {y0} ≤ M) (IntermediateField.mem_adjoin_simple_self ℚ y0)
  have hLe : (ArtinSoluble.Brauer.Artin.pt k v).IsLocalExtension (ArtinSoluble.Brauer.Artin.pt M v) := ⟨hkM, rfl⟩
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext _ _ hLe
  have hDle : (ArtinSoluble.Brauer.Artin.pt k v).D ≤ (ArtinSoluble.Brauer.Artin.pt M v).D := fun g hg =>
    ⟨hg.1, le_Gal_sup_adjoin inf_le_right hy hg⟩
  obtain ⟨hgal, r, hrs, hr1, -⟩ := ClassFieldsTheory.locGal _ _ hLe
    (fun g hg h hh => mul_mem (mul_mem (hDle hg) hh) (inv_mem (hDle hg))) f hf
  let _ := f.toAlgebra
  have hall : ∀ σ : (ArtinSoluble.Brauer.Artin.pt M v).K ≃ₐ[(ArtinSoluble.Brauer.Artin.pt k v).K] (ArtinSoluble.Brauer.Artin.pt M v).K,
      σ = 1 := fun σ => by
    obtain ⟨g, rfl⟩ := hrs σ
    exact (hr1 g).2 (hDle g.2)
  have hz : algebraMap M (ArtinSoluble.Brauer.Artin.pt M v).K ⟨y0, hyM⟩ ∈
      (⊥ : IntermediateField (ArtinSoluble.Brauer.Artin.pt k v).K (ArtinSoluble.Brauer.Artin.pt M v).K) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField _ _)]
    rintro ⟨σ, -⟩
    show σ _ = _
    rw [hall σ]
    rfl
  obtain ⟨t, ht⟩ := IntermediateField.mem_bot.1 hz
  refine ⟨t, fun j d => ?_⟩
  have hfd' : f (algebraMap k _ d) = algebraMap M (ArtinSoluble.Brauer.Artin.pt M v).K ⟨d, hkM d.2⟩ := hf.2 d _ rfl
  have hft : f t = algebraMap M (ArtinSoluble.Brauer.Artin.pt M v).K ⟨y0, hyM⟩ := ht
  have inj1 : Function.Injective (algebraMap M (ArtinSoluble.Brauer.Artin.pt M v).K) := (algebraMap M _).injective
  calc y0 ^ j = (d : Qb) ↔ (⟨y0, hyM⟩ : M) ^ j = ⟨d, hkM d.2⟩ := by
        rw [Subtype.ext_iff, SubmonoidClass.coe_pow]
    _ ↔ algebraMap M _ ((⟨y0, hyM⟩ : M) ^ j) = algebraMap M (ArtinSoluble.Brauer.Artin.pt M v).K ⟨d, hkM d.2⟩ :=
        inj1.eq_iff.symm
    _ ↔ f (t ^ j) = f (algebraMap k _ d) := by rw [map_pow, map_pow, hft, hfd']
    _ ↔ t ^ j = algebraMap k ((rayClassPrimeUnderPlace k v).adicCompletion k) d := f.injective.eq_iff

theorem primitive_local (v : QPlace) {m : ℕ} {ζ : Qb} (hζ : IsPrimitiveRoot ζ m)
    (hfix : ∀ g ∈ CharactersWithLocalConditions.Dec v.ideal ⊓ Gal k, g ζ = ζ) :
    ∃ t : (rayClassPrimeUnderPlace k v).adicCompletion k, IsPrimitiveRoot t m := by
  obtain ⟨t, ht⟩ := exists_local_of_fixed v hfix
  refine ⟨t, ⟨?_, fun j hj => ?_⟩⟩
  · have := (ht m 1).1 (by rw [hζ.pow_eq_one]; rfl)
    rwa [map_one] at this
  · refine hζ.dvd_of_pow_eq_one j ?_
    have := (ht j 1).2 (by rw [hj, map_one])
    rw [this]; rfl

theorem pow_mem_of_fixed (v : QPlace) {m : ℕ} (hm : 0 < m) {c : kˣ} {y0 : Qb} (hy0 : y0 ^ m = ((c : k) : Qb))
    (hfix : ∀ g ∈ CharactersWithLocalConditions.Dec v.ideal ⊓ Gal k, g y0 = y0) : ArtinGaloisProofs.RayClassCharacter.gl (rayClassPrimeUnderPlace k v) c ∈ LocalPowerSubgroup (rayClassPrimeUnderPlace k v) m := by
  obtain ⟨t, ht⟩ := exists_local_of_fixed v hfix
  have htm := (ht m c).1 hy0
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at htm
    exact c.ne_zero ((algebraMap k _).injective (htm.symm.trans (map_zero _).symm))
  exact ⟨Units.mk0 t ht0, Units.ext (by simpa using htm)⟩

theorem isExt_id (v : QPlace) :
    (ArtinSoluble.Brauer.Artin.pt k v).IsExt (ArtinSoluble.Brauer.Artin.pt k v) (RingHom.id _) :=
  ⟨continuous_id, fun a b h => by rw [show a = b from Subtype.ext h]; rfl⟩

theorem not_pow_of_moved (v : QPlace) {p : ℕ} (hp : p.Prime) {x : kˣ}
    (hmov : ∃ σ ∈ CharactersWithLocalConditions.Dec v.ideal ⊓ Gal k, ∃ y : Qb, y ^ p = ((x : k) : Qb) ∧ σ y ≠ y)
    (hroots : ∀ σ ∈ CharactersWithLocalConditions.Dec v.ideal ⊓ Gal k, ∀ ζ : Qb, ζ ^ p = 1 → σ ζ = ζ) :
    ArtinGaloisProofs.RayClassCharacter.gl (rayClassPrimeUnderPlace k v) x ∉ LocalPowerSubgroup (rayClassPrimeUnderPlace k v) p := by
  rintro ⟨z, hz⟩
  have hz' : (z : (rayClassPrimeUnderPlace k v).adicCompletion k) ^ p = algebraMap k _ (x : k) := by
    have := congrArg Units.val hz
    simpa using this
  obtain ⟨b, hb, hbx⟩ := ArtinSoluble.Brauer.Artin.hensel (L := k) (n := p) hp.pos ⟨le_rfl, rfl⟩ (isExt_id v) x
    (z : (rayClassPrimeUnderPlace k v).adicCompletion k) hz'
  obtain ⟨σ, hσ, y, hy, hne⟩ := hmov
  have hbp : b.val ^ p = ((x : k) : Qb) := by
    have := congrArg ArtinSoluble.Brauer.Gm.val hbx
    simpa using this
  have hb0 : b.val ≠ 0 := b.val_ne
  have hσb : σ b.val = b.val := by
    have := congrArg ArtinSoluble.Brauer.Gm.val (hb σ hσ)
    simpa using this
  have hζ : (y / b.val) ^ p = 1 := by rw [div_pow, hy, hbp, div_self]; simp
  have := hroots σ hσ _ hζ
  apply hne
  have e : y = (y / b.val) * b.val := by field_simp
  rw [e, map_mul, this, hσb]

end Galois
end ArtinGaloisProofs.RayClassCharacter
