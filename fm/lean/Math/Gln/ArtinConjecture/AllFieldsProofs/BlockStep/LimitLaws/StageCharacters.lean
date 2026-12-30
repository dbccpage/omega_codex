import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitLaws.LastCharacter
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageLimitDictionary
open CategoryTheory ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.EF ArtinAllFields.CyclicPatchedModules
open ArtinAllFields.Cx (part princ IsClassFn IsChar)
variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [ArtinAllFields.IsCoef p W]

theorem nonempty_stageCharacters (C : Ctx F W) {𝔯 : Rings p W} (pos : n ≠ 0) {y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S} (ok : y.Ok)
    (tors : ∀ a, IsOfFinOrder a → y.δ (.last n) a = 1) {a : C.S.H} (ha : a ∈ C.S.U₀) (D : StageUnitBasis C y a) :
    Nonempty (StageCharacters C y D) := by
  obtain ⟨χ', cls, app, inv, spec, ord'⟩ := exists_lastCharacter_eventually_pow_eq_one C (lastCharSectionLift ok tors) (lastCharSectionLift_small ok tors) (lastCharSectionLift_chi ok tors)
  have art_sec : ∀ c, C.S.art (C.S.sec c) = c := fun c => by
    have k := Classical.epsilon_spec (open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Sh ArtinAllFields.CyclicPatchedModules in BaseChange₃.hypU_of_full C.large.toFull).split
    exact k c
  have sunit : ∀ m (z : (ArtinSoluble.Z.K.Af C.D.K)ˣ), ArtinAllFields.Cx.IsSUnit (C.D.lev C.S m) (part (C.D.lev C.S m) z) := fun m z =>
    (FixedFieldPlaces.sunit_iff _).2 fun v hv => by rw [FixedFieldPlaces.lg_part_eq_ite, if_neg hv]
  have ord : ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), ∃ e, C.D.stageCharacter₂ y i (.last n) ^ p ^ e = 1 ∧ χ' i ^ p ^ e = 1 :=
    ArtinAllFields.Pat.eventually_stageUltrafilter_iff.2 (.of_forall fun j => by
      obtain ⟨N, hN⟩ := ord' j
      filter_upwards [hN] with m hm
      obtain ⟨k, hk⟩ := FixedFieldPlaces.exists_chrs_pow_prime_pow_eq_one C.D ok (j, m) (.last n)
      refine ⟨k + N, MonoidHom.ext fun z => ?_, ?_⟩
      · rw [MonoidHom.pow_apply, pow_add, pow_mul, hk, one_pow, MonoidHom.one_apply]
      · rw [pow_add, pow_mul', hm, one_pow])
  exact ⟨⟨χ', cls, inv, fun T m => stageCharacters_of_modulus_le ok tors χ' cls app T m, ord, delta_sub_mem_stageCongruenceIdeal ok tors D χ' spec art_sec sunit⟩⟩

end ArtinAllFieldsProofs.StageLimitDictionary
