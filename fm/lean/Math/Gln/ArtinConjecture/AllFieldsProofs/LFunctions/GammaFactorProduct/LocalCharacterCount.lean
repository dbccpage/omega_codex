import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.LocalCharacterCountStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.SmoothPartNorm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology ArtinAllFieldsProofs.Z
open scoped Classical
namespace ArtinAllFieldsLemmas.LocalNormCharacterCount

variable {K : Type} [Field K] [NumberField K] {K₁ : Type} [Field K₁] [NumberField K₁] [Algebra K K₁]
variable {Q : FinitePlaceType K₁} {w : FinitePlaceType K}

theorem norm_ne_zero (h : Over K K₁ Q w) {x : Q.adicCompletion K₁} (hx : x ≠ 0) :
    locNorm K K₁ Q w x ≠ 0 := by
  obtain ⟨y, hy, hy'⟩ : ∃ y : (FiniteAdeles₆ K₁)ˣ, y.val Q = x ∧ ∀ Q', Q' ≠ Q → y.val Q' = 1 :=
    ⟨ArtinAllFieldsLemmas.KatzArtinCriticality.glue {Q} fun Q' => if e : Q' = Q then e ▸ Units.mk0 x hx else 1,
      by simp [ArtinAllFieldsLemmas.KatzArtinCriticality.glue_apply],
      fun Q' e => by simp [ArtinAllFieldsLemmas.KatzArtinCriticality.glue_apply, e]⟩
  exact hy ▸ ArtinAllFieldsLemmas.SmoothPartLocalNorm.locNorm_ne_zero h hy'

theorem eventually_mem (w : FinitePlaceType K) {H : Subgroup (w.adicCompletion K)ˣ} (hH : H.index ≠ 0) :
    ∀ᶠ x in 𝓝 (1 : w.adicCompletion K), ∃ u ∈ H, (u : w.adicCompletion K) = x := by
  let _ : NontriviallyNormedField (w.adicCompletion K) := Valued.toNontriviallyNormedField _ _
  have : CharZero (w.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (w.adicCompletion K)).injective
  have e := (hasStrictDerivAt_pow H.index (1 : w.adicCompletion K)).map_nhds_eq (by simpa using hH)
  rw [one_pow] at e
  rw [← e, eventually_map]
  filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : w.adicCompletion K) ≠ 0)] with x hx
  exact ⟨Units.mk0 x hx ^ H.index, H.pow_index_mem _, by simp⟩

def equiv (h : Over K K₁ Q w) (hI : (ArtinAllFieldsProofs.Z.B.locNormGroup K K₁ Q w).index ≠ 0) :
    {β : w.adicCompletion K → ℂ // ArtinAllFieldsProofs.Z.B.IsLocalQuasiCharacter w β ∧ β 0 = 0 ∧ ∀ x, x ≠ 0 → β (locNorm K K₁ Q w x) = 1} ≃
      ((w.adicCompletion K)ˣ ⧸ ArtinAllFieldsProofs.Z.B.locNormGroup K K₁ Q w →* ℂˣ) where
  toFun β := QuotientGroup.lift _
    { toFun := fun u => Units.mk0 (β.1 u) (β.2.1.2.1 _ u.ne_zero)
      map_one' := Units.ext <| by
        have m := β.2.1.1 1 1 one_ne_zero one_ne_zero
        rw [one_mul] at m
        simpa using (mul_eq_right₀ (β.2.1.2.1 1 one_ne_zero)).1 m.symm
      map_mul' := fun u v => Units.ext <| by simpa using β.2.1.1 u v u.ne_zero v.ne_zero }
    (by
      rw [ArtinAllFieldsProofs.Z.B.locNormGroup, Subgroup.closure_le]
      rintro u ⟨x, hx, e⟩
      exact Units.ext <| by simpa [← e] using β.2.2.2 x hx)
  invFun χ := ⟨fun x => if hx : x = 0 then 0 else (χ (Units.mk0 x hx) : ℂˣ), by
    refine ⟨⟨fun x y hx hy => ?_, fun x hx => ?_, ?_⟩, dif_pos rfl, fun x hx => ?_⟩ <;> beta_reduce
    · rw [dif_neg (mul_ne_zero hx hy), dif_neg hx, dif_neg hy, Units.mk0_mul, QuotientGroup.mk_mul, map_mul,
        Units.val_mul]
    · rw [dif_neg hx]; exact Units.ne_zero _
    · filter_upwards [eventually_mem w hI] with x hx
      obtain ⟨u, hu, rfl⟩ := hx
      rw [dif_neg u.ne_zero, Units.mk0_val, (QuotientGroup.eq_one_iff u).2 hu, map_one, Units.val_one]
    · rw [dif_neg (norm_ne_zero h hx), (QuotientGroup.eq_one_iff _).2 ?_, map_one, Units.val_one]
      exact Subgroup.subset_closure ⟨x, hx, rfl⟩⟩
  left_inv β := Subtype.ext <| funext fun x => by
    by_cases hx : x = 0
    · subst hx; simp [β.2.2.1]
    · simp [hx]
  right_inv χ := MonoidHom.ext fun g => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g
    exact Units.ext <| by simp

theorem card_chars (h : Over K K₁ Q w) (hI : (ArtinAllFieldsProofs.Z.B.locNormGroup K K₁ Q w).index ≠ 0) :
    Nat.card {β : w.adicCompletion K → ℂ // ArtinAllFieldsProofs.Z.B.IsLocalQuasiCharacter w β ∧ β 0 = 0 ∧ ∀ x, x ≠ 0 → β (locNorm K K₁ Q w x) = 1} =
      (ArtinAllFieldsProofs.Z.B.locNormGroup K K₁ Q w).index := by
  have : Finite ((w.adicCompletion K)ˣ ⧸ ArtinAllFieldsProofs.Z.B.locNormGroup K K₁ Q w) := Nat.finite_of_card_ne_zero hI
  rw [Nat.card_congr (equiv h hI), Subgroup.index]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ ℂ

theorem card_over [IsGalois K K₁] (h : Over K K₁ Q w) :
    Q.asIdeal.ramificationIdx (𝓞 K) * Q.asIdeal.inertiaDeg (𝓞 K) * Nat.card {Q' : FinitePlaceType K₁ // Over K K₁ Q' w} =
      Module.finrank K K₁ := by
  have : Q.asIdeal.LiesOver w.asIdeal := ⟨h.symm⟩
  let e : {Q' : FinitePlaceType K₁ // Over K K₁ Q' w} ≃ (w.asIdeal.primesOver (𝓞 K₁) : Set (Ideal (𝓞 K₁))) :=
    { toFun := fun Q' => ⟨Q'.1.asIdeal, Q'.1.isPrime, ⟨Q'.2.symm⟩⟩
      invFun := fun P => ⟨⟨P.1, P.2.1, Ideal.ne_bot_of_mem_primesOver w.ne_bot P.2⟩, P.2.2.over.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_coe_set_eq, ← IsGalois.card_aut_eq_finrank K K₁,
    ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn w.asIdeal (𝓞 K₁) (K₁ ≃ₐ[K] K₁),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ Q.asIdeal (K₁ ≃ₐ[K] K₁),
    Ideal.inertiaDegIn_eq_inertiaDeg _ Q.asIdeal (K₁ ≃ₐ[K] K₁)]
  ring

end ArtinAllFieldsLemmas.LocalNormCharacterCount

open ArtinAllFieldsLemmas.LocalNormCharacterCount in
theorem ArtinAllFieldsProofs.Z.B.headBetaCount_holds : ArtinAllFieldsProofs.Z.B.HeadBetaCount := by
  unfold ArtinAllFieldsProofs.Z.B.HeadBetaCount
  intro hI K _ _ K₁ _ _ _ hab Q w h
  have : IsGalois K K₁ := hab.1
  have e := card_over h
  have i := hI K K₁ hab Q w h
  have ne : (ArtinAllFieldsProofs.Z.B.locNormGroup K K₁ Q w).index ≠ 0 := fun z => by
    rw [← i, z, zero_mul] at e
    exact Module.finrank_pos.ne e
  rw [card_chars h ne, i, e]
