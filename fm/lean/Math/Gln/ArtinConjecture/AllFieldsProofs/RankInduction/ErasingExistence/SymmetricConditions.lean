import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalErasing.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Main

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.LocalErasingSmoothness
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O : Type} [CommRing O] [IsScal p O]

open scoped ArtinAllFields.EF.Smo in
theorem smooth_erase_of_sym (H : ArtinAllFieldsProofs.ErasingExistenceDerivation.ExistHalfGoalSym (F := F) (n := n) O) (𝔠 : Cond F) (hS : ArtinAllFieldsProofs.ErasingExistenceDerivation.Sym (n := n) 𝔠)
    (hv : 𝔠.Valid n) (f1 : F.F1)
    (Z : WildPrime F → Set ℕ) (hZ : ∀ v ∈ 𝔠.tie, Z v ⊆ {n / 2} ∨ Z v = .univ) {𝔭 : Ideal (𝕃 O F n)} (q : 𝔭.IsPrime)
    (l : conditionLocalIdeal O 𝔠 ≤ 𝔭) (av : (uL O F n).Avoids O 1 𝔭) :
    SmoothAt ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O) (conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }) (conditionLocalIdeal O 𝔠) 𝔭 := by
  let L : ∀ v : WildPrime F, LocBasis v.1 := fun v => Classical.choice (nonempty_locBasis f1 v.2)
  set g := (ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O with hg
  have hle := le_comap 𝔠 hv Z hZ q l
  have : IsCNL (𝕃 O F n ⧸ conditionLocalIdeal O 𝔠) := isCNL_quotient_conditionLocalIdeal 𝔠 q l
  have cnl' : IsCNL (𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }) :=
    Smo.isCompleteNoetherianLocal_quotient_of_le le_sup_left (hle.trans (Ideal.comap_mono l)) (q.comap g)
  have fin : (erasedVars (n := n) L 𝔠 Z).Finite :=
    (ArtinAllFieldsProofs.ErasingSubstitution.finite_gen L).subset (by rintro _ ⟨v, g', i, k, rfl, -, h⟩; exact h)
  have := fin.to_subtype
  let var : Fin (Nat.card (erasedVars (n := n) L 𝔠 Z)) ≃ erasedVars (n := n) L 𝔠 Z := (Finite.equivFin _).symm
  have : IsLocalHom (Ideal.Quotient.mk (conditionLocalIdeal (n := n) O 𝔠)) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk (conditionLocalIdeal (n := n) O { 𝔠 with cut := 𝔠.cut ⊔ Z })) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨π, hC, hX⟩ := Smo.ev (Ideal.quotientMap (conditionLocalIdeal O 𝔠) g.toRingHom hle) (maximalIdeal _)
    (fun i => Ideal.Quotient.mk (conditionLocalIdeal (n := n) O 𝔠) (Ser.X O (var i).1)) fun i => map_nonunit _ _ (Ser.X_mem _)
  have key (b : {b : LCo F n // ArtinAllFieldsProofs.ErasingSubstitution.IsGen L b}) : ∃ y ∈ maximalIdeal (Smo.PS (Nat.card (erasedVars (n := n) L 𝔠 Z))
      (𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z })), π y = Ideal.Quotient.mk (conditionLocalIdeal (n := n) O 𝔠) (Ser.X O b.1) := by
    rcases gen_cases (O := O) L 𝔠 hv Z hZ b.1 b.2 with h | h | h | ⟨b', hb', h⟩
    · refine ⟨MvPowerSeries.X (var.symm ⟨_, h⟩), ps_mem (by rw [MvPowerSeries.constantCoeff_X]; exact zero_mem _), ?_⟩
      rw [hX, Equiv.apply_symm_apply]
    · refine ⟨MvPowerSeries.C (Ideal.Quotient.mk _ (Ser.X O b.1)), ps_mem (by rw [MvPowerSeries.constantCoeff_C]; exact map_nonunit _ _ (Ser.X_mem _)), ?_⟩
      rw [hC]
      show Ideal.Quotient.mk _ (g (Ser.X O b.1)) = _
      rw [hg, ArtinAllFieldsProofs.ErasingSubstitution.erase_X, h]
    · exact ⟨0, zero_mem _, by rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]; exact h⟩
    · refine ⟨MvPowerSeries.X (var.symm ⟨b', hb'⟩), ps_mem (by rw [MvPowerSeries.constantCoeff_X]; exact zero_mem _), ?_⟩
      rw [hX, Equiv.apply_symm_apply]
      exact (Ideal.Quotient.eq.2 h).symm
  choose G hG hπG using key
  have := alg_local_ps (O := O) (conditionLocalIdeal (n := n) O { 𝔠 with cut := 𝔠.cut ⊔ Z }) (Nat.card (erasedVars (n := n) L 𝔠 Z))
  have := alg_local (O := O) (conditionLocalIdeal (n := n) O 𝔠)
  have com : ∀ r : O, π (algebraMap O (Smo.PS (Nat.card (erasedVars (n := n) L 𝔠 Z))
      (𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z })) r) = algebraMap O (𝕃 O F n ⧸ conditionLocalIdeal O 𝔠) r := fun r => by
    rw [MvPowerSeries.algebraMap_apply, hC, ← Ideal.Quotient.mk_algebraMap]
    show Ideal.Quotient.mk (conditionLocalIdeal (n := n) O 𝔠) (g (algebraMap O _ r)) = _
    rw [g.commutes, Ideal.Quotient.mk_algebraMap]
  let π' : Smo.PS (Nat.card (erasedVars (n := n) L 𝔠 Z)) (𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }) →ₐ[O]
      𝕃 O F n ⧸ conditionLocalIdeal O 𝔠 := { π with commutes' := com }
  let T := {b : LCo F n | ArtinAllFieldsProofs.ErasingSubstitution.IsGen L b}
  have : Finite T := (ArtinAllFieldsProofs.ErasingSubstitution.finite_gen L).to_subtype
  have : IsCNL (𝕃 O F n ⧸ (locs O F n ⊔ 𝔠.ideal O (uL O F n))) := isCNL_quotient_conditionLocalIdeal 𝔠 q l
  have sT := ArtinAllFieldsProofs.ErasingSubstitution.surjective_of_set (O := O) L (le_sup_left : locs O F n ≤ conditionLocalIdeal O 𝔠) T fun b hb => .inl hb
  have : IsLocalHom (Ideal.Quotient.mkₐ O (conditionLocalIdeal (n := n) O 𝔠)) :=
    ⟨fun x hx => IsLocalHom.map_nonunit (f := Ideal.Quotient.mk (conditionLocalIdeal (n := n) O 𝔠)) x hx⟩
  have : IsLocalHom ((Ideal.Quotient.mkₐ O (conditionLocalIdeal (n := n) O 𝔠)).comp (ArtinAllFieldsProofs.ErasingSubstitution.variableInclusion O T)) := Rep.local_comp _ _
  have eq : (Ideal.Quotient.mkₐ O (conditionLocalIdeal (n := n) O 𝔠)).comp (ArtinAllFieldsProofs.ErasingSubstitution.variableInclusion O T) = π'.comp (Ser.ev O G) := by
    refine Ser.hom_ext _ _ fun b => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ArtinAllFieldsProofs.ErasingSubstitution.variableInclusion_X, Ser.ev_X hG]
    exact (hπG b).symm
  have surj : Function.Surjective π := fun u => by
    obtain ⟨x, rfl⟩ := sT u
    exact ⟨Ser.ev O G x, (congrArg (fun φ => φ x) eq).symm⟩
  obtain ⟨c, e, d, he, hk, hdet⟩ := H L 𝔠 hv hS f1 Z hZ 𝔭 q l av hle _ var π hC hX
  exact ⟨cnl', q, l, hle, _, c, π, e, d, surj, RingHom.ext hC, he, hk, hdet⟩


end ArtinAllFieldsProofs.LocalErasingSmoothness

namespace ArtinAllFieldsProofs.ErasingExistenceDerivation
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.LocalErasingSmoothness

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O : Type} [CommRing O] [IsScal p O]

theorem smooth_erase_glue (HS : SymGoal (F := F) (n := n) O) (H : ExistHalfGoalSym (F := F) (n := n) O) (𝔠 : Cond F)
    (hv : 𝔠.Valid n) (f1 : F.F1) (Z : WildPrime F → Set ℕ) (hZ : ∀ v ∈ 𝔠.tie, Z v ⊆ {n / 2} ∨ Z v = .univ)
    {𝔭 : Ideal (𝕃 O F n)} (q : 𝔭.IsPrime) (l : conditionLocalIdeal O 𝔠 ≤ 𝔭) (av : (uL O F n).Avoids O 1 𝔭) :
    SmoothAt ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O) (conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }) (conditionLocalIdeal O 𝔠) 𝔭 := by
  obtain ⟨𝔠s, hvs, ht, hs, e1, e2⟩ := HS 𝔠 hv
  have hZs : ∀ v ∈ 𝔠s.tie, Z v ⊆ {n / 2} ∨ Z v = .univ := by rw [ht]; exact hZ
  have := smooth_erase_of_sym H 𝔠s hs hvs f1 Z hZs q (e1 ▸ l) av
  rwa [e1, e2 Z] at this

end ArtinAllFieldsProofs.ErasingExistenceDerivation
