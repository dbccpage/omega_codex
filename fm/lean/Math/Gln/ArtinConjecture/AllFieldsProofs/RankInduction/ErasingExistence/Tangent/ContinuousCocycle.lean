import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Tangent.DiagonalCharacters

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingExistenceDerivation
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.LocalErasingSmoothness ArtinAllFieldsProofs.ErasingSubstitution

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O : Type} [CommRing O] [IsScal p O]
variable {𝔠 : Cond F} {𝔭 : Ideal (𝕃 O F n)} (hcl : conditionLocalIdeal O 𝔠 ≤ 𝔭) (hp : 𝔭.IsPrime)
include hp

theorem local_factor : IsLocalHom (Ideal.Quotient.factor hcl) := by
  have : IsCNL (𝕃 O F n ⧸ conditionLocalIdeal O 𝔠) := isCNL_quotient_cloc hcl hp
  have : IsCNL (𝕃 O F n ⧸ 𝔭) := Smo.isCompleteNoetherianLocal_quotient_of_le ((locs_le_cloc_cond 𝔠).trans hcl) le_rfl hp
  exact IsLocalHom.of_surjective _ (Ideal.Quotient.factor_surjective hcl)

theorem chi_res [IsCNL (𝕃 O F n ⧸ 𝔭)] (v : WildPrime F) (j : Fin (n + 1)) (g : Dec v.1) : chi hcl v j g - 1 ∈ maximalIdeal (𝕃 O F n ⧸ 𝔭) := by
  have : Fact (𝔭 ≠ ⊤) := ⟨hp.ne_top⟩
  have := Rep.localMk (K := 𝔭)
  rw [chi_eq, Ideal.Quotient.factor_mk]
  have e : (uL O F n).δ v g j = 1 + Ser.X O (.par (.δ v g j)) := by simp [uL, Loc.of, Par.of]
  rw [e, map_add, map_one, add_sub_cancel_left]
  exact map_nonunit _ _ (Ser.X_mem _)

theorem chi_cont (v : WildPrime F) (j : Fin (n + 1)) : IsCont (𝕃 O F n ⧸ 𝔭) (chi hcl v j) := by
  have : IsCNL (𝕃 O F n ⧸ conditionLocalIdeal O 𝔠) := isCNL_quotient_cloc hcl hp
  have : IsCNL (𝕃 O F n ⧸ 𝔭) := Smo.isCompleteNoetherianLocal_quotient_of_le ((locs_le_cloc_cond 𝔠).trans hcl) le_rfl hp
  have := local_factor hcl hp
  have c := ((isLoc_T hcl hp).chr v j).cont
  have e : chi hcl v j = Ideal.Quotient.factor hcl ∘ fun g => ((uL O F n).map (Ideal.Quotient.mkₐ O (conditionLocalIdeal O (n := n) 𝔠))).δ v g j := by
    funext g; rw [chi_eq]; simp [Loc.map, Par.map, Ideal.Quotient.mkₐ_eq_mk]
  rw [e]
  exact isCont_map_hom _ c

def ratio (v : WildPrime F) (i k : Fin (n + 1)) : Dec v.1 →* 𝕃 O F n ⧸ 𝔭 where
  toFun g := chi hcl v i g * chi hcl v k g⁻¹
  map_one' := by rw [inv_one, chi_one hcl hp, chi_one hcl hp, one_mul]
  map_mul' g h := by
    rw [chi_mul hcl hp, mul_inv_rev, chi_mul hcl hp v k h⁻¹]
    ring

theorem movingEntry_div_mem_contCocycles [IsCNL (𝕃 O F n ⧸ 𝔭)] (v : WildPrime F) {i k : Fin (n + 1)} (hik : i ≠ k)
    {δ : 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠 → 𝕃 O F n ⧸ 𝔭} (hδ : Smo.Der (Ideal.Quotient.factor hcl) δ)
    (hlaw : ∀ g h : Dec v.1, δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v (g * h)).y i k)) =
      chi hcl v i g * δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v h).y i k)) +
        chi hcl v k h * δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i k))) :
    (fun g : Dec v.1 => algebraMap (𝕃 O F n ⧸ 𝔭) (FractionRing (𝕃 O F n ⧸ 𝔭))
      (δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i k)) * chi hcl v k g⁻¹)) ∈
      Z1 (𝕃 O F n ⧸ 𝔭) (FractionRing (𝕃 O F n ⧸ 𝔭)) (ratio hcl hp v i k) := by
  have : IsCNL (𝕃 O F n ⧸ conditionLocalIdeal O 𝔠) := isCNL_quotient_cloc hcl hp
  have := local_factor hcl hp
  refine ⟨fun g h => ?_, ?_⟩
  · rw [← map_mul, ← map_add]
    dsimp only
    congr 1
    rw [hlaw, mul_inv_rev, chi_mul hcl hp v k h⁻¹]
    have ci := chi_inv hcl hp v k h
    simp only [ratio, MonoidHom.coe_mk, OneHom.coe_mk]
    linear_combination (δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i k)) * chi hcl v k g⁻¹) * ci
  · refine IsCont.map ?_ (Algebra.linearMap (𝕃 O F n ⧸ 𝔭) (FractionRing (𝕃 O F n ⧸ 𝔭)))
    refine isCont_mul ?_ ((chi_cont hcl hp v k).comp continuous_inv)
    have c := ((isLoc_T hcl hp).comp v).cont (.y i k)
    have e : (fun g : Dec v.1 => δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i k))) =
        δ ∘ fun g => ElementCoordinate.val (((uL O F n).map (Ideal.Quotient.mkₐ O (conditionLocalIdeal O (n := n) 𝔠))).c v g) (.y i k) := by
      funext g
      simp [Loc.map, El.map, ElementCoordinate.val, Ideal.Quotient.mkₐ_eq_mk, Matrix.sub_apply, Matrix.one_apply_ne hik]
    rw [e]
    exact isCont_der hδ c

omit hp in
def padicIntToQuotient : ℤ_[p] →+* 𝕃 O F n ⧸ 𝔭 := (algebraMap O (𝕃 O F n ⧸ 𝔭)).comp (padicIntHom p O)

theorem not_isEps (av : (uL O F n).Avoids O 1 𝔭) (v : WildPrime F) {i k : Fin (n + 1)} (hik : i ≠ k) :
    ¬ IsEps (padicIntToQuotient (O := O) (F := F) (n := n) (𝔭 := 𝔭)) (ratio hcl hp v i k) (FractionRing (𝕃 O F n ⧸ 𝔭)) := by
  intro h
  obtain ⟨g, hg⟩ := av v hik
  apply hg
  have e := IsFractionRing.injective (𝕃 O F n ⧸ 𝔭) (FractionRing (𝕃 O F n ⧸ 𝔭)) (h g)
  simp only [ratio, MonoidHom.coe_mk, OneHom.coe_mk] at e
  have ci := chi_inv hcl hp v k g
  have e2 : chi hcl v i g = padicIntToQuotient (O := O) (F := F) (n := n) (𝔭 := 𝔭) (F.ε g.1) * chi hcl v k g := by
    rw [← e]; linear_combination (-(chi hcl v i g)) * ci
  rw [chi_eq, chi_eq, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk] at e2
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, e2]
  simp [padicIntToQuotient, epow, Ideal.Quotient.algebraMap_eq]

end ArtinAllFieldsProofs.ErasingExistenceDerivation
