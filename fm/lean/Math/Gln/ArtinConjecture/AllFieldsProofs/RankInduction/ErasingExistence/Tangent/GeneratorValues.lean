import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Tangent.ContinuousCocycle
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Surjectivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingExistenceDerivation
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.LocalErasingSmoothness ArtinAllFieldsProofs.ErasingSubstitution Module

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O : Type} [CommRing O] [IsScal p O]
variable {𝔠 : Cond F} {𝔭 : Ideal (𝕃 O F n)} (hcl : conditionLocalIdeal O 𝔠 ≤ 𝔭) (hp : 𝔭.IsPrime)
include hp

theorem ratio_cont [IsCNL (𝕃 O F n ⧸ 𝔭)] (v : WildPrime F) (i k : Fin (n + 1)) :
    IsCont (𝕃 O F n ⧸ 𝔭) (ratio hcl hp v i k) :=
  isCont_mul (chi_cont hcl hp v i) ((chi_cont hcl hp v k).comp continuous_inv)

theorem ratio_res [IsCNL (𝕃 O F n ⧸ 𝔭)] (v : WildPrime F) (i k : Fin (n + 1)) (g : Dec v.1) :
    ratio hcl hp v i k g - 1 ∈ maximalIdeal (𝕃 O F n ⧸ 𝔭) := by
  have e : ratio hcl hp v i k g - 1 = (chi hcl v i g - 1) * chi hcl v k g⁻¹ + (chi hcl v k g⁻¹ - 1) := by
    simp only [ratio, MonoidHom.coe_mk, OneHom.coe_mk]; ring
  rw [e]
  exact add_mem (Ideal.mul_mem_right _ _ (chi_res hcl hp v i g)) (chi_res hcl hp v k g⁻¹)

def gen {v : F.Prime} (L : LocBasis v) (o : Option (Fin (v.place.locDeg F.G + 1))) : Dec v := o.elim L.s L.g

theorem pos_space [IsCNL (𝕃 O F n ⧸ 𝔭)] (av : (uL O F n).Avoids O 1 𝔭) (v : WildPrime F) (L : LocBasis v.1)
    {i k : Fin (n + 1)} (hik : i ≠ k) :
    ∃ S : Submodule (FractionRing (𝕃 O F n ⧸ 𝔭)) (Option (Fin (v.1.place.locDeg F.G + 1)) → FractionRing (𝕃 O F n ⧸ 𝔭)),
      finrank (FractionRing (𝕃 O F n ⧸ 𝔭)) S ≤ v.1.place.locDeg F.G + 1 ∧
      ∀ {δ : 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠 → 𝕃 O F n ⧸ 𝔭} (_ : Smo.Der (Ideal.Quotient.factor hcl) δ)
        (_ : ∀ g h : Dec v.1, δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v (g * h)).y i k)) =
          chi hcl v i g * δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v h).y i k)) +
            chi hcl v k h * δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i k))),
        (fun o => algebraMap (𝕃 O F n ⧸ 𝔭) (FractionRing (𝕃 O F n ⧸ 𝔭))
          (δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v (gen L o)).y i k)))) ∈ S := by
  have : IsLocalRing (𝕃 O F n ⧸ 𝔭) := ArtinSoluble.CA.IsCNL.isLocalRing
  have : AnalyticLocalRing O (𝕃 O F n ⧸ 𝔭) := anal_quotient_of_completeNoetherianLocal
  have hpm : (p : 𝕃 O F n ⧸ 𝔭) ∈ maximalIdeal _ := ArtinAllFieldsProofs.ErasingSubstitution.p_mem O
  obtain ⟨l, hl, hl0⟩ := ArtinAllFieldsProofs.LocalErasingSmoothness.one_pos (κ := FractionRing (𝕃 O F n ⧸ 𝔭)) v.2 L hpm (ratio_cont hcl hp v i k) (ratio_res hcl hp v i k)
    (padicIntToQuotient (O := O) (F := F) (n := n) (𝔭 := 𝔭))
  have lne : l ≠ 0 := fun h => not_isEps hcl hp av v hik (hl0.1 h)
  let sc : (Option (Fin (v.1.place.locDeg F.G + 1)) → (FractionRing (𝕃 O F n ⧸ 𝔭))) →ₗ[(FractionRing (𝕃 O F n ⧸ 𝔭))] (Option (Fin (v.1.place.locDeg F.G + 1)) → (FractionRing (𝕃 O F n ⧸ 𝔭))) :=
    { toFun := fun c o => c o * algebraMap _ (FractionRing (𝕃 O F n ⧸ 𝔭)) (chi hcl v k (gen L o)⁻¹)
      map_add' := fun c c' => funext fun o => by simp [add_mul]
      map_smul' := fun r c => funext fun o => by simp [mul_assoc] }
  have scs : Function.Surjective sc := fun c => ⟨fun o => c o * algebraMap _ (FractionRing (𝕃 O F n ⧸ 𝔭)) (chi hcl v k (gen L o)), funext fun o => by
    show c o * _ * _ = c o
    rw [mul_assoc, ← map_mul, chi_inv hcl hp v k, map_one, mul_one]⟩
  refine ⟨LinearMap.ker (l ∘ₗ sc), ?_, fun {δ} hδ hlaw => ?_⟩
  · have ne : l ∘ₗ sc ≠ 0 := fun h => lne (LinearMap.ext fun c => by
      obtain ⟨c', rfl⟩ := scs c
      exact LinearMap.congr_fun h c')
    have rn := LinearMap.finrank_range_add_finrank_ker (l ∘ₗ sc)
    have r1 : finrank (FractionRing (𝕃 O F n ⧸ 𝔭)) (LinearMap.range (l ∘ₗ sc)) = 1 := by
      have : LinearMap.range (l ∘ₗ sc) = ⊤ := by
        obtain ⟨c, hc⟩ : ∃ c, (l ∘ₗ sc) c ≠ 0 := by
          by_contra h; push Not at h; exact ne (LinearMap.ext h)
        refine eq_top_iff.2 fun x _ => ⟨(x / (l ∘ₗ sc) c) • c, by rw [map_smul, smul_eq_mul]; exact div_mul_cancel₀ x hc⟩
      rw [this, finrank_top, finrank_self]
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_fin] at rn
    omega
  · rw [LinearMap.mem_ker, LinearMap.comp_apply]
    refine (hl _).1 ⟨_, movingEntry_div_mem_contCocycles hcl hp v hik hδ hlaw, ?_, fun j => ?_⟩
    · exact map_mul _ _ _
    · exact map_mul _ _ _

theorem ent_zero_of_gens [IsCNL (𝕃 O F n ⧸ 𝔭)] (v : WildPrime F) (L : LocBasis v.1) {i k : Fin (n + 1)} (hik : i ≠ k)
    {δ : 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠 → 𝕃 O F n ⧸ 𝔭} (hδ : Smo.Der (Ideal.Quotient.factor hcl) δ)
    (hlaw : ∀ g h : Dec v.1, δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v (g * h)).y i k)) =
      chi hcl v i g * δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v h).y i k)) +
        chi hcl v k h * δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i k)))
    (hs : δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v L.s).y i k)) = 0)
    (hg : ∀ j, δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v (L.g j)).y i k)) = 0) (g : Dec v.1) :
    δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i k)) = 0 := by
  have : IsLocalRing (𝕃 O F n ⧸ 𝔭) := ArtinSoluble.CA.IsCNL.isLocalRing
  have : AnalyticLocalRing O (𝕃 O F n ⧸ 𝔭) := anal_quotient_of_completeNoetherianLocal
  have hpm : (p : 𝕃 O F n ⧸ 𝔭) ∈ maximalIdeal _ := ArtinAllFieldsProofs.ErasingSubstitution.p_mem O
  have z := ArtinAllFieldsProofs.LocalErasingSmoothness.eq_zero_of_gens (κ := FractionRing (𝕃 O F n ⧸ 𝔭)) L hpm (ratio_cont hcl hp v i k)
    (ratio_res hcl hp v i k) (movingEntry_div_mem_contCocycles hcl hp v hik hδ hlaw) (by simp [hs]) (fun j => by simp [hg j])
  have e := congrFun z g
  simp only [Pi.zero_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at e
  have ci := chi_inv hcl hp v k g
  calc δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i k))
      = δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i k)) * chi hcl v k g⁻¹ * chi hcl v k g := by
        linear_combination (-(δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i k)))) * ci
    _ = 0 := by rw [e, zero_mul]

omit [IsScal p O] hp in
theorem gen_injective {v : F.Prime} (L : LocBasis v) : Function.Injective (gen L) := by
  have ls (t) : L.l t L.s = 1 := (L.tors L.s).1 L.s_mem t
  have lg (t u) : L.l t (L.g u) = Multiplicative.ofAdd (if t = u then (1 : ℤ_[p]) else 0) := L.dual t u
  have ne1 : Multiplicative.ofAdd (1 : ℤ_[p]) ≠ 1 := fun h => one_ne_zero (Multiplicative.ofAdd.injective (h.trans ofAdd_zero.symm))
  rintro (_ | a) (_ | b) h
  · rfl
  · exfalso; have := congrArg (L.l b) h; simp only [gen, Option.elim] at this
    rw [ls, lg, if_pos rfl] at this; exact ne1 this.symm
  · exfalso; have := congrArg (L.l a) h; simp only [gen, Option.elim] at this
    rw [ls, lg, if_pos rfl] at this; exact ne1 this
  · have := congrArg (L.l a) h; simp only [gen, Option.elim] at this
    rw [lg, lg, if_pos rfl] at this
    by_contra hab
    have hab' : a ≠ b := fun e => hab (by rw [e])
    rw [if_neg hab'] at this
    exact ne1 (this.trans ofAdd_zero)

end ArtinAllFieldsProofs.ErasingExistenceDerivation
