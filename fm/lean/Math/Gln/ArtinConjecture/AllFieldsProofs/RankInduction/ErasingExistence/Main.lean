import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.PresentationCriterion
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Surjectivity
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Tangent.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingExistenceDerivation
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.LocalErasingSmoothness

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}

theorem existHalfGoal_of (O : Type) [CommRing O] [IsScal p O] (hCnt : CountGoal (F := F) (n := n) O)
    (hTan : TanGoal (F := F) (n := n) O) : ExistHalfGoal (F := F) (n := n) O := by
  intro L 𝔠 hv f1 Z hZ 𝔭 hp hcl av hle a var π hπC hπX
  have := hp
  have : IsCNL (𝕃 O F n ⧸ conditionLocalIdeal O 𝔠) := isCNL_quotient_cloc hcl hp
  have : IsCNL (𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }) :=
    isCNL_quotient_cloc (hle.trans (Ideal.comap_mono hcl)) (hp.comap _)
  have : IsCNL (𝕃 O F n ⧸ 𝔭) := Smo.isCompleteNoetherianLocal_quotient_of_le ((locs_le_cloc_cond 𝔠).trans hcl) le_rfl hp
  let φ : 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠 →+* 𝕃 O F n ⧸ 𝔭 := Ideal.Quotient.factor hcl
  have sφ : Function.Surjective φ := Ideal.Quotient.factor_surjective hcl
  have hk : RingHom.ker φ = 𝔭.map (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠)) := Ideal.Quotient.factor_ker hcl
  have : (𝔭.map (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠))).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hcl
  have s := pi_surjective L 𝔠 hv Z hZ 𝔭 hp hcl hle a var π hπC hπX
  obtain ⟨c, e, hc, he, hK⟩ := hCnt L 𝔠 hv f1 Z hZ 𝔭 hp hcl av hle a var π hπC hπX
  have tan := hTan L 𝔠 hv f1 Z hZ 𝔭 hcl av hle a var π hπC hπX
  have tan' : Module.finrank (FractionRing (𝕃 O F n ⧸ 𝔭))
      (Submodule.span (FractionRing (𝕃 O F n ⧸ 𝔭)) (tanVecs (φ.comp π) (RingHom.ker π))) + nPos (n := n) 𝔠 Z ≤ a := tan
  refine of_weak_pres (𝔭 := 𝔭.map (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠))) sφ hk π s ?_
  intro l hl
  have hs : ∀ x ∈ RingHom.ker π, ∃ v, (φ.comp π) v ≠ 0 ∧ v * x ∈ Ideal.span (Set.range e) := by
    intro x hx
    obtain ⟨v, hv, m⟩ := Smo.sat_iff.1 (hK hx)
    refine ⟨v, fun h0 => hv ?_, m⟩
    rw [Ideal.mem_comap, ← hk]; exact h0
  obtain ⟨u, hu, d, hd, hdC, hdK⟩ := conormal (φ.comp π) (RingHom.ker π)
    (fun x hx => by rw [RingHom.comp_apply, RingHom.mem_ker.1 hx, map_zero]) e (fun j => he j) hs
    (by omega) l hl
  exact ⟨u, hu, d, hd, hdC, fun x hx => hdK x hx⟩

def ExistHalfGoalSym (O : Type) [CommRing O] [IsScal p O] : Prop :=
  ∀ (L : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (_ : 𝔠.Valid n) (_ : Sym (n := n) 𝔠) (_ : F.F1) (Z : WildPrime F → Set ℕ)
    (_ : ∀ v ∈ 𝔠.tie, Z v ⊆ {n / 2} ∨ Z v = .univ) (𝔭 : Ideal (𝕃 O F n)) (_ : 𝔭.IsPrime) (_ : conditionLocalIdeal O 𝔠 ≤ 𝔭)
    (_ : (uL O F n).Avoids O 1 𝔭) (hle : conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z } ≤ (conditionLocalIdeal O 𝔠).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O)),
    ExistHalf O L 𝔠 Z 𝔭 hle

theorem existHalfGoalSym_of (O : Type) [CommRing O] [IsScal p O] (hCnt : CountGoalSym (F := F) (n := n) O)
    (hTan : TanGoal (F := F) (n := n) O) : ExistHalfGoalSym (F := F) (n := n) O := by
  intro L 𝔠 hv hsym f1 Z hZ 𝔭 hp hcl av hle a var π hπC hπX
  have := hp
  have : IsCNL (𝕃 O F n ⧸ conditionLocalIdeal O 𝔠) := isCNL_quotient_cloc hcl hp
  have : IsCNL (𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }) :=
    isCNL_quotient_cloc (hle.trans (Ideal.comap_mono hcl)) (hp.comap _)
  have : IsCNL (𝕃 O F n ⧸ 𝔭) := Smo.isCompleteNoetherianLocal_quotient_of_le ((locs_le_cloc_cond 𝔠).trans hcl) le_rfl hp
  let φ : 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠 →+* 𝕃 O F n ⧸ 𝔭 := Ideal.Quotient.factor hcl
  have sφ : Function.Surjective φ := Ideal.Quotient.factor_surjective hcl
  have hk : RingHom.ker φ = 𝔭.map (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠)) := Ideal.Quotient.factor_ker hcl
  have : (𝔭.map (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠))).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hcl
  have s := pi_surjective L 𝔠 hv Z hZ 𝔭 hp hcl hle a var π hπC hπX
  obtain ⟨c, e, hc, he, hK⟩ := hCnt L 𝔠 hv hsym f1 Z hZ 𝔭 hp hcl av hle a var π hπC hπX
  have tan := hTan L 𝔠 hv f1 Z hZ 𝔭 hcl av hle a var π hπC hπX
  have tan' : Module.finrank (FractionRing (𝕃 O F n ⧸ 𝔭))
      (Submodule.span (FractionRing (𝕃 O F n ⧸ 𝔭)) (tanVecs (φ.comp π) (RingHom.ker π))) + nPos (n := n) 𝔠 Z ≤ a := tan
  refine of_weak_pres (𝔭 := 𝔭.map (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠))) sφ hk π s ?_
  intro l hl
  have hs : ∀ x ∈ RingHom.ker π, ∃ v, (φ.comp π) v ≠ 0 ∧ v * x ∈ Ideal.span (Set.range e) := by
    intro x hx
    obtain ⟨v, hv, m⟩ := Smo.sat_iff.1 (hK hx)
    refine ⟨v, fun h0 => hv ?_, m⟩
    rw [Ideal.mem_comap, ← hk]; exact h0
  obtain ⟨u, hu, d, hd, hdC, hdK⟩ := conormal (φ.comp π) (RingHom.ker π)
    (fun x hx => by rw [RingHom.comp_apply, RingHom.mem_ker.1 hx, map_zero]) e (fun j => he j) hs
    (by omega) l hl
  exact ⟨u, hu, d, hd, hdC, fun x hx => hdK x hx⟩

end ArtinAllFieldsProofs.ErasingExistenceDerivation
