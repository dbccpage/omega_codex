import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Tangent.Induction
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.FiltrationBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

noncomputable section
namespace ArtinAllFieldsProofs.ErasingExistenceDerivation
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.LocalErasingSmoothness ArtinAllFieldsProofs.ErasingSubstitution Module
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}

theorem tanGoal (O : Type) [CommRing O] [IsScal p O] : TanGoal (F := F) (n := n) O := by
  intro L 𝔠 hv f1 Z hZ 𝔭 _ hcl av hle a var π hπC hπX
  have hp : 𝔭.IsPrime := inferInstance
  have : IsCNL (𝕃 O F n ⧸ conditionLocalIdeal O 𝔠) := isCNL_quotient_cloc hcl hp
  have : IsCNL (𝕃 O F n ⧸ 𝔭) := Smo.isCompleteNoetherianLocal_quotient_of_le ((locs_le_cloc_cond 𝔠).trans hcl) le_rfl hp
  have s := pi_surjective L 𝔠 hv Z hZ 𝔭 hp hcl hle a var π hπC hπX
  have inj := IsFractionRing.injective (𝕃 O F n ⧸ 𝔭) (FractionRing (𝕃 O F n ⧸ 𝔭))
  choose SS hSS hSmem using fun q : {q : WildPrime F × Fin (n + 1) × Fin (n + 1) // FreeErased 𝔠 Z q.1 q.2.1 q.2.2} =>
    pos_space (𝔠 := 𝔠) hcl hp av q.1.1 (L q.1.1) q.2.1
  let R (q : WildPrime F × Fin (n + 1) × Fin (n + 1)) (hq : FreeErased 𝔠 Z q.1 q.2.1 q.2.2) :
      ({j : Fin a // posOf L 𝔠 Z (var j) = q} → FractionRing (𝕃 O F n ⧸ 𝔭)) →ₗ[FractionRing (𝕃 O F n ⧸ 𝔭)]
        (Option (Fin (q.1.1.place.locDeg F.G + 1)) → FractionRing (𝕃 O F n ⧸ 𝔭)) :=
    { toFun := fun w o => w (fib L 𝔠 Z var q hq o), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have Rinj (q) (hq : FreeErased 𝔠 Z q.1 q.2.1 q.2.2) : Function.Injective (R q hq) := by
    intro w w' h
    funext j
    obtain ⟨o, rfl⟩ := fib_surj L 𝔠 Z var q hq j
    exact congrFun h o
  let S' : ∀ q : WildPrime F × Fin (n + 1) × Fin (n + 1),
      Submodule (FractionRing (𝕃 O F n ⧸ 𝔭)) ({j : Fin a // posOf L 𝔠 Z (var j) = q} → FractionRing (𝕃 O F n ⧸ 𝔭)) :=
    fun q => if hq : FreeErased 𝔠 Z q.1 q.2.1 q.2.2 then (SS ⟨q, hq⟩).comap (R q hq) else ⊤
  have hS : ∀ q : WildPrime F × Fin (n + 1) × Fin (n + 1),
      finrank (FractionRing (𝕃 O F n ⧸ 𝔭)) (S' q) ≤ q.1.1.place.locDeg F.G + 1 := by
    intro q
    by_cases hq : FreeErased 𝔠 Z q.1 q.2.1 q.2.2
    · have e : S' q = (SS ⟨q, hq⟩).comap (R q hq) := dif_pos hq
      rw [e]
      refine le_trans ?_ (hSS ⟨q, hq⟩)
      rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (R q hq) (Rinj q hq) _)]
      exact Submodule.finrank_mono (Submodule.map_comap_le _ _)
    · have : IsEmpty {j : Fin a // posOf L 𝔠 Z (var j) = q} :=
        ⟨fun j => hq (j.2 ▸ posOf_free L 𝔠 Z (var j.1))⟩
      refine le_trans (Submodule.finrank_le _) ?_
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero]
      exact Nat.zero_le _
  have hst : ∀ u ∈ Submodule.span (FractionRing (𝕃 O F n ⧸ 𝔭))
      (tanVecs ((Ideal.Quotient.factor hcl).comp π) (RingHom.ker π)), ∀ q,
      (∀ i, hgt (posOf L 𝔠 Z (var i)) < hgt q → u i = 0) → ArtinAllFieldsProofs.ErasingExistenceDerivation.blk (fun j => posOf L 𝔠 Z (var j)) q u ∈ S' q := by
    intro u hu q hlow
    by_cases hq : FreeErased 𝔠 Z q.1 q.2.1 q.2.2
    swap
    · have e : S' q = ⊤ := dif_neg hq
      rw [e]; exact Submodule.mem_top
    have e : S' q = (SS ⟨q, hq⟩).comap (R q hq) := dif_pos hq
    rw [e, Submodule.mem_comap]
    obtain ⟨s0, hs0, d, hd, e⟩ := span_clear _ _ hu
    obtain ⟨δ, hδ, hπδ⟩ := descend hcl s hd
    have hoff : ∀ (v : WildPrime F) (g : Dec v.1) (i k : Fin (n + 1)), ¬ Across (Z v) i k →
        δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i k)) = 0 :=
      fun v g i k h => ent_off hcl hπC hd.2.1 hδ hπδ v g i k h
    have ht := der_t hcl hπC hd.2.1 hδ hπδ
    have val (q' : WildPrime F × Fin (n + 1) × Fin (n + 1)) (hq' : FreeErased 𝔠 Z q'.1 q'.2.1 q'.2.2) (o) :
        algebraMap _ (FractionRing (𝕃 O F n ⧸ 𝔭))
          (δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c q'.1 (gen (L q'.1) o)).y q'.2.1 q'.2.2))) =
        algebraMap _ _ s0 * u (fib L 𝔠 Z var q' hq' o).1 := by
      rw [← e, ← hπδ, hπX, fib_val, univLocal_offDiagonal_entry_eq_X _ _ hq'.1]
    have hgen : ∀ q' : WildPrime F × Fin (n + 1) × Fin (n + 1), FreeErased 𝔠 Z q'.1 q'.2.1 q'.2.2 → hgt q' < hgt q →
        ∀ o, δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c q'.1 (gen (L q'.1) o)).y q'.2.1 q'.2.2)) = 0 := by
      intro q' hq' hlt o
      have h0 := val q' hq' o
      rw [hlow _ (by rw [(fib L 𝔠 Z var q' hq' o).2]; exact hlt), mul_zero] at h0
      exact inj (by rw [h0, map_zero])
    have hv0 := vanish hcl hp hδ hoff ht L (hgt q) hgen
    have law := law_at hcl hp hδ hoff ht hq (fun q' hq' hlt => hv0 q' hq' hlt)
    have mem := hSmem ⟨q, hq⟩ hδ law
    have hs0' : algebraMap _ (FractionRing (𝕃 O F n ⧸ 𝔭)) s0 ≠ 0 := fun h => hs0 (inj (by rw [h, map_zero]))
    have eq : R q hq (ArtinAllFieldsProofs.ErasingExistenceDerivation.blk (fun j => posOf L 𝔠 Z (var j)) q u) =
        (algebraMap _ (FractionRing (𝕃 O F n ⧸ 𝔭)) s0)⁻¹ • fun o => algebraMap _ (FractionRing (𝕃 O F n ⧸ 𝔭))
          (δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c q.1 (gen (L q.1) o)).y q.2.1 q.2.2))) := by
      funext o
      simp only [R, ArtinAllFieldsProofs.ErasingExistenceDerivation.blk, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, val q hq o]
      field_simp
    rw [eq]
    exact Submodule.smul_mem _ _ mem
  have main := finrank_le_of_filt (K := FractionRing (𝕃 O F n ⧸ 𝔭)) (fun j => posOf L 𝔠 Z (var j)) hgt S'
    (fun q => q.1.1.place.locDeg F.G + 1) hS (posSet L 𝔠 Z var) _
    (fun u _ i hi => absurd (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hi) hst
  rw [nPos_eq L 𝔠 Z var]
  have ha := a_eq L 𝔠 Z var
  have h2 : ∑ q ∈ posSet L 𝔠 Z var, (q.1.1.place.locDeg F.G + 2) =
      ∑ q ∈ posSet L 𝔠 Z var, (q.1.1.place.locDeg F.G + 1) + (posSet L 𝔠 Z var).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  omega

end ArtinAllFieldsProofs.ErasingExistenceDerivation
