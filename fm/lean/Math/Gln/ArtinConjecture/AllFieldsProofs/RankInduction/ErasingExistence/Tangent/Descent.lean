import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Tangent.Statement
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Surjectivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingExistenceDerivation
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.LocalErasingSmoothness ArtinAllFieldsProofs.ErasingSubstitution

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O : Type} [CommRing O] [IsScal p O]

section
variable {𝔠 : Cond F} {Z : WildPrime F → Set ℕ} {𝔭 : Ideal (𝕃 O F n)}
  (hcl : conditionLocalIdeal O 𝔠 ≤ 𝔭)
  {hle : conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z } ≤ (conditionLocalIdeal O 𝔠).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O)} {a : ℕ}
  {π : MvPowerSeries (Fin a) (𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }) →+* 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠}

theorem descend (s : Function.Surjective π) {d} (hd : d ∈ TangentVectorsKilling ((Ideal.Quotient.factor hcl).comp π) (RingHom.ker π)) :
    ∃ δ, Smo.Der (Ideal.Quotient.factor hcl) δ ∧ ∀ x, δ (π x) = d x :=
  Smo.Der.desc hd.1 π s (fun _ => rfl) fun x hx => hd.2.2 x hx

theorem delta_base
    (hπC : ∀ x, π (MvPowerSeries.C x) = Ideal.quotientMap (conditionLocalIdeal O 𝔠) ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O).toRingHom hle x)
    {d : MvPowerSeries (Fin a) (𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }) → 𝕃 O F n ⧸ 𝔭}
    (hdC : ∀ x, d (MvPowerSeries.C x) = 0) {δ : 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠 → 𝕃 O F n ⧸ 𝔭} (hδ : ∀ x, δ (π x) = d x)
    (b : LCo F n) (hb : (ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).co b = Ser.X O b) :
    δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (Ser.X O b)) = 0 := by
  have e : Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (Ser.X O b) =
      π (MvPowerSeries.C (Ideal.Quotient.mk (conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }) (Ser.X O b))) := by
    rw [hπC]
    change _ = Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O (Ser.X O b))
    rw [erase_X, hb]
  rw [e, hδ, hdC]

end

theorem der_prod_zero {R D : Type} [CommRing R] [CommRing D] {φ : R →+* D} {δ : R → D} (hδ : Smo.Der φ δ)
    {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, δ (f i) = 0) : δ (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := hδ.mul 1 1
    simp only [mul_one, map_one, one_mul] at this
    rw [Finset.prod_empty]; linear_combination -this
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, hδ.mul, h k (Finset.mem_insert_self _ _),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]
    ring

theorem der_one {R D : Type} [CommRing R] [CommRing D] {φ : R →+* D} {δ : R → D} (hδ : Smo.Der φ δ) : δ 1 = 0 := by
  have := hδ.mul 1 1
  simp only [mul_one, map_one, one_mul] at this
  linear_combination -this

theorem der_zero {R D : Type} [CommRing R] [CommRing D] {φ : R →+* D} {δ : R → D} (hδ : Smo.Der φ δ) : δ 0 = 0 := by
  have := hδ.add 0 0
  simp only [add_zero] at this
  linear_combination -this

theorem der_cst {𝔠 : Cond F} {𝔭 : Ideal (𝕃 O F n)} (hcl : conditionLocalIdeal O 𝔠 ≤ 𝔭) {δ : 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠 → 𝕃 O F n ⧸ 𝔭}
    (hδ : Smo.Der (Ideal.Quotient.factor hcl) δ) (ht : ∀ j, δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) ((uL O F n).t j)) = 0)
    (i m k : Fin (n + 1)) : δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (cst (uL O F n).t i m k)) = 0 := by
  rw [cst, map_prod]
  refine der_prod_zero hδ _ _ fun j _ => ?_
  rw [apply_ite (Ideal.Quotient.mk _), map_one]
  split_ifs
  exacts [ht j, der_one hδ]

theorem ent_mul {𝔠 : Cond F} {𝔭 : Ideal (𝕃 O F n)} (hcl : conditionLocalIdeal O 𝔠 ≤ 𝔭) (hp : 𝔭.IsPrime)
    {δ : 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠 → 𝕃 O F n ⧸ 𝔭}
    (hδ : Smo.Der (Ideal.Quotient.factor hcl) δ) (ht : ∀ j, δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) ((uL O F n).t j)) = 0)
    (v : WildPrime F) (g h : Dec v.1) (i k : Fin (n + 1)) :
    δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v (g * h)).y i k)) =
      ∑ m, Ideal.Quotient.factor hcl (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (cst (uL O F n).t i m k)) *
        (Ideal.Quotient.factor hcl (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i m)) *
            δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v h).y m k)) +
          Ideal.Quotient.factor hcl (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v h).y m k)) *
            δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i m))) := by
  have : IsCNL (𝕃 O F n ⧸ conditionLocalIdeal O 𝔠) := isCNL_quotient_cloc hcl hp
  have : Fact (conditionLocalIdeal O (n := n) 𝔠 ≠ ⊤) := ⟨ne_top_of_le_ne_top hp.ne_top hcl⟩
  have : IsLocalHom (Ideal.Quotient.mkₐ O (conditionLocalIdeal O (n := n) 𝔠)) :=
    ⟨fun x u => (Rep.localMk (K := conditionLocalIdeal O (n := n) 𝔠)).1 x u⟩
  have hL := (locs_le_ker_iff_isLoc (Ideal.Quotient.mkₐ O (conditionLocalIdeal O (n := n) 𝔠))).1
    (fun x hx => by
      rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact locs_le_cloc_cond 𝔠 hx)
  have e := congrArg (fun x : El n _ => x.y i k) ((hL.comp v).mul g h)
  simp only [Loc.map, El.map, groupLaw₂, triangularAlgebraMul, Matrix.map_apply, Matrix.of_apply, Ideal.Quotient.mkₐ_eq_mk] at e
  rw [e, hδ.sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hc : cst (⇑(Ideal.Quotient.mk (conditionLocalIdeal O 𝔠)) ∘ (uL O F n).t) i m k =
      Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (cst (uL O F n).t i m k) := by
    simp only [cst, map_prod, apply_ite (Ideal.Quotient.mk _), map_one, Function.comp_apply]
  rw [hc, hδ.mul, hδ.mul, der_cst hcl hδ ht, map_mul]
  ring

section
variable {𝔠 : Cond F} {Z : WildPrime F → Set ℕ} {𝔭 : Ideal (𝕃 O F n)} (hcl : conditionLocalIdeal O 𝔠 ≤ 𝔭)
  {hle : conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z } ≤ (conditionLocalIdeal O 𝔠).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O)} {a : ℕ}
  {π : MvPowerSeries (Fin a) (𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }) →+* 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠}
  (hπC : ∀ x, π (MvPowerSeries.C x) = Ideal.quotientMap (conditionLocalIdeal O 𝔠) ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O).toRingHom hle x)
  {d : MvPowerSeries (Fin a) (𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }) → 𝕃 O F n ⧸ 𝔭}
  (hdC : ∀ x, d (MvPowerSeries.C x) = 0) {δ : 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠 → 𝕃 O F n ⧸ 𝔭}
  (hδ : Smo.Der (Ideal.Quotient.factor hcl) δ) (hπδ : ∀ x, δ (π x) = d x)
include hπC hdC hδ hπδ

theorem ent_off (v : WildPrime F) (g : Dec v.1) (i k : Fin (n + 1)) (h : ¬ Across (Z v) i k) :
    δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y i k)) = 0 := by
  have hb : (ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).co (.c v g (.y i k)) = Ser.X O (.c v g (.y i k)) := by
    rw [eraseLoc_co_y, if_neg h]
  have z := delta_base (hle := hle) hπC hdC hπδ _ hb
  by_cases e : i = k
  · subst e
    have : ((uL O F n).c v g).y i i = 1 + Ser.X O (.c v g (.y i i)) := by simp [uL, Loc.of, ElementCoordinate.of]
    rw [this, map_add, hδ.add, map_one, der_one hδ, z, add_zero]
  · rw [univLocal_offDiagonal_entry_eq_X v g e]; exact z

theorem der_t (j : Fin n) : δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) ((uL O F n).t j)) = 0 := by
  have hb : (ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).co (.t j) = Ser.X O (.t j) :=
    eraseLoc_co_of_ne Z _ fun v g i k h => by cases h
  have := delta_base (hle := hle) hπC hdC hπδ _ hb
  simpa [uL, Loc.of] using this

end

theorem ent_mem {𝔠 : Cond F} {𝔭 : Ideal (𝕃 O F n)} (hcl : conditionLocalIdeal O 𝔠 ≤ 𝔭) {δ : 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠 → 𝕃 O F n ⧸ 𝔭}
    (hδ : Smo.Der (Ideal.Quotient.factor hcl) δ) {r : 𝕃 O F n} (h : r ∈ conditionLocalIdeal O 𝔠) :
    δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) r) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem.2 h]; exact der_zero hδ

theorem ent_twin {𝔠 : Cond F} {𝔭 : Ideal (𝕃 O F n)} (hcl : conditionLocalIdeal O 𝔠 ≤ 𝔭) {δ : 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠 → 𝕃 O F n ⧸ 𝔭}
    {r r' : 𝕃 O F n} (h : r - r' ∈ conditionLocalIdeal O 𝔠) :
    δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) r) = δ (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) r') := by
  rw [Ideal.Quotient.eq.2 h]

end ArtinAllFieldsProofs.ErasingExistenceDerivation
