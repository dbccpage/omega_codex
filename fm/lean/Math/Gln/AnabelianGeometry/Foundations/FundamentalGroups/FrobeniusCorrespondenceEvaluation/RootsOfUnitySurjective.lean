import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.Statement

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem finite_rootsField_of_charP {F : Type} [Field F] (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l)
    [CharP F p] (b : ℕ) : Finite (HE.rootsField F l b) := by
  obtain ⟨N, hN, h⟩ := HE.exists_pow_eq_self_on_rootsField p l hp hl hpl b (F := F)
  have h1 : 1 < p ^ N := Nat.one_lt_pow (by omega) hp.one_lt
  have hfin : Set.Finite {x : F | IsRoot (X ^ (p ^ N) - X : F[X]) x} :=
    Polynomial.finite_setOfPred_isRoot (FiniteField.X_pow_card_sub_X_ne_zero F h1)
  have : Set.Finite ((HE.rootsField F l b : Set F)) := hfin.subset fun x hx => by
    simp [IsRoot, sub_eq_zero, h x hx]
  exact this.to_subtype

theorem cLStarA1_holds : RootsFieldMapsOntoRootsOfUnity := by
  classical
  intro p l _ hl hpl K _ D _ e1 he1 b y hy
  have hp : p.Prime := Fact.out
  have : Finite (HE.rootsField D.Om l b) := finite_rootsField_of_charP p l hp hl hpl b
  let _ : Fintype (HE.rootsField D.Om l b) := Fintype.ofFinite _
  have hk : ∀ z ∈ HE.rootsField D.Om l b, z ∈ HE.algebraicConstants p D := HE.rootsField_mem_constants p D l hp hl hpl b
  have hadd : ∀ x y : HE.rootsField D.Om l b,
      e1 ((x + y : HE.rootsField D.Om l b) : D.Om) = e1 x + e1 y := fun x y =>
    (he1.2.2.2 x (hk x x.2) y (hk y y.2)).1
  have hmul : ∀ x y : HE.rootsField D.Om l b,
      e1 ((x * y : HE.rootsField D.Om l b) : D.Om) = e1 x * e1 y := fun x y =>
    (he1.2.2.2 x (hk x x.2) y (hk y y.2)).2
  have h0 : e1 ((0 : HE.rootsField D.Om l b) : D.Om) = 0 := by
    have h := hadd 0 0
    simp only [add_zero] at h
    linear_combination -h
  let φ : HE.rootsField D.Om l b →+* HE.RatFuncZModClosure p :=
    { toFun := fun z => e1 (z : D.Om)
      map_one' := he1.2.2.1
      map_mul' := hmul
      map_zero' := h0
      map_add' := hadd }
  have hinj : Function.Injective φ := φ.injective
  have hq : HE.Qb l D b = Fintype.card (HE.rootsField D.Om l b) := by
    unfold HE.Qb; exact Nat.card_eq_fintype_card
  have hq1 : 1 < Fintype.card (HE.rootsField D.Om l b) := Fintype.one_lt_card
  set q := Fintype.card (HE.rootsField D.Om l b) with hqd
  let U : Finset (HE.RatFuncZModClosure p) := Finset.univ.image (fun u : (HE.rootsField D.Om l b)ˣ => φ u)
  let R : Finset (HE.RatFuncZModClosure p) := (nthRoots (q - 1) (1 : HE.RatFuncZModClosure p)).toFinset
  have hU : U.card = q - 1 := by
    rw [Finset.card_image_of_injective (f := fun u : (HE.rootsField D.Om l b)ˣ => φ u) _
      (hinj.comp Units.val_injective), Finset.card_univ,
      Fintype.card_units]
  have hR : R.card ≤ q - 1 :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have hUR : U ⊆ R := by
    intro s hs
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hs
    rw [Multiset.mem_toFinset, mem_nthRoots (by omega), ← map_pow,
      FiniteField.pow_card_sub_one_eq_one (u : HE.rootsField D.Om l b) u.ne_zero, map_one]
  have hEq : U = R := Finset.eq_of_subset_of_card_le hUR (by omega)
  have hyR : y ∈ R := by
    rw [Multiset.mem_toFinset, mem_nthRoots (by omega)]
    rw [hq] at hy; exact hy
  rw [← hEq] at hyR
  obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hyR
  exact ⟨((u : HE.rootsField D.Om l b) : D.Om), SetLike.coe_mem _, hu⟩

end G
end PadicSections

end
