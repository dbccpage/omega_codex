import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalErasing.EraseEntries
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalErasing.ExistenceStatement
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.LocalErasingSmoothness
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O : Type} [CommRing O] [IsScal p O]

theorem sh_zero_val {i : Fin (n / 2 + 1)} : ((sh 0 i : Fin (n + 1)) : ℕ) = i := by
  simp only [sh, Fin.val_ofNat, zero_add]
  exact Nat.mod_eq_of_lt (by omega)

theorem sh_half_val (ho : Odd n) {i : Fin (n / 2 + 1)} : ((sh (n / 2 + 1) i : Fin (n + 1)) : ℕ) = n / 2 + 1 + i := by
  obtain ⟨m, rfl⟩ := ho
  simp only [sh, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (by have := i.2; omega)

theorem ideal_erase_le (𝔠 : Cond F) (hv : 𝔠.Valid n) (Z : WildPrime F → Set ℕ) (hZ : ∀ v ∈ 𝔠.tie, Z v ⊆ {n / 2} ∨ Z v = .univ)
    {R : Type} [CommRing R] [Algebra O R] (P : Loc F n R) {J : Ideal R} (hJ : 𝔠.ideal O P ≤ J) :
    ({ 𝔠 with cut := 𝔠.cut ⊔ Z } : Cond F).ideal O (eraseP Z P) ≤ J := by
  have mem {r} (e : 𝔠.Eqn O P r) : r ∈ J := hJ (Ideal.subset_span e)
  refine Ideal.span_le.2 fun r hr => ?_
  cases hr with
  | w => exact mem .w
  | tri v g i k o =>
    show eraseEntriesAcross (Z v) (P.c v g).y i k ∈ J
    simp only [eraseEntriesAcross, of_apply]
    split_ifs
    exacts [J.zero_mem, mem (.tri v g i k o)]
  | chr v g i =>
    show eraseEntriesAcross (Z v) (P.c v g).y i i - P.δ v g i ∈ J
    rw [eraseMat_apply_self]; exact mem (.chr v g i)
  | tors v g j hg => exact mem (.tors v g j hg)
  | wt v g i h a b => exact mem (.wt v g i h a b)
  | zero j a => exact mem (.zero j a)
  | cut v g i k a =>
    show eraseEntriesAcross (Z v) (P.c v g).y i k ∈ J
    simp only [eraseEntriesAcross, of_apply]
    split_ifs with c
    · exact J.zero_mem
    · have a' : Across (𝔠.cut v ∪ Z v) i k := a
      rcases ArtinAllFieldsProofs.ErasingSubstitution.across_union.1 a' with a' | a'
      exacts [mem (.cut v g i k a'), absurd a' c]
  | half v g i k hv' a =>
    show eraseEntriesAcross (Z v) (P.c v g).y i k ∈ J
    simp only [eraseEntriesAcross, of_apply]
    split_ifs
    exacts [J.zero_mem, mem (.half v g i k hv' a)]
  | tie v g i k hv' =>
    show eraseEntriesAcross (Z v) (P.c v g).y (sh 0 i) (sh 0 k) - eraseEntriesAcross (Z v) (P.c v g).y (sh (n / 2 + 1) i) (sh (n / 2 + 1) k) ∈ J
    have ho := (hv.tie v hv').1
    have a1 := sh_zero_val (n := n) (i := i)
    have a2 := sh_zero_val (n := n) (i := k)
    have b1 := sh_half_val ho (i := i)
    have b2 := sh_half_val ho (i := k)
    rcases hZ v hv' with hs | hu
    · have n1 : ¬ Across (Z v) (sh 0 i : Fin (n + 1)) (sh 0 k : Fin (n + 1)) := fun a => by
        have := ArtinAllFieldsProofs.ErasingSubstitution.across_singleton.1 (ArtinAllFieldsProofs.ErasingSubstitution.across_mono hs a)
        rw [a1, a2] at this; have := i.2; have := k.2; omega
      have n2 : ¬ Across (Z v) (sh (n / 2 + 1) i : Fin (n + 1)) (sh (n / 2 + 1) k : Fin (n + 1)) := fun a => by
        have := ArtinAllFieldsProofs.ErasingSubstitution.across_singleton.1 (ArtinAllFieldsProofs.ErasingSubstitution.across_mono hs a)
        rw [b1, b2] at this; omega
      simp only [eraseEntriesAcross, of_apply, if_neg n1, if_neg n2]
      exact mem (.tie v g i k hv')
    · simp only [eraseEntriesAcross, of_apply, hu, ArtinAllFieldsProofs.ErasingSubstitution.across_univ]
      by_cases e : i = k
      · subst e; simp only [ne_eq, not_true_eq_false, if_false]; exact mem (.tie v g i i hv')
      · have e' : (i : ℕ) ≠ k := fun h => e (Fin.ext h)
        rw [if_pos (by rw [a1, a2]; exact e'), if_pos (by rw [b1, b2]; omega), sub_zero]
        exact J.zero_mem
  | modp c a b => exact mem (.modp c a b)

theorem isCNL_quotient_conditionLocalIdeal (𝔠 : Cond F) {𝔭 : Ideal (𝕃 O F n)} (q : 𝔭.IsPrime) (l : conditionLocalIdeal O 𝔠 ≤ 𝔭) : IsCNL (𝕃 O F n ⧸ conditionLocalIdeal O 𝔠) :=
  Smo.isCompleteNoetherianLocal_quotient_of_le le_sup_left l q

theorem le_comap (𝔠 : Cond F) (hv : 𝔠.Valid n) (Z : WildPrime F → Set ℕ) (hZ : ∀ v ∈ 𝔠.tie, Z v ⊆ {n / 2} ∨ Z v = .univ)
    {𝔭 : Ideal (𝕃 O F n)} (q : 𝔭.IsPrime) (l : conditionLocalIdeal O 𝔠 ≤ 𝔭) :
    conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z } ≤ (conditionLocalIdeal O 𝔠).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O) := by
  have := isCNL_quotient_conditionLocalIdeal 𝔠 q l
  let g := (ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O
  let m := Ideal.Quotient.mkₐ O (conditionLocalIdeal (n := n) O 𝔠)
  have : IsLocalHom (Ideal.Quotient.mk (conditionLocalIdeal (n := n) O 𝔠)) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalHom m := ⟨fun x hx => IsLocalHom.map_nonunit (f := Ideal.Quotient.mk (conditionLocalIdeal (n := n) O 𝔠)) x hx⟩
  have : IsLocalHom (m.comp g) := Rep.local_comp m g
  have km : ∀ x, m x = 0 ↔ x ∈ conditionLocalIdeal O 𝔠 := fun x => Ideal.Quotient.eq_zero_iff_mem
  have mapf : (uL O F n).map (m.comp g) = eraseP Z ((uL O F n).map (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠))) := by
    rw [← eraseP_map, ← eraseLoc_eq, ← ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc_map_hom Z]
    rfl
  refine sup_le (fun x hx => ?_) ?_
  · have hl : locs O F n ≤ RingHom.ker (m.comp g) := (locs_le_ker_iff_isLoc _).2 (by
      rw [mapf]
      refine isLoc_erase ?_ (fun v g' i k o => ?_) Z
      · have := (locs_le_ker_iff_isLoc m).1 fun x hx => (km x).2 (Ideal.mem_sup_left hx)
        exact this
      · show Ideal.Quotient.mk (conditionLocalIdeal (n := n) O 𝔠) (((uL O F n).c v g').y i k) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span (.tri v g' i k o))))
    exact (km _).1 (hl hx)
  · rw [← Ideal.map_le_iff_le_comap, Cond.map_ideal, ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc_map_hom, eraseLoc_eq]
    exact ideal_erase_le 𝔠 hv Z hZ (uL O F n) le_sup_right

end ArtinAllFieldsProofs.LocalErasingSmoothness
