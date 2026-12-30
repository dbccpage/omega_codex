import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalErasing.ConditionInclusion

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.LocalErasingSmoothness
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O : Type} [CommRing O] [IsScal p O]

omit [IsScal p O] in
theorem univLocal_entry_eq_X_of_ne {v : WildPrime F} {g : Dec v.1} {i k : Fin (n + 1)} (h : i ≠ k) :
    ((uL O F n).c v g).y i k = Ser.X O (.c v g (.y i k)) := by simp [uL, Loc.of, ElementCoordinate.of, h]

theorem gen_cases (L : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (hv : 𝔠.Valid n) (Z : WildPrime F → Set ℕ)
    (hZ : ∀ v ∈ 𝔠.tie, Z v ⊆ {n / 2} ∨ Z v = .univ) (b : LCo F n) (hb : ArtinAllFieldsProofs.ErasingSubstitution.IsGen L b) :
    b ∈ erasedVars L 𝔠 Z ∨ (ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).co b = Ser.X O b ∨ Ser.X O b ∈ conditionLocalIdeal O 𝔠 ∨
      ∃ b' ∈ erasedVars L 𝔠 Z, Ser.X O b - Ser.X O b' ∈ conditionLocalIdeal O 𝔠 := by
  by_cases hb' : b ∈ erasedVars L 𝔠 Z
  · exact .inl hb'
  right
  have mem {r} (e : 𝔠.Eqn O (uL O F n) r) : r ∈ conditionLocalIdeal O 𝔠 := Ideal.mem_sup_right (Ideal.subset_span e)
  rcases b with a | j | ⟨v, g, (⟨i, k⟩ | j)⟩
  · exact .inl (ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc_co_of_ne Z _ fun _ _ _ _ h => by cases h)
  · exact .inl (ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc_co_of_ne Z _ fun _ _ _ _ h => by cases h)
  · rw [ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc_co_y]
    by_cases c : Across (Z v) i k
    · rw [if_pos c]
      right
      have ne : i ≠ k := fun e => not_across_self' (Z v) i (by rw [e] at c ⊢; exact c)
      have gen : g = (L v).s ∨ ∃ j, g = (L v).g j := hb
      have nf : ¬ FreeErased 𝔠 Z v i k := fun fe => hb' ⟨v, g, i, k, rfl, fe, gen⟩
      simp only [FreeErased, not_and_or, not_not, Classical.not_imp] at nf
      rcases nf with e | e | e | e | ⟨ht, e⟩
      · exact absurd e ne
      · exact absurd c e
      · left; rw [← univLocal_entry_eq_X_of_ne ne]; exact mem (.cut v g i k e)
      · left; rw [← univLocal_entry_eq_X_of_ne ne]; exact mem (.tri v g i k e)
      · by_cases hh : Across {n / 2} i k
        · left; rw [← univLocal_entry_eq_X_of_ne ne]; exact mem (.half v g i k ht hh)
        have ho := (hv.tie v ht).1
        rw [ArtinAllFieldsProofs.ErasingSubstitution.across_singleton] at hh
        have hi : n / 2 < i.1 := by omega
        have hk : n / 2 < k.1 := by omega
        have hu : Z v = .univ := (hZ v ht).resolve_left fun hs => by
          have := ArtinAllFieldsProofs.ErasingSubstitution.across_singleton.1 (ArtinAllFieldsProofs.ErasingSubstitution.across_mono hs c); omega
        obtain ⟨m, hm⟩ := ho
        have bi : i.1 - (n / 2 + 1) < n / 2 + 1 := by have := i.2; omega
        have bk : k.1 - (n / 2 + 1) < n / 2 + 1 := by have := k.2; omega
        let i' : Fin (n / 2 + 1) := ⟨i.1 - (n / 2 + 1), bi⟩
        let k' : Fin (n / 2 + 1) := ⟨k.1 - (n / 2 + 1), bk⟩
        have si : (sh (n / 2 + 1) i' : Fin (n + 1)) = i := Fin.ext (by rw [sh_half_val ⟨m, hm⟩]; simp [i']; omega)
        have sk : (sh (n / 2 + 1) k' : Fin (n + 1)) = k := Fin.ext (by rw [sh_half_val ⟨m, hm⟩]; simp [k']; omega)
        have z1 := sh_zero_val (n := n) (i := i')
        have z2 := sh_zero_val (n := n) (i := k')
        have ne' : (sh 0 i' : Fin (n + 1)) ≠ sh 0 k' := fun h => ne (by
          have := congrArg Fin.val h; rw [z1, z2] at this
          exact Fin.ext (by simp [i', k'] at this; omega))
        have tie := mem (.tie v g i' k' ht)
        rw [si, sk, univLocal_entry_eq_X_of_ne ne', univLocal_entry_eq_X_of_ne ne] at tie
        by_cases fe : FreeErased 𝔠 Z v (sh 0 i' : Fin (n + 1)) (sh 0 k')
        · right
          refine ⟨_, ⟨v, g, _, _, rfl, fe, gen⟩, ?_⟩
          rw [← neg_sub]; exact neg_mem tie
        · left
          simp only [FreeErased, not_and_or, not_not, Classical.not_imp] at fe
          have hb2 : Ser.X O (LCo.c v g (ElementCoordinate.y (sh 0 i' : Fin (n + 1)) (sh 0 k'))) ∈ conditionLocalIdeal O 𝔠 := by
            rcases fe with e | e | e | e | ⟨-, e⟩
            · exact absurd e ne'
            · exact absurd (by rw [hu]; exact (ArtinAllFieldsProofs.ErasingSubstitution.across_univ _ _).2 fun h => ne' (Fin.ext h)) e
            · rw [← univLocal_entry_eq_X_of_ne ne']; exact mem (.cut v g _ _ e)
            · rw [← univLocal_entry_eq_X_of_ne ne']; exact mem (.tri v g _ _ e)
            · rw [z1, z2] at e; omega
          have := sub_mem hb2 tie
          rwa [sub_sub_cancel] at this
    · rw [if_neg c]; exact .inl rfl
  · exact .inl (ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc_co_of_ne Z _ fun _ _ _ _ h => by cases h)

theorem alg_local (I : Ideal (𝕃 O F n)) [IsLocalRing (𝕃 O F n ⧸ I)] : IsLocalHom (algebraMap O (𝕃 O F n ⧸ I)) := by
  have : IsLocalHom (Ideal.Quotient.mk I) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  refine ⟨fun x hx => by_contra fun hn => ?_⟩
  have h1 : algebraMap O (𝕃 O F n) x ∈ maximalIdeal _ := Ser.mem_max_iff.2 (by
    rw [(Ser.const O).commutes]; exact (mem_maximalIdeal _).2 hn)
  have h2 := map_nonunit (Ideal.Quotient.mk I) _ h1
  rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply] at h2
  exact (mem_maximalIdeal _).1 h2 hx

open scoped ArtinAllFields.EF.Smo in
theorem alg_local_ps (I : Ideal (𝕃 O F n)) [IsCNL (𝕃 O F n ⧸ I)] (a : ℕ) :
    IsLocalHom (algebraMap O (Smo.PS a (𝕃 O F n ⧸ I))) := by
  have := alg_local (O := O) I
  refine ⟨fun x hx => ?_⟩
  rw [MvPowerSeries.algebraMap_apply] at hx
  have := MvPowerSeries.isUnit_iff_constantCoeff.1 hx
  rw [MvPowerSeries.constantCoeff_C] at this
  exact IsLocalHom.map_nonunit x this

theorem ps_mem {L : Type} [CommRing L] [IsLocalRing L] {a : ℕ} {y : Smo.PS a L}
    (h : MvPowerSeries.constantCoeff y ∈ maximalIdeal L) : y ∈ maximalIdeal (Smo.PS a L) :=
  (mem_maximalIdeal _).2 fun u => (mem_maximalIdeal _).1 h (MvPowerSeries.isUnit_iff_constantCoeff.1 u)

open scoped ArtinAllFields.EF.Smo in
theorem smooth_erase_of (H : ExistHalfGoal (F := F) (n := n) O) (𝔠 : Cond F) (hv : 𝔠.Valid n) (f1 : F.F1)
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
  obtain ⟨c, e, d, he, hk, hdet⟩ := H L 𝔠 hv f1 Z hZ 𝔭 q l av hle _ var π hC hX
  exact ⟨cnl', q, l, hle, _, c, π, e, d, surj, RingHom.ext hC, he, hk, hdet⟩

end ArtinAllFieldsProofs.LocalErasingSmoothness
