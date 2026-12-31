import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalErasing.ExistenceStatement
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingExistenceDerivation
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.LocalErasingSmoothness ArtinAllFieldsProofs.ErasingSubstitution

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O : Type} [CommRing O] [IsScal p O]

omit [IsScal p O] in
theorem univLocal_offDiagonal_entry_eq_X (v : WildPrime F) (g : Dec v.1) {i k : Fin (n + 1)} (h : i ≠ k) :
    ((uL O F n).c v g).y i k = Ser.X O (.c v g (.y i k)) := by
  simp [uL, Loc.of, ElementCoordinate.of, Matrix.one_apply_ne h]

theorem eqn_mem {𝔠 : Cond F} {r : 𝕃 O F n} (h : 𝔠.Eqn O (uL O F n) r) : r ∈ conditionLocalIdeal O 𝔠 :=
  Ideal.mem_sup_right (Ideal.subset_span h)

theorem locs_le_cloc_cond (𝔠 : Cond F) : locs O F n ≤ conditionLocalIdeal O 𝔠 := le_sup_left

theorem isCNL_quotient_cloc {𝔠 : Cond F} {𝔭 : Ideal (𝕃 O F n)} (l : conditionLocalIdeal O 𝔠 ≤ 𝔭) (q : 𝔭.IsPrime) : IsCNL (𝕃 O F n ⧸ conditionLocalIdeal O 𝔠) :=
  Smo.isCompleteNoetherianLocal_quotient_of_le (locs_le_cloc_cond 𝔠) l q

theorem anal_quotient_of_completeNoetherianLocal {I : Ideal (𝕃 O F n)} [IsCNL (𝕃 O F n ⧸ I)] : AnalyticLocalRing O (𝕃 O F n ⧸ I) := by
  have : Fact (I ≠ ⊤) := ⟨Ideal.Quotient.nontrivial_iff.1 inferInstance⟩
  have := Rep.localMk (K := I)
  have := AnalyticLocalRing.loc (O := O) (B := 𝕃 O F n)
  have : IsLocalHom (algebraMap O (𝕃 O F n ⧸ I)) := by
    rw [IsScalarTower.algebraMap_eq O (𝕃 O F n) (𝕃 O F n ⧸ I), Ideal.Quotient.algebraMap_eq]; infer_instance
  exact AnalyticLocalRing.of_isCNL

theorem mem_of_not_free {𝔠 : Cond F} {Z : WildPrime F → Set ℕ} (v : WildPrime F) (g : Dec v.1) {i k : Fin (n + 1)} (hik : i ≠ k)
    (hA : Across (Z v) i k) (hF : ¬ FreeErased 𝔠 Z v i k) (ht : ¬ (v ∈ 𝔠.tie ∧ n / 2 < i.1 ∧ n / 2 < k.1)) :
    Ser.X O (.c v g (.y i k)) ∈ conditionLocalIdeal O 𝔠 := by
  rw [← univLocal_offDiagonal_entry_eq_X (O := O) v g hik]
  unfold FreeErased at hF
  by_cases hc : Across (𝔠.cut v) i k
  · exact eqn_mem (.cut v g i k hc)
  by_cases ho : Out (up v.1) i k
  · exact eqn_mem (.tri v g i k ho)
  have hyp496 : v ∈ 𝔠.tie ∧ ¬ (i.1 ≤ n / 2 ∧ k.1 ≤ n / 2) := by
    by_contra h
    exact hF ⟨hik, hA, hc, ho, fun hv => by by_contra h'; exact h ⟨hv, h'⟩⟩
  refine eqn_mem (.half v g i k hyp496.1 (across_singleton.2 ?_))
  have h1 := hyp496.2
  have h2 : ¬ (n / 2 < i.1 ∧ n / 2 < k.1) := fun h => ht ⟨hyp496.1, h⟩
  constructor <;> intro <;> omega

theorem twin_mem {𝔠 : Cond F} (hv : 𝔠.Valid n) {v : WildPrime F} (ht : v ∈ 𝔠.tie) (g : Dec v.1) {i k : Fin (n + 1)}
    (hi : n / 2 < i.1) (hk : n / 2 < k.1) :
    ∃ i' k' : Fin (n + 1), i'.1 + (n / 2 + 1) = i.1 ∧ k'.1 + (n / 2 + 1) = k.1 ∧
      ((uL O F n).c v g).y i' k' - ((uL O F n).c v g).y i k ∈ conditionLocalIdeal O 𝔠 := by
  obtain ⟨m, hm⟩ := (hv.tie v ht).1
  have h2 : n / 2 = m := by omega
  let i0 : Fin (n / 2 + 1) := ⟨i.1 - (n / 2 + 1), by omega⟩
  let k0 : Fin (n / 2 + 1) := ⟨k.1 - (n / 2 + 1), by omega⟩
  have e := eqn_mem (O := O) (Cond.Eqn.tie v g i0 k0 ht)
  have s0 (j : Fin (n / 2 + 1)) : (sh 0 j : Fin (n + 1)).1 = j.1 := by
    simp only [sh, Fin.val_ofNat, zero_add]; exact Nat.mod_eq_of_lt (by omega)
  have s1 (j : Fin (n / 2 + 1)) : (sh (n / 2 + 1) j : Fin (n + 1)).1 = n / 2 + 1 + j.1 := by
    simp only [sh, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have ei : (sh (n / 2 + 1) i0 : Fin (n + 1)) = i := Fin.ext (by rw [s1]; simp only [i0]; omega)
  have ek : (sh (n / 2 + 1) k0 : Fin (n + 1)) = k := Fin.ext (by rw [s1]; simp only [k0]; omega)
  refine ⟨sh 0 i0, sh 0 k0, by rw [s0]; simp only [i0]; omega, by rw [s0]; simp only [k0]; omega, ?_⟩
  rw [ei, ek] at e
  exact e

section
variable (L : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (Z : WildPrime F → Set ℕ)

def reach (v : WildPrime F) (i k : Fin (n + 1)) : Prop :=
  ¬ Across (Z v) i k ∨ FreeErased 𝔠 Z v i k ∨ (v ∈ 𝔠.tie ∧ n / 2 < i.1 ∧ n / 2 < k.1)

end

theorem pi_surjective (L : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (hv : 𝔠.Valid n) (Z : WildPrime F → Set ℕ)
    (hZ : ∀ v ∈ 𝔠.tie, Z v ⊆ {n / 2} ∨ Z v = .univ) (𝔭 : Ideal (𝕃 O F n)) (hp : 𝔭.IsPrime) (hcl : conditionLocalIdeal O 𝔠 ≤ 𝔭)
    (hle : conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z } ≤ (conditionLocalIdeal O 𝔠).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O))
    (a : ℕ) (var : Fin a ≃ erasedVars (n := n) L 𝔠 Z)
    (π : MvPowerSeries (Fin a) (𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }) →+* 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠)
    (hC : ∀ x, π (MvPowerSeries.C x) = Ideal.quotientMap (conditionLocalIdeal O 𝔠) ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O).toRingHom hle x)
    (hX : ∀ i, π (MvPowerSeries.X i) = Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (Ser.X O (var i).1)) :
    Function.Surjective π := by
  set A := 𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }
  set T := 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠
  have : IsCNL T := isCNL_quotient_cloc hcl hp
  have : IsCNL A := isCNL_quotient_cloc (hle.trans (Ideal.comap_mono hcl)) (hp.comap _)
  have : AnalyticLocalRing O T := anal_quotient_of_completeNoetherianLocal
  have : AnalyticLocalRing O A := anal_quotient_of_completeNoetherianLocal
  have lA := AnalyticLocalRing.loc (O := O) (B := A)
  set PS := MvPowerSeries (Fin a) A
  have : IsCNL PS := Smo.isCNL_ps₂
  have : IsLocalHom (algebraMap O PS) := ⟨fun c hu => by
    rw [MvPowerSeries.algebraMap_apply] at hu
    have h := hu.map (MvPowerSeries.constantCoeff (R := A))
    rw [MvPowerSeries.constantCoeff_C] at h
    exact (isUnit_map_iff (algebraMap O A) c).1 h⟩
  have : AnalyticLocalRing O PS := AnalyticLocalRing.of_isCNL
  have hcomm (c : O) : π (algebraMap O PS c) = algebraMap O T c := by
    rw [MvPowerSeries.algebraMap_apply, hC]
    change Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O (algebraMap O (𝕃 O F n) c)) = _
    rw [AlgHom.commutes]; rfl
  let πA : PS →ₐ[O] T := { toRingHom := π, commutes' := hcomm }
  have πA_apply (x) : πA x = π x := rfl
  set S' := {b : LCo F n | IsGen L b ∧ ∀ v g (i k : Fin (n + 1)), b = .c v g (.y i k) → i = k ∨ reach 𝔠 Z v i k}
  have hz : ∀ v g (i k : Fin (n + 1)), i ≠ k → ¬ reach 𝔠 Z v i k → Ser.X O (.c v g (.y i k)) ∈ conditionLocalIdeal O 𝔠 := by
    intro v g i k hik h
    simp only [reach, not_or, not_not] at h
    exact mem_of_not_free v g hik h.1 h.2.1 h.2.2
  have su := surjective_pattern (O := O) L (locs_le_cloc_cond 𝔠) (reach 𝔠 Z) hz
  have : Fact (conditionLocalIdeal O (n := n) { 𝔠 with cut := 𝔠.cut ⊔ Z } ≠ ⊤) :=
    ⟨Ideal.Quotient.nontrivial_iff.1 (inferInstanceAs (Nontrivial A))⟩
  have lmk := Rep.localMk (K := conditionLocalIdeal O (n := n) { 𝔠 with cut := 𝔠.cut ⊔ Z })
  have maxC (y : 𝕃 O F n) (hy : y ∈ maximalIdeal (𝕃 O F n)) : MvPowerSeries.C (Ideal.Quotient.mk _ y : A) ∈ maximalIdeal PS := by
    intro u
    rw [MvPowerSeries.isUnit_iff_constantCoeff] at u
    erw [MvPowerSeries.constantCoeff_C] at u
    exact hy ((isUnit_map_iff (Ideal.Quotient.mk (conditionLocalIdeal O (n := n) { 𝔠 with cut := 𝔠.cut ⊔ Z })) y).1 u)
  have maxX (i : Fin a) : (MvPowerSeries.X i : PS) ∈ maximalIdeal PS := by
    intro u
    have h := u.map (MvPowerSeries.constantCoeff (R := A))
    rw [MvPowerSeries.constantCoeff_X] at h
    exact not_isUnit_zero h
  have base (b : LCo F n) (hb : (ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).co b = Ser.X O b) :
      ∃ y ∈ maximalIdeal PS, π y = Ideal.Quotient.mk _ (Ser.X O b) :=
    ⟨_, maxC _ (Ser.X_mem b), by
      rw [hC]
      change Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O (Ser.X O b)) = _
      rw [erase_X, hb]⟩
  have free (v : WildPrime F) (g : Dec v.1) (hg : g = (L v).s ∨ ∃ j, g = (L v).g j) {i k : Fin (n + 1)}
      (h : FreeErased 𝔠 Z v i k) : ∃ y ∈ maximalIdeal PS, π y = Ideal.Quotient.mk _ (Ser.X O (.c v g (.y i k))) := by
    have m : LCo.c v g (ElementCoordinate.y i k) ∈ erasedVars (n := n) L 𝔠 Z := ⟨v, g, i, k, rfl, h, hg⟩
    exact ⟨_, maxX (var.symm ⟨_, m⟩), by rw [hX]; simp⟩
  have first (v : WildPrime F) (g : Dec v.1) (hg : g = (L v).s ∨ ∃ j, g = (L v).g j) {i k : Fin (n + 1)} (hik : i ≠ k)
      (hA : Across (Z v) i k) (ht : ¬ (v ∈ 𝔠.tie ∧ n / 2 < i.1 ∧ n / 2 < k.1)) :
      ∃ y ∈ maximalIdeal PS, π y = Ideal.Quotient.mk _ (Ser.X O (.c v g (.y i k))) := by
    by_cases h : FreeErased 𝔠 Z v i k
    · exact free v g hg h
    · exact ⟨0, zero_mem _, by rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]; exact mem_of_not_free v g hik hA h ht⟩
  have pre (b : S') : ∃ y ∈ maximalIdeal PS, π y = Ideal.Quotient.mk _ (Ser.X O b.1) := by
    obtain ⟨b, hgen, hpat⟩ := b
    by_cases hy : ∃ v g i k, b = LCo.c v g (ElementCoordinate.y i k)
    · obtain ⟨v, g, i, k, rfl⟩ := hy
      have hg : g = (L v).s ∨ ∃ j, g = (L v).g j := hgen
      by_cases hA : Across (Z v) i k
      · have hik : i ≠ k := fun e => not_across_self (Z v) i (by rw [e] at hA ⊢; exact hA)
        rcases (hpat v g i k rfl).resolve_left hik with h | h | h
        · exact absurd hA h
        · exact free v g hg h
        ·
          obtain ⟨i', k', ei, ek, m⟩ := twin_mem (O := O) hv h.1 g h.2.1 h.2.2
          have hik' : i' ≠ k' := fun e => hik (Fin.ext (by rw [← ei, ← ek, e]))
          have hZv : Z v = .univ := by
            rcases hZ v h.1 with hz | hz
            · exfalso; obtain ⟨j, hj, hj'⟩ := hA
              have := hz hj; simp only [Set.mem_singleton_iff] at this; subst this
              have := h.2.1; have := h.2.2; omega
            · exact hz
          have hA' : Across (Z v) i' k' := by rw [hZv]; exact (across_univ _ _).2 (fun e => hik' (Fin.ext e))
          obtain ⟨y, hy, e⟩ := first v g hg hik' hA' (by omega)
          refine ⟨y, hy, e.trans ?_⟩
          rw [← univLocal_offDiagonal_entry_eq_X (O := O) v g hik', ← univLocal_offDiagonal_entry_eq_X (O := O) v g hik]
          exact Ideal.Quotient.eq.2 m
      · exact base _ (by rw [eraseLoc_co_y, if_neg hA])
    · push Not at hy
      exact base _ (eraseLoc_co_of_ne Z b hy)
  choose y hy1 hy2 using pre
  let ψ : Ser O S' →ₐ[O] PS := Ser.ev O y
  have hψ (b : S') : ψ (Ser.X O b) = y b := Ser.ev_X hy1 b
  have : IsLocalHom ((Ideal.Quotient.mkₐ O (conditionLocalIdeal O 𝔠)).comp (variableInclusion O S')) := by
    have : Fact (conditionLocalIdeal O (n := n) 𝔠 ≠ ⊤) := ⟨ne_top_of_le_ne_top hp.ne_top hcl⟩
    have := Rep.localMk (K := conditionLocalIdeal O (n := n) 𝔠)
    have : IsLocalHom (Ideal.Quotient.mkₐ O (conditionLocalIdeal O (n := n) 𝔠)) := ⟨fun x u => (Rep.localMk (K := conditionLocalIdeal O (n := n) 𝔠)).1 x u⟩
    exact Rep.local_comp _ _
  have eq := Ser.hom_ext ((Ideal.Quotient.mkₐ O (conditionLocalIdeal O 𝔠)).comp (variableInclusion O S')) (πA.comp ψ) fun b => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, variableInclusion_X, hψ, πA_apply, hy2]; rfl
  intro t
  obtain ⟨r, hr⟩ := su t
  exact ⟨ψ r, by rw [← πA_apply, ← AlgHom.comp_apply, ← eq, hr]⟩

end ArtinAllFieldsProofs.ErasingExistenceDerivation
