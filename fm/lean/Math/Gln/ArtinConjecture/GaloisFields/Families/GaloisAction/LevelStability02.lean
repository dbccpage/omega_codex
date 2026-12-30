import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.Orientation
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.LevelGaloisStability
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {γ : AbsGaloisRat}

theorem rel_of {hγ : GalK D γ} {w w' : RamanujanSelberg.Pl D.K} (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K)
    (hφ : ∀ x : D.K, φ (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) : Rel hγ w w' := by
  intro x y hxy
  rw [← v_alg_lt, ← v_alg_lt, hxy, ← hφ, map_lt_iff]

theorem str_cases {hγ : GalK D γ} {w w' : RamanujanSelberg.Pl D.K} (hr : Rel hγ w w') {n : ℕ}
    (hw : D.LiesAbovePlaceSet₂ D.P w ∨ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) : Str D w' ↔ if FixesBaseFieldPointwise (B := B) γ then Str D w else ¬ Str D w := by
  split
  · exact str_same hr ‹_›
  · exact str_flip hr ‹_› hw

theorem atW_gA_val_apply (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K)
    {w w' : RamanujanSelberg.Pl D.K} (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K)
    (hφ : ∀ g, a g w' = φ (g w)) (u : FiniteAdelicGL₁₁ D) (i j : Fin D.N) :
    (atW D w' (gA D a γ u)).val i j
      = φ (if FixesBaseFieldPointwise (B := B) γ then (atW D w u).val i j else (atW D w u)⁻¹.val j i) ∧
    (atW D w' (gA D a γ u))⁻¹.val i j
      = φ (if FixesBaseFieldPointwise (B := B) γ then (atW D w u)⁻¹.val i j else (atW D w u).val j i) := by
  unfold gA
  split
  · refine ⟨?_, ?_⟩
    · exact hφ (u.val i j)
    · rw [← map_inv, ← map_inv, ← map_inv]
      exact hφ (u⁻¹.val i j)
  · refine ⟨?_, ?_⟩
    · rw [← map_inv (atW D w) u]
      exact hφ (u⁻¹.val j i)
    · rw [← map_inv (atW D w')]
      exact hφ (u.val j i)

theorem one_case {hγ : GalK D γ} (n cc : ℕ) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroupConditions D n cc) (hu' : u⁻¹ ∈ LevelSubgroupConditions D n cc)
    (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K)
    (ha : ∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) :
    gA D a γ u ∈ LevelSubgroupConditions D n cc := by
  intro w'
  obtain ⟨w, φ, hφ⟩ := places a w'
  have hK : ∀ x : D.K, φ (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x) := fun x => by
    have h1 := hφ (algebraMap D.K _ x)
    rw [ha] at h1
    exact h1.symm
  have hr := rel_of φ hK
  have hx : ∀ x : D.F, φ (baseToCompletion w x) = baseToCompletion w' x := fun x => by
    have : gRes D γ hγ (IntermediateField.inclusion D.hFK x) = IntermediateField.inclusion D.hFK x :=
      Subtype.ext (mem_gal.1 hγ.1 _ x.2)
    rw [baseToCompletion, hK, this]; rfl
  set G := atW D w' (gA D a γ u) with hG
  set g := atW D w u with hg
  have e := atW_gA_val_apply (γ := γ) a φ hφ u
  have hi : atW D w u⁻¹ = g⁻¹ := map_inv _ _
  have hGO : g ∈ IntegralGeneralLinear₃ D w → G ∈ IntegralGeneralLinear₃ D w' := fun h => by
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [(e i j).1]; refine map_le_one φ ?_
      split
      exacts [h.1 i j, h.2 j i]
    · rw [(e i j).2]; refine map_le_one φ ?_
      split
      exacts [h.2 i j, h.1 j i]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => hGO ((hu w).2.2.2 fun hb => h ((In_iff hr _).2 hb))⟩
  · rw [In_iff hr] at h
    have h1 := (hu w).1 h
    have h2 := (hu' w).1 h
    rw [hi] at h2
    have hI := hGO ⟨h1.1, h1.2.1⟩
    refine ⟨hI.1, hI.2, fun i j => ?_⟩
    rw [(e i j).1]
    split
    · obtain ⟨x, hx1, hx2⟩ := h1.2.2 i j
      refine ⟨x, hx1, ?_⟩
      have := map_mono φ hx2
      rw [map_sub, hx, apply_ite φ, map_one, map_zero] at this
      exact this
    · obtain ⟨x, hx1, hx2⟩ := h2.2.2 j i
      refine ⟨x, hx1, ?_⟩
      have := map_mono φ hx2
      rw [map_sub, hx, apply_ite φ, map_one, map_zero] at this
      rw [if_congr (eq_comm (a := i) (b := j)) rfl rfl]
      exact this
  all_goals
    rw [In_iff hr] at h
    have hs := str_cases hr (n := n) (by first | exact Or.inl h | exact Or.inr h)
  · refine ⟨hGO ((hu w).2.1 h).1, fun i j hij => ?_⟩
    rw [(e i j).1]
    refine map_le_exp φ ?_
    by_cases ht : FixesBaseFieldPointwise (B := B) γ
    · rw [if_pos ht] at hs ⊢
      exact ((hu w).2.1 h).2 i j (by rwa [propext hs] at hij)
    · rw [if_neg ht] at hs ⊢
      rw [← hi]
      refine ((hu' w).2.1 h).2 j i ?_
      by_cases hS : Str D w <;> simp only [hS, propext hs, not_true, not_false_iff, if_true, if_false] at hij ⊢ <;>
        exact ⟨hij.2, hij.1⟩
  · refine ⟨hGO ((hu w).2.2.1 h).1, fun i j hij => ?_⟩
    rw [(e i j).1]
    refine map_le_exp φ ?_
    by_cases ht : FixesBaseFieldPointwise (B := B) γ
    · rw [if_pos ht] at hs ⊢
      exact ((hu w).2.2.1 h).2 i j (by rwa [propext hs] at hij)
    · rw [if_neg ht] at hs ⊢
      rw [← hi]
      refine ((hu' w).2.2.1 h).2 j i ?_
      by_cases hS : Str D w <;> simp only [hS, propext hs, not_true, not_false_iff, if_true, if_false] at hij ⊢ <;>
        exact ⟨hij.2, hij.1⟩

end ArtinGaloisProofs.LevelGaloisStability

namespace ArtinGalois.Fam

theorem galStabIn_holds : GalStabIn := by
  intro B D n cc γ hγ _ u hu a ha
  have e := (ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc).1
  have h1 : u ∈ LevelSubgroupConditions D n cc := e ▸ hu
  have h2 : u⁻¹ ∈ LevelSubgroupConditions D n cc := e ▸ (inv_mem hu)
  exact Subgroup.subset_closure (ArtinGaloisProofs.LevelGaloisStability.one_case n cc h1 h2 a ha)

end ArtinGalois.Fam
