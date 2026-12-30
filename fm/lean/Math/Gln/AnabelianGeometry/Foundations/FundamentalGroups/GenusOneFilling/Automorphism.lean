import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.AutomorphismPlaces

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusRestrictsSubtower

open B CompatibleAutomorphismTransport TowerTransport₂ FrobeniusSubtowerRestriction

theorem frobeniusRestrictsToSubtower_holds : PadicSections.G.GenusOneFreeBasis.FrobeniusRestrictsToSubtower := by
  intro k L A _ _ _ _ _ l hB n m S σ _ _ Q ph hF hK
  unfold PadicSections.G.twBase at hB
  obtain ⟨hk, -, hA, hAlg, -, -⟩ := hB
  have := hk
  have := hA
  have := hAlg
  obtain ⟨hQ, h2, h3, h4, h5, -⟩ := hF
  obtain ⟨thL, hthL⟩ := exists_ringEquiv_restrict_functionField ph h2 h3
  obtain ⟨thK, hthK⟩ := exists_ringEquiv_const_eq_pow ph hQ h4
  obtain ⟨ps, hps⟩ := exists_ringEquiv_extend_isAlgClosed (twT k L A l (Set.range S)) ph
  have hc : Compat thL ps := fun x => by
    have h := hps (algebraMap L (twT k L A l (Set.range S)) x)
    rw [hthL] at h
    exact h
  have hkc : Compat thK thL := fun c => by
    apply (algebraMap L (twT k L A l (Set.range S))).injective
    rw [← hthL, h4, hthK, map_pow, map_pow]
  have hPl : ∀ i x, x ∈ (S i).1 ↔ thL x ∈ (S i).1 := by
    intro i
    obtain ⟨W, hW⟩ := PadicSections.G.PlacesAboveRestriction.exists_over (F' := twT k L A l (Set.range S)) (S i).1
    obtain ⟨V, hV, he⟩ := (hK i W).1 ⟨S i, rfl, hW⟩
    rw [Set.mem_singleton_iff] at hV
    rw [hV] at he
    intro x
    have a1 : x ∈ (S i).1 ↔ ph (algebraMap L _ x) ∈ W := by
      rw [← he]; exact Iff.rfl
    have a2 : thL x ∈ (S i).1 ↔ algebraMap L (twT k L A l (Set.range S)) (thL x) ∈ W := by
      rw [← hW]; exact Iff.rfl
    rw [a1, a2, hthL]
  have hPlS : ∀ V ∈ Set.range (S ∘ σ), ∀ x, x ∈ V.1 ↔ thL x ∈ V.1 := by
    rintro _ ⟨j, rfl⟩
    exact hPl (σ j)
  have hSet : PlaceSetsCorrespond thL (Set.range (S ∘ σ)) (Set.range (S ∘ σ)) :=
    ⟨fun V hV => ⟨V, hV, hPlS V hV⟩, fun V hV => ⟨V, hV, hPlS V hV⟩⟩
  have hmap := unramifiedTower_transport_eq hkc hc l hSet
  have hBk : ∀ y : A, ps.symm y ∈ twT k L A l (Set.range (S ∘ σ)) ↔
      y ∈ twT k L A l (Set.range (S ∘ σ)) := fun y => by
    have := SetLike.ext_iff.1 hmap y
    rwa [mem_ifPre] at this
  have hfw : ∀ y : A, y ∈ twT k L A l (Set.range (S ∘ σ)) → ps y ∈ twT k L A l (Set.range (S ∘ σ)) :=
    fun y hy => (hBk (ps y)).1 (by rwa [RingEquiv.symm_apply_apply])
  have hbw : ∀ y : A, y ∈ twT k L A l (Set.range (S ∘ σ)) →
      ps.symm y ∈ twT k L A l (Set.range (S ∘ σ)) := fun y hy => (hBk y).2 hy
  let ph' : twT k L A l (Set.range (S ∘ σ)) ≃+* twT k L A l (Set.range (S ∘ σ)) :=
    { toFun := fun x => ⟨ps x, hfw x x.2⟩, invFun := fun y => ⟨ps.symm y, hbw y y.2⟩,
      left_inv := fun x => Subtype.ext (ps.symm_apply_apply _),
      right_inv := fun y => Subtype.ext (ps.apply_symm_apply _),
      map_mul' := fun x y => Subtype.ext (by simp), map_add' := fun x y => Subtype.ext (by simp) }
  have hph' : ∀ x, (ph' x : A) = ps x := fun _ => rfl
  have hL' : ∀ x, ph' (algebraMap L _ x) = algebraMap L _ (thL x) := fun x => Subtype.ext (hc x)
  have hLs : ∀ x, ph'.symm (algebraMap L _ x) = algebraMap L _ (thL.symm x) :=
    fun x => Subtype.ext (compat_symm hc x)
  have itA : ∀ (m : ℕ) (z : twT k L A l (Set.range (S ∘ σ))),
      (((⇑ph')^[m] z : twT k L A l (Set.range (S ∘ σ))) : A) = (⇑ps)^[m] (z : A) := by
    intro m
    induction m with
    | zero => intro z; rfl
    | succ m ih => intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hph', ih]
  have itB : ∀ (m : ℕ) (w : twT k L A l (Set.range S)),
      (((⇑ph)^[m] w : twT k L A l (Set.range S)) : A) = (⇑ps)^[m] (w : A) := by
    intro m
    induction m with
    | zero => intro w; rfl
    | succ m ih => intro w; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hps, ih]
  have hle := UnramifiedOutsideMonotone.unramifiedTower_mono k L A l (Set.range_comp_subset_range σ S)
  refine ⟨ph', ?_, ?_, ?_⟩
  · unfold PadicSections.G.twFrob
    refine ⟨hQ, fun x => ⟨thL x, hL' x⟩, fun x => ⟨thL.symm x, hLs x⟩, ?_, ?_, ?_⟩
    · intro c
      rw [hL', hkc, hthK, map_pow, map_pow]
    · intro x
      have hfin := (h5 x).image Subtype.val
      refine Set.Finite.of_finite_image (hfin.subset ?_) Subtype.val_injective.injOn
      rintro _ ⟨y, ⟨j, rfl⟩, rfl⟩
      refine ⟨(⇑ph)^[j] (algebraMap L _ x), ⟨j, rfl⟩, ?_⟩
      rw [itA, itB]
      rfl
    · intro W
      refine over_iff thL _ hPlS W _ (fun x => ?_)
      show ph' (algebraMap L _ x) ∈ W ↔ algebraMap L _ (thL x) ∈ W
      rw [hL']
  · intro i W
    refine over_iff thL _ (fun V hV => ?_) W _ (fun x => ?_)
    · rw [Set.mem_singleton_iff] at hV
      rw [hV]
      exact hPl (σ i)
    · show ph' (algebraMap L _ x) ∈ W ↔ algebraMap L _ (thL x) ∈ W
      rw [hL']
  · intro x
    exact ⟨⟨x, hle x.2⟩, rfl, (hps _).symm⟩

end FrobeniusRestrictsSubtower
end G
end PadicSections
