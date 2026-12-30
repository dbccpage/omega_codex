import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.KummerCharacter

noncomputable section

namespace PadicSections
namespace G

open B

attribute [local instance] layerConstantAlgebra

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

abbrev unramifiedZModCharacters (H : Subgroup (towerGaloisGroup₂ k L A l S)) (n : ℕ) : Type :=
  {χ : H →* Multiplicative (ZMod n) // IsOpen {x : H | χ x = 1} ∧
    ∀ I ∈ towerInertiaGroupsOverSet l S, ∀ x : H, (x : towerGaloisGroup₂ k L A l S) ∈ I → χ x = 1}

variable (hK : TowerKummerTheory) (hb : twBase k L A l) (z : ℕ → k) (hz : twRoots k l z)
  (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))

theorem layerKummerMap_range (hC : CanonicalGeneratorExistsUnique) (hex : ∀ V : HPlace k (towerLayerField H), ∃ t, IsUnif V t)
    (hDown : ∀ W : towerPlace k L A l S, ∃ V : HPlace k (towerLayerField H),
      W.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) = V.1)
    (hUp : ∀ V : HPlace k (towerLayerField H), ∃ W : towerPlace k L A l S,
      W.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) = V.1)
    (χ : H →* Multiplicative (ZMod (l ^ 1))) :
    (IsOpen {x : H | χ x = 1} ∧
      ∀ I ∈ towerInertiaGroupsOverSet l S, ∀ x : H, (x : towerGaloisGroup₂ k L A l S) ∈ I → χ x = 1) ↔
      χ ∈ (layerKummerMap hK hb z hz H hH).range := by
  constructor
  · rintro ⟨hop, hur⟩
    obtain ⟨f, hfU, hrel⟩ := (hK k L A l S hb z hz H hH 1).2.1 χ hop
    obtain ⟨D, hD, hoff⟩ := hfU
    have hdiv : ∀ V, ((l ^ 1 : ℕ) : ℤ) ∣ D V := by
      intro V
      by_cases hV : V ∈ layerPlaces₂ H
      · obtain ⟨W, hWV⟩ := hUp V
        have hov : twOverSet k L S _ W.1 := (towerPlace_lies_over_layer H W V hWV).2 hV
        obtain ⟨si, hsi, -⟩ := (hC k L A l S hb z hz W).1
        have hv := (hK k L A l S hb z hz H hH 1).2.2.2.2.2 f ⟨D, hD, hoff⟩ χ hrel W si hsi V hWV
        have h0 : sdEval H χ (placeElement₂ H si 1) = 0 := by
          unfold sdEval
          split_ifs with hp
          · have hpI : placeElement₂ H si 1 ∈ twStab W := by
              simp only [placeElement₂, one_mul, inv_one, mul_one]
              exact (twStab W).pow_mem hsi.1 _
            rw [hur (twStab W) ⟨W, hov, rfl⟩ ⟨_, hp⟩ hpI]; rfl
          · rfl
        rw [h0, ordAt_eq_of_isDivOf₂ hex hD V] at hv
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hv.symm
      · exact hoff V hV
    have hE : (l ^ 1) • D.mapRange (fun a => a / ((l ^ 1 : ℕ) : ℤ)) (by simp) = D := by
      ext V
      rw [Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
      exact Int.mul_ediv_cancel' (hdiv V)
    refine ⟨⟨f, ⟨D.mapRange (fun a => a / ((l ^ 1 : ℕ) : ℤ)) (by simp), ?_⟩⟩, ?_⟩
    · rw [hE]; exact hD
    · exact layerKummerCharacter₂_eq hK hb z hz H hH _ χ hrel
  · rintro ⟨f, rfl⟩
    obtain ⟨hop, hrel⟩ := layerKummerCharacter₂_spec hK hb z hz H hH f
    refine ⟨hop, ?_⟩
    rintro I ⟨W, hov, rfl⟩ x hx
    obtain ⟨si, hsi, -⟩ := (hC k L A l S hb z hz W).1
    have hgen := (hC k L A l S hb z hz W).2 si hsi
    obtain ⟨V, hWV⟩ := hDown W
    obtain ⟨E, hE⟩ := f.2
    have hv := (hK k L A l S hb z hz H hH 1).2.2.2.2.2 _ (divisibleDivisorUnits_mem_layer_unitSet f) _ hrel W si hsi V hWV
    have h0 : sdEval H (layerKummerCharacter₂ hK hb z hz H hH f) (placeElement₂ H si 1) = 0 := by
      rw [hv, ordAt_eq_of_isDivOf₂ hex hE V, Finsupp.smul_apply, nsmul_eq_mul, Int.cast_mul,
        Int.cast_natCast, ZMod.natCast_self, zero_mul]
    exact character_eq_one_on_closure_zpowers H hH si _ hop h0 x (by rw [← hgen]; exact hx)

include hK hb hz hH in
theorem card_characters_eq_card_divisibleDivisorUnits_quot (hC : CanonicalGeneratorExistsUnique) (hex : ∀ V : HPlace k (towerLayerField H), ∃ t, IsUnif V t)
    (hDown : ∀ W : towerPlace k L A l S, ∃ V : HPlace k (towerLayerField H),
      W.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) = V.1)
    (hUp : ∀ V : HPlace k (towerLayerField H), ∃ W : towerPlace k L A l S,
      W.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) = V.1) :
    Nat.card (unramifiedZModCharacters H (l ^ 1)) = Nat.card (divisibleDivisorUnits k (towerLayerField H) (l ^ 1) ⧸
      (twPow (towerLayerField H) (l ^ 1)).subgroupOf (divisibleDivisorUnits k (towerLayerField H) (l ^ 1))) := by
  rw [← layerKummerMap_ker hK hb z hz H hH]
  exact Nat.card_congr ((Equiv.subtypeEquivRight (fun χ =>
    layerKummerMap_range hK hb z hz H hH hC hex hDown hUp χ)).trans
    (QuotientGroup.quotientKerEquivRange _).toEquiv.symm)

end G
end PadicSections

end
