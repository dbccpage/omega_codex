import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaIndex.PlaceBelowKummer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Uniformizer

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

abbrev intermediateFieldPlaceBelow (M : IntermediateField L (twT k L A l S)) (W : towerPlace k L A l S) :
    ValuationSubring M :=
  W.1.comap (algebraMap M (twT k L A l S))

set_option maxHeartbeats 800000 in
theorem canonicalElement_generates_layer_stabilizer (hB : twBase k L A l) (z : ℕ → k) (hz : twRoots k l z)
    (W : towerPlace k L A l S) (si : towerGaloisGroup₂ k L A l S) (hsi : twCan z W si)
    (N : Subgroup (towerGaloisGroup₂ k L A l S)) [N.Normal] (hN : IsOpen (N : Set (towerGaloisGroup₂ k L A l S)))
    (x : HPlace k L) (hx : W.1.comap (algebraMap L (twT k L A l S)) = x.1) (t : L)
    (ht : IsUnif x t) :
    haveI : IsGalois L (IntermediateField.fixedField N) := isGalois_fixedField_of_isOpen_tower N hN
    ∃ (γ : ℕ) (π : IntermediateField.fixedField N), π ≠ 0 ∧
      (intermediateFieldPlaceBelow (IntermediateField.fixedField N) W).valuation π < 1 ∧
      (∀ y : IntermediateField.fixedField N, y ≠ 0 → ∃ j : ℤ,
        (intermediateFieldPlaceBelow (IntermediateField.fixedField N) W).valuation y =
          (intermediateFieldPlaceBelow (IntermediateField.fixedField N) W).valuation π ^ j) ∧
      (intermediateFieldPlaceBelow (IntermediateField.fixedField N) W).valuation
          (algebraMap L (IntermediateField.fixedField N) t) =
        (intermediateFieldPlaceBelow (IntermediateField.fixedField N) W).valuation π ^ (l ^ γ) ∧
      (∀ j : ℕ, si ^ j ∈ N ↔ l ^ γ ∣ j) ∧
      ∀ τ ∈ valuationDecompositionGroup (F' := L) (intermediateFieldPlaceBelow (IntermediateField.fixedField N) W),
        ∃ j : ℕ, τ = AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) (si ^ j) := by
  classical
  set M := IntermediateField.fixedField N with hMdef
  have hl : l.Prime := hB.2.2.2.2.1
  haveI : Fact l.Prime := ⟨hl⟩
  haveI : IsAlgClosed k := hB.1
  have hL : IsFunField k L := hB.2.1
  haveI : IsGalois L M := isGalois_fixedField_of_isOpen_tower N hN
  haveI : FiniteDimensional L M := finiteDimensional_openLayer N hN
  letI : Algebra k M := RingHom.toAlgebra ((algebraMap L M).comp (algebraMap k L))
  haveI : IsScalarTower k L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set Wm := intermediateFieldPlaceBelow M W with hWm
  have hWtop : Wm ≠ ⊤ := comap_towerPlace_layer_ne_top M W x hx t ht
  have hk : ∀ c : k, algebraMap k M c ∈ Wm := fun c => const_mem_comap_towerPlace_layer M W c
  have hV : Wm.comap (algebraMap L M) = x.1 := comap_comap_towerPlace_layer_eq M W x hx
  obtain ⟨π, hπ0, hπ1, hgen, hpt, -⟩ := exists_uniformizer_pow_card_decomposition hL Wm hWtop hk x hV ht
  set D := valuationDecompositionGroup (F' := L) Wm with hD
  obtain ⟨a, ha⟩ := (galois_towerGroup_isProL k L A l S hB).2.2.2 N inferInstance hN
  have hdvd : Nat.card D ∣ l ^ a := by
    rw [← ha, ← card_aut_fixedField_eq_index_tower N hN]; exact Subgroup.card_subgroup_dvd_card D
  obtain ⟨γ, -, hγ⟩ := (Nat.dvd_prime_pow hl).1 hdvd
  set s := AlgEquiv.restrictNormalHom M si with hs
  have hsD : s ∈ D := fun a => restrictNormalHom_mem_comap_towerPlace_iff M W si hsi.1 a
  have hπT : (π : twT k L A l S) ≠ 0 := fun h => hπ0 (Subtype.ext h)
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero x ht (by rw [h, map_zero])
  have htT : W.1.valuation (algebraMap L (twT k L A l S) t) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 ht0)
  have e3 : W.1.valuation ((π : twT k L A l S) ^ (l ^ γ)) =
      W.1.valuation (algebraMap L (twT k L A l S) t) := by
    have e1 : Wm.valuation (π ^ (l ^ γ)) = Wm.valuation (algebraMap L M t) := by
      rw [map_pow, hpt, hγ]
    have e2 := (valuation_comap_eq_iff₂ (algebraMap M (twT k L A l S)) W.1 _ _).1 e1
    rw [map_pow, ← IsScalarTower.algebraMap_apply] at e2
    exact e2
  have hval : W.1.valuation ((π : twT k L A l S) ^ (l ^ γ) *
      algebraMap L (twT k L A l S) t ^ (-(1 : ℤ))) = 1 := by
    rw [map_mul, map_zpow₀, e3, zpow_neg, zpow_one, mul_inv_cancel₀ htT]
  have h1 := hsi.2 x hx t ht γ 1 (π : twT k L A l S) hπT hval
  rw [zpow_one] at h1
  have hiter := valuation_pow_ratio_sub_const_pow_lt_one W.1 si hsi.1 (algebraMap k L (z γ)) (W.2.2 _) _ hπT h1
  have hkey : ∀ j : ℕ, si ^ j ∈ N → l ^ γ ∣ j := by
    intro j hj
    have hfix : (si ^ j) (π : twT k L A l S) = π := (mem_iff_fix_fixedField_of_isOpen_tower N hN (si ^ j)).1 hj _ π.2
    have h2 := hiter j
    rw [hfix, div_self hπT] at h2
    letI : Algebra k (twT k L A l S) :=
      RingHom.toAlgebra ((algebraMap L (twT k L A l S)).comp (algebraMap k L))
    have e4 : (1 : twT k L A l S) - algebraMap L (twT k L A l S) (algebraMap k L (z γ)) ^ j =
        algebraMap k (twT k L A l S) (1 - z γ ^ j) := by
      change _ = algebraMap L (twT k L A l S) (algebraMap k L (1 - z γ ^ j))
      simp
    rw [e4] at h2
    have h5 := const_eq_zero_of_valuation_lt_one W.1 (fun c => W.2.2 c) _ h2
    have h6 : z γ ^ j = 1 := (sub_eq_zero.1 h5).symm
    exact ((hz γ).1.pow_eq_one_iff_dvd j).1 h6
  have hfixN : ∀ g : towerGaloisGroup₂ k L A l S, AlgEquiv.restrictNormalHom M g = 1 → g ∈ N := by
    intro g hg
    exact (mem_iff_fix_fixedField_of_isOpen_tower N hN g).2 ((tower_restrictNormalHom_eq_one_iff M g).1 hg)
  have hpowN : si ^ (l ^ γ) ∈ N := by
    apply hfixN
    have h7 := orderOf_dvd_natCard (⟨s, hsD⟩ : D)
    rw [hγ] at h7
    have h8 := orderOf_dvd_iff_pow_eq_one.1 h7
    rw [map_pow]
    exact congrArg Subtype.val h8
  have hiff : ∀ j : ℕ, si ^ j ∈ N ↔ l ^ γ ∣ j := fun j =>
    ⟨hkey j, fun ⟨q, hq⟩ => by rw [hq, pow_mul]; exact N.pow_mem hpowN q⟩
  have hord : orderOf (⟨s, hsD⟩ : D) = l ^ γ := by
    apply Nat.dvd_antisymm
    · rw [← hγ]; exact orderOf_dvd_natCard _
    · apply hkey
      apply hfixN
      rw [map_pow]
      exact congrArg Subtype.val (pow_orderOf_eq_one (⟨s, hsD⟩ : D))
  have htop : Subgroup.zpowers (⟨s, hsD⟩ : D) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, hγ]
  refine ⟨γ, π, hπ0, hπ1, hgen, by rw [hpt, hγ], hiff, fun τ hτ => ?_⟩
  have hm : (⟨τ, hτ⟩ : D) ∈ Subgroup.zpowers (⟨s, hsD⟩ : D) := by
    rw [htop]; exact Subgroup.mem_top _
  rw [← mem_powers_iff_mem_zpowers] at hm
  obtain ⟨j, hj⟩ := hm
  refine ⟨j, ?_⟩
  rw [map_pow]
  exact (congrArg Subtype.val hj).symm

end G
end PadicSections

end
