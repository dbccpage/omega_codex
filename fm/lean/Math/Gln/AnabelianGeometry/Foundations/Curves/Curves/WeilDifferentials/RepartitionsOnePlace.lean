import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Statements

universe u

namespace PadicSections
namespace K

open B

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private theorem valuation_uniformizers_eq {V : HPlace k F} {t s : F} (ht : IsUnif V t) (hs : IsUnif V s) :
    V.1.valuation t = V.1.valuation s :=
  le_antisymm (hs.2 t ht.1) (ht.2 s hs.1)

private theorem isUnif_valuation_pos₂ {V : HPlace k F} {t : F} (ht : IsUnif V t) :
    0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)

private theorem exists_const_valuation_sub_lt_one_of_deg_one₃ (V : HPlace k F) (hV : V.deg = 1) (x : F)
    (hx : V.1.valuation x ≤ 1) : ∃ c : k, V.1.valuation (x - algebraMap k F c) < 1 := by
  let N := (V.max).comap V.ring.subtype
  let one : V.ring := ⟨1, V.1.one_mem⟩
  let xr : V.ring := ⟨x, (V.1.valuation_le_one_iff x).1 hx⟩
  have h1 : N.mkQ one ≠ 0 := by
    intro h
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    have h' : V.1.valuation (1 : F) < 1 := h
    simp at h'
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hV (N.mkQ xr)
  rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hc
  have h2 : V.1.valuation (c • (1 : F) - x) < 1 := hc
  rw [Algebra.smul_def, mul_one, Valuation.map_sub_swap] at h2
  exact ⟨c, h2⟩

private theorem repartitions_le_add_single (D : HDiv k F) (V : HPlace k F) :
    RrA D ≤ RrA (D + Finsupp.single V 1) := by
  classical
  intro a ha W s hs
  refine (ha W s hs).trans (zpow_le_zpow_right_of_le_one₀ (isUnif_valuation_pos₂ hs) hs.1.le ?_)
  have h0 : 0 ≤ Finsupp.single V (1 : ℤ) W := by
    rw [Finsupp.single_apply]; split_ifs <;> norm_num
  rw [Finsupp.add_apply]; omega

end

theorem repartitionSpace_add_place : RepartitionSpaceAddPlace.{u} := by
  intro k F _ _ _ hB D V t ht
  classical
  have hV : V.deg = 1 := hB.2.2.2.2 V
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, map_zero])
  have htp := isUnif_valuation_pos₂ ht
  have eV : RrE D V t V = t ^ (-(D V) - 1) := by simp [RrE]
  have eW : ∀ W, W ≠ V → RrE D V t W = 0 := fun W hW => by simp [RrE, hW]
  have hDV : (D + Finsupp.single V (1 : ℤ) : HDiv k F) V = D V + 1 := by simp
  have hDW : ∀ W, W ≠ V → (D + Finsupp.single V (1 : ℤ) : HDiv k F) W = D W := fun W hW => by
    simp [Ne.symm hW]
  have he : RrE D V t ∈ RrA (D + Finsupp.single V 1) := by
    intro W s hs
    by_cases hW : W = V
    · subst hW
      rw [eV, map_zpow₀, valuation_uniformizers_eq ht hs, hDV, show -(D W) - 1 = -(D W + 1) by ring]
    · rw [eW W hW, map_zero]; exact zero_le
  refine ⟨he, ?_, le_antisymm ?_ (sup_le (repartitions_le_add_single D V) ?_)⟩
  · intro h
    have h1 := h V t ht
    rw [eV, map_zpow₀, zpow_le_zpow_iff_right_of_lt_one₀ htp ht.1] at h1
    omega
  · intro a ha
    have hb : V.1.valuation (a V * t ^ (D V + 1)) ≤ 1 := by
      have h1 := ha V t ht
      rw [hDV] at h1
      rw [map_mul, map_zpow₀]
      calc V.1.valuation (a V) * V.1.valuation t ^ (D V + 1)
          ≤ V.1.valuation t ^ (-(D V + 1)) * V.1.valuation t ^ (D V + 1) := by gcongr
        _ = 1 := by rw [← zpow_add₀ htp.ne', neg_add_cancel, zpow_zero]
    obtain ⟨c, hc⟩ := exists_const_valuation_sub_lt_one_of_deg_one₃ V hV _ hb
    have hmem : a - c • RrE D V t ∈ RrA D := by
      intro W s hs
      by_cases hW : W = V
      · subst hW
        have hid : (a - c • RrE D W t) W =
            (a W * t ^ (D W + 1) - algebraMap k F c) * t ^ (-(D W) - 1) := by
          rw [Pi.sub_apply, Pi.smul_apply, eV, Algebra.smul_def, sub_mul, mul_assoc,
            ← zpow_add₀ ht0, show D W + 1 + (-(D W) - 1) = 0 by ring, zpow_zero, mul_one]
        rw [hid, map_mul, map_zpow₀, ← valuation_uniformizers_eq ht hs]
        calc _ ≤ W.1.valuation t * W.1.valuation t ^ (-(D W) - 1) := by
              gcongr; exact ht.2 _ hc
          _ = W.1.valuation t ^ (-(D W)) := by
              rw [← zpow_one_add₀ htp.ne']; congr 1; ring
      · have h1 := ha W s hs
        rw [hDW W hW] at h1
        rw [Pi.sub_apply, Pi.smul_apply, eW W hW, smul_zero, sub_zero]
        exact h1
    rw [Submodule.mem_sup]
    exact ⟨_, hmem, c • RrE D V t,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), sub_add_cancel _ _⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact he

end K
end PadicSections
