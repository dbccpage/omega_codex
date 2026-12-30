import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RepartitionsMonotone

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.K

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_uniformizer_eq₃ {V : HPlace k F} {t s : F} (ht : IsUnif V t) (hs : IsUnif V s) :
    V.1.valuation t = V.1.valuation s :=
  le_antisymm (hs.2 t ht.1) (ht.2 s hs.1)

theorem valuation_uniformizer_pos₅ {V : HPlace k F} {t : F} (ht : IsUnif V t) :
    0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)

theorem mem_repartitionSpace_of_valuation_le (D : HDiv k F) {V : HPlace k F} {t : F} (ht : IsUnif V t)
    (a : HPlace k F → F)
    (hoff : ∀ W : HPlace k F, W ≠ V → ∀ s : F, IsUnif W s →
      W.1.valuation (a W) ≤ W.1.valuation s ^ (-(D W)))
    (hV : V.1.valuation (a V) ≤ V.1.valuation t ^ (-(D V))) : a ∈ RrA D := by
  intro W s hs
  by_cases h : W = V
  · subst h; rw [← valuation_uniformizer_eq₃ ht hs]; exact hV
  · exact hoff W h s hs

theorem adeleSpaceAddPlace_holds : AdeleSpaceAddPlace k F := by
  intro D V t ht hV
  classical
  set N := (V.max).comap V.ring.subtype with hN
  have hpos : 0 < Module.finrank k (V.ring ⧸ N) := by
    have : V.deg = Module.finrank k (V.ring ⧸ N) := rfl
    omega
  have : FiniteDimensional k (V.ring ⧸ N) := Module.finite_of_finrank_pos hpos
  let b : Module.Basis (Fin V.deg) k (V.ring ⧸ N) := Module.finBasisOfFinrankEq k _ rfl
  choose y hy using fun i => Submodule.Quotient.mk_surjective N (b i)
  have hmk : ∀ c : Fin V.deg → k,
      Submodule.Quotient.mk (p := N) (∑ i, c i • y i) = ∑ i, c i • b i := fun c => by
    rw [← Submodule.mkQ_apply, map_sum]
    simp only [map_smul, Submodule.mkQ_apply, hy]
  set m := D V with hm
  set c0 := V.1.valuation t with hc0
  have hc0p : 0 < c0 := valuation_uniformizer_pos₅ ht
  have hyp375 : c0 ≠ 0 := hc0p.ne'
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, map_zero])
  let e : Fin V.deg → (HPlace k F → F) := fun i => Function.update 0 V ((y i : F) * t ^ (-m - 1))
  have eV : ∀ (c : Fin V.deg → k), (∑ i, c i • e i) V = (∑ i, c i • (y i : F)) * t ^ (-m - 1) := by
    intro c
    rw [Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [e]
  have eW : ∀ (c : Fin V.deg → k) (W : HPlace k F), W ≠ V → (∑ i, c i • e i) W = 0 := by
    intro c W hW
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [e, hW]
  have hDV : (D + Finsupp.single V (1 : ℤ)) V = m + 1 := by simp [hm]
  have hDW : ∀ W, W ≠ V → (D + Finsupp.single V (1 : ℤ)) W = D W := fun W hW => by
    simp [Ne.symm hW]
  have hyle : ∀ i, V.1.valuation (y i : F) ≤ 1 := fun i =>
    (V.1.valuation_le_one_iff _).2 (y i).2
  have hmem : ∀ i, e i ∈ RrA (D + Finsupp.single V 1) := by
    intro i
    refine mem_repartitionSpace_of_valuation_le _ ht _ (fun W hW s hs => ?_) ?_
    · simp [e, hW]
    · simp only [e, Function.update_self]
      rw [hDV, map_mul, map_zpow₀, ← hc0, show -(m + 1) = -m - 1 by ring]
      exact mul_le_of_le_one_left' (hyle i)
  refine ⟨e, hmem, le_antisymm ?_ (sup_le (repartitions_le_of_le ?_) ?_), ?_⟩
  · intro a ha
    have haV := ha V t ht
    rw [hDV] at haV
    set z := a V * t ^ (m + 1) with hz
    have hzle : V.1.valuation z ≤ 1 := by
      rw [hz, map_mul, map_zpow₀, ← hc0]
      calc V.1.valuation (a V) * c0 ^ (m + 1) ≤ c0 ^ (-(m + 1)) * c0 ^ (m + 1) := by gcongr
        _ = 1 := by rw [← zpow_add₀ hyp375, neg_add_cancel, zpow_zero]
    let zr : V.ring := ⟨z, (V.1.valuation_le_one_iff _).1 hzle⟩
    set c := b.repr (Submodule.Quotient.mk zr) with hc
    have hsum : Submodule.Quotient.mk zr = ∑ i, c i • b i := (b.sum_repr _).symm
    set s : V.ring := ∑ i, c i • y i with hs
    have hs' : ((s : V.ring) : F) = ∑ i, c i • (y i : F) := by
      rw [hs, Submodule.coe_sum]; rfl
    have hq : Submodule.Quotient.mk (p := N) (zr - s) = 0 := by
      rw [Submodule.Quotient.mk_sub, hsum, hs, hmk, sub_self]
    rw [Submodule.Quotient.mk_eq_zero] at hq
    have hq' : V.1.valuation (z - ∑ i, c i • (y i : F)) < 1 := by
      have : V.1.valuation (((zr - s : V.ring)) : F) < 1 := hq
      rwa [Submodule.coe_sub, hs'] at this
    have hq2 := ht.2 _ hq'
    have hdiff : a - ∑ i, c i • e i ∈ RrA D := by
      refine mem_repartitionSpace_of_valuation_le _ ht _ (fun W hW s' hs'' => ?_) ?_
      · rw [Pi.sub_apply, eW c W hW, sub_zero]
        have := ha W s' hs''
        rwa [hDW W hW] at this
      · rw [Pi.sub_apply, eV c]
        have hid : a V - (∑ i, c i • (y i : F)) * t ^ (-m - 1) =
            (z - ∑ i, c i • (y i : F)) * t ^ (-m - 1) := by
          rw [sub_mul, hz, mul_assoc, ← zpow_add₀ ht0, show m + 1 + (-m - 1) = 0 by ring,
            zpow_zero, mul_one]
        rw [hid, map_mul, map_zpow₀, ← hc0]
        calc _ ≤ c0 * c0 ^ (-m - 1) := by gcongr
          _ = c0 ^ (-m) := by rw [← zpow_one_add₀ hyp375]; congr 1; ring
    rw [← sub_add_cancel a (∑ i, c i • e i)]
    exact Submodule.add_mem_sup hdiff (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · intro W
    simp only [Finsupp.coe_add, Pi.add_apply, le_add_iff_nonneg_right]
    rw [Finsupp.single_apply]; split_ifs <;> norm_num
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hmem i
  · intro c hc
    have h1 := hc V t ht
    rw [eV c, map_mul, map_zpow₀, ← hc0] at h1
    have h2 : V.1.valuation (∑ i, c i • (y i : F)) < 1 := by
      have h3 : V.1.valuation (∑ i, c i • (y i : F)) ≤ c0 := by
        calc _ = V.1.valuation (∑ i, c i • (y i : F)) * c0 ^ (-m - 1) * c0 ^ (m + 1) := by
              rw [mul_assoc, ← zpow_add₀ hyp375, show -m - 1 + (m + 1) = 0 by ring, zpow_zero,
                mul_one]
          _ ≤ c0 ^ (-m) * c0 ^ (m + 1) := by gcongr
          _ = c0 := by rw [← zpow_add₀ hyp375, show -m + (m + 1) = 1 by ring, zpow_one]
      exact h3.trans_lt ht.1
    set s : V.ring := ∑ i, c i • y i with hs
    have hs' : ((s : V.ring) : F) = ∑ i, c i • (y i : F) := by
      rw [hs, Submodule.coe_sum]; rfl
    have hq : Submodule.Quotient.mk (p := N) s = 0 := by
      rw [Submodule.Quotient.mk_eq_zero]
      show V.1.valuation ((s : V.ring) : F) < 1
      rw [hs']; exact h2
    have hb0 : ∑ i, c i • b i = 0 := by
      rw [← hq, hs, hmk]
    exact funext (Fintype.linearIndependent_iff.1 b.linearIndependent c hb0)

end G
end PadicSections
