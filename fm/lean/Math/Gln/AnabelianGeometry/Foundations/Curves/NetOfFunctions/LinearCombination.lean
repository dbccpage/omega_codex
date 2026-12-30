import Gln.AnabelianGeometry.Foundations.Curves.Nets.MembersThroughPoint
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.DivisorOfScalarMultiple
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorIsPoleDivisor
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G

open PadicSections.B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def NetFunction (y g : F) (s : Fin 3 → k) : F :=
  algebraMap k F (s 0) + algebraMap k F (s 1) * y + algebraMap k F (s 2) * g

theorem netFunction_add (y g : F) (a b : Fin 3 → k) :
    NetFunction y g (a + b) = NetFunction y g a + NetFunction y g b := by
  simp only [NetFunction, Pi.add_apply, map_add]; ring

theorem netFunction_smul (y g : F) (c : k) (a : Fin 3 → k) :
    NetFunction y g (c • a) = algebraMap k F c * NetFunction y g a := by
  simp only [NetFunction, Pi.smul_apply, smul_eq_mul, map_mul]; ring

theorem netFunction_sub (y g : F) (c : k) (a b : Fin 3 → k) :
    NetFunction y g (a - c • b) = NetFunction y g a - algebraMap k F c * NetFunction y g b := by
  simp only [NetFunction, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul]; ring

theorem netFunction_zero (y g : F) : NetFunction y g (0 : Fin 3 → k) = 0 := by
  simp [NetFunction]

theorem place_valuation_algebraMap_le_one₆ (x : HPlace k F) (c : k) : x.1.valuation (algebraMap k F c) ≤ 1 :=
  (x.1.valuation_le_one_iff _).2 (x.2.1 c)

theorem exists_const_valuation_sub_lt_one₂ (x : HPlace k F) (hdeg : x.deg = 1) (u : F) (hu : x.1.valuation u ≤ 1) :
    ∃ c : k, x.1.valuation (u - algebraMap k F c) < 1 := by
  have hu' : u ∈ x.ring := (x.1.valuation_le_one_iff u).1 hu
  have h1 : (1 : F) ∈ x.ring := x.1.one_mem
  unfold HPlace.deg at hdeg
  have hne : (Submodule.Quotient.mk (⟨1, h1⟩ : x.ring) :
      x.ring ⧸ (x.max).comap x.ring.subtype) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    have h2 : x.1.valuation (1 : F) < 1 := h
    rw [map_one] at h2
    exact lt_irrefl _ h2
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hdeg
    (Submodule.Quotient.mk (⟨u, hu'⟩ : x.ring))
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  have h3 : x.1.valuation (c • (1 : F) - u) < 1 := hc
  refine ⟨c, ?_⟩
  rw [← Valuation.map_neg, neg_sub, Algebra.algebraMap_eq_smul_one]
  exact h3

end

theorem membersThroughPointHyperplaneEff_holds (k F : Type) [Field k] [Field F] [Algebra k F] : MembersThroughPointHyperplaneEff k F := by
  intro y g F0 hF hk hF0 hli hyL hgL hbpf x
  have := hk
  have hdiv := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ (k := k) (F := F) hF).2
  obtain ⟨t, ht⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ (k := k) (F := F) hF).1 x
  have hdeg : x.deg = 1 := (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1 x
  have hn : 0 ≤ F0 x := by simpa using (Finsupp.le_def.1 hF0) x
  have h0t : 0 < x.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero x ht)
  have h1t : x.1.valuation t < 1 := ht.1
  have hfne : ∀ s : Fin 3 → k, s ≠ 0 → NetFunction y g s ≠ 0 := by
    intro s hs h0
    apply hs
    have := Fintype.linearIndependent_iff.1 hli s (by
      simpa [Fin.sum_univ_three, Algebra.smul_def, NetFunction] using h0)
    funext i
    exact this i
  have hone : 1 ≤ x.1.valuation t ^ (-(F0 x)) := by
    rw [← zpow_zero (x.1.valuation t)]
    exact (zpow_le_zpow_iff_right_of_lt_one₀ h0t h1t).2 (by omega)
  have hA : ∀ s : Fin 3 → k, x.1.valuation (NetFunction y g s) ≤ x.1.valuation t ^ (-(F0 x)) := by
    intro s
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ((place_valuation_algebraMap_le_one₆ x _).trans hone) ?_) ?_
    · rw [map_mul]; exact (mul_le_of_le_one_left' (place_valuation_algebraMap_le_one₆ x _)).trans (hyL x t ht)
    · rw [map_mul]; exact (mul_le_of_le_one_left' (place_valuation_algebraMap_le_one₆ x _)).trans (hgL x t ht)
  have hMem : ∀ s D, IsNetMember y g F0 s D →
      x.1.valuation (NetFunction y g s) = x.1.valuation t ^ (D x - F0 x) := by
    intro s D h
    have h2 := h x t ht
    rw [Finsupp.sub_apply] at h2
    exact h2
  have hB : ∀ s D, IsNetMember y g F0 s D → (1 ≤ D x ↔
      x.1.valuation (NetFunction y g s) ≤ x.1.valuation t ^ (1 - F0 x)) := by
    intro s D h
    rw [hMem s D h, zpow_le_zpow_iff_right_of_lt_one₀ h0t h1t]
    omega
  let S : Submodule k (Fin 3 → k) :=
    { carrier := {s | x.1.valuation (NetFunction y g s) ≤ x.1.valuation t ^ (1 - F0 x)}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, netFunction_add] at *
        exact Valuation.map_add_le _ ha hb
      zero_mem' := by simp [netFunction_zero]
      smul_mem' := fun c a ha => by
        simp only [Set.mem_ofPred_eq, netFunction_smul, map_mul] at *
        exact (mul_le_of_le_one_left' (place_valuation_algebraMap_le_one₆ x _)).trans ha }
  have hSm : ∀ s, s ∈ S ↔ x.1.valuation (NetFunction y g s) ≤ x.1.valuation t ^ (1 - F0 x) :=
    fun s => Iff.rfl
  obtain ⟨s0, D0, hs0, hm0, hD0x⟩ := hbpf x
  have hvs0 : x.1.valuation (NetFunction y g s0) = x.1.valuation t ^ (-(F0 x)) := by
    rw [hMem s0 D0 hm0, hD0x, zero_sub]
  have hs0S : s0 ∉ S := by
    rw [hSm, hvs0, zpow_le_zpow_iff_right_of_lt_one₀ h0t h1t]
    omega
  have ha0 : NetFunction y g s0 ≠ 0 := hfne s0 hs0
  have hva : 0 < x.1.valuation (NetFunction y g s0) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha0)
  have hD' : ∀ s, ∃ c : k, s - c • s0 ∈ S := by
    intro s
    have hu : x.1.valuation (NetFunction y g s / NetFunction y g s0) ≤ 1 := by
      rw [map_div₀, div_le_one₀ hva, hvs0]
      exact hA s
    obtain ⟨c, hc⟩ := exists_const_valuation_sub_lt_one₂ x hdeg _ hu
    refine ⟨c, ?_⟩
    rw [hSm]
    have e : NetFunction y g (s - c • s0) =
        (NetFunction y g s / NetFunction y g s0 - algebraMap k F c) * NetFunction y g s0 := by
      rw [netFunction_sub, sub_mul, div_mul_cancel₀ _ ha0]
    calc x.1.valuation (NetFunction y g (s - c • s0))
        = x.1.valuation (NetFunction y g s / NetFunction y g s0 - algebraMap k F c) *
            x.1.valuation (NetFunction y g s0) := by rw [e, map_mul]
      _ ≤ x.1.valuation t * x.1.valuation t ^ (-(F0 x)) := by
          rw [hvs0]; exact mul_le_mul' (ht.2 _ hc) le_rfl
      _ = x.1.valuation t ^ (1 - F0 x) := by
          rw [sub_eq_add_neg, zpow_add₀ h0t.ne', zpow_one]
  have hlt : S < ⊤ := lt_top_iff_ne_top.2 fun h => hs0S (by rw [h]; exact Submodule.mem_top)
  obtain ⟨l, hl0, hSl⟩ := S.exists_le_ker_of_lt_top hlt
  have hls0 : l s0 ≠ 0 := by
    intro h0
    apply hl0
    refine LinearMap.ext fun s => ?_
    obtain ⟨c, hc⟩ := hD' s
    have h1 := LinearMap.mem_ker.1 (hSl hc)
    rw [map_sub, map_smul, h0, smul_zero, sub_zero] at h1
    simpa using h1
  have hkey : ∀ s, l s = 0 ↔ s ∈ S := by
    intro s
    constructor
    · intro h
      obtain ⟨c, hc⟩ := hD' s
      have h1 := LinearMap.mem_ker.1 (hSl hc)
      rw [map_sub, map_smul, h, zero_sub, neg_eq_zero, smul_eq_mul] at h1
      have hc0 : c = 0 := (mul_eq_zero.1 h1).resolve_right hls0
      rw [hc0, zero_smul, sub_zero] at hc
      exact hc
    · intro h
      exact LinearMap.mem_ker.1 (hSl h)
  refine ⟨l, hl0, fun s hs => ?_, fun hx s => ?_⟩
  · rw [hkey, hSm]
    constructor
    · intro hP
      obtain ⟨D1, hD1⟩ := hdiv (NetFunction y g s) (hfne s hs)
      have hm : IsNetMember y g F0 s (D1 + F0) := by
        unfold IsNetMember
        rw [add_sub_cancel_right]
        exact hD1
      exact ⟨D1 + F0, hm, (hB s _ hm).2 hP⟩
    · rintro ⟨D, hm, h1⟩
      exact (hB s D hm).1 h1
  · rw [hkey, hSm, hx, sub_zero, zpow_one]
    exact ⟨fun h => h.trans_lt ht.1, fun h => ht.2 _ h⟩

end G
end PadicSections
