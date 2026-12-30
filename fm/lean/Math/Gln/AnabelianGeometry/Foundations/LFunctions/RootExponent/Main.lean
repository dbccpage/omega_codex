import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootExponent.Lemmas
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.CompleteHomogeneousSums

noncomputable section

open scoped Classical
open Filter Topology

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem uniformRootExponentNearOne_of (hFin : FunctionFieldDivisorFiniteness) (hArt : ArtinInducedLFunctionRoots) (hHKr : HeckeLFunctionRoots) : UniformRootExponentNearOne := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hE E _ _ _ _ _ j W s hC M x0 ch hx0 hdeg hH hT
    A hA
  have hl : l.Prime := Fact.out
  have hFP : DivisorPlaceFiniteness ka K := hFin ka K hE.1
  obtain ⟨o, ho, hch⟩ := hH.1
  obtain ⟨Bp0, Bm0, hB0t, hB0n, hB0c, hB0p, -⟩ :=
    hHKr l p hp hlp ka K g K0 om ψ pi hE M ch hH
  have hex : ∀ b : PadicAlgCl l, ∃ r : ℕ, 0 < r ∧ (‖b‖ = 1 → ‖b ^ r - 1‖ < 1) := by
    intro b
    by_cases h1 : ‖b‖ = 1
    · obtain ⟨r, hr, hr1⟩ := unitHasPowerNearOne_holds l b h1
      exact ⟨r, hr, fun _ => hr1⟩
    · exact ⟨1, one_pos, fun h => absurd h h1⟩
  choose rr hrr hrr1 using hex
  set T := A + Bp0 + Bm0 with hTdef
  set R := (T.map rr).prod with hR
  set S := HeckeConductorPlaces M ch with hS
  set D := ∏ x ∈ S, x.deg with hD
  set e := (l - 1) * o * D * R with he
  have hRpos : 0 < R := by
    rw [hR, Nat.pos_iff_ne_zero, Ne, Multiset.prod_eq_zero_iff]
    intro h0
    obtain ⟨w, -, hw⟩ := Multiset.mem_map.1 h0
    exact (hrr w).ne' hw
  have hDpos : 0 < D := Finset.prod_pos fun x _ => one_le_place_deg₂ hFP x
  have hl1 : 0 < l - 1 := by have := hl.two_le; omega
  have he1 : 1 ≤ e := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hl1 ho) hDpos) hRpos
  have hTgood : ∀ b ∈ T, ‖b‖ = 1 → ‖b ^ e - 1‖ < 1 := fun b hb hb1 =>
    norm_pow_sub_one_lt_one_of_dvd b (rr b) e hb1 (hrr1 b hb1)
      ((Multiset.dvd_prod (Multiset.mem_map_of_mem rr hb)).trans (Dvd.intro_left _ rfl))
  have hmA : ∀ b ∈ A, b ∈ T := fun b h =>
    Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inl h)))
  have hmP : ∀ b ∈ Bp0, b ∈ T := fun b h =>
    Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inr h)))
  have hmM : ∀ b ∈ Bm0, b ∈ T := fun b h => Multiset.mem_add.2 (Or.inr h)
  have hgP : ∀ b ∈ Bp0, ‖b ^ e - 1‖ < 1 := fun b h =>
    hTgood b (hmP b h) (hB0n b (Multiset.mem_add.2 (Or.inl h)))
  have hgM : ∀ b ∈ Bm0, ‖b ^ e - 1‖ < 1 := fun b h =>
    hTgood b (hmM b h) (hB0n b (Multiset.mem_add.2 (Or.inr h)))
  refine ⟨e, he1, fun a ha => hTgood a (hmA a ha) (hA.1 a ha),
    ⟨Bp0, Bm0, fun m hm => (hB0t m hm).1, hB0n, hB0c, hB0p, fun b hb => ?_⟩, ?_⟩
  · rcases Multiset.mem_add.1 hb with h | h
    · exact hgP b h
    · exact hgM b h
  intro k N _ _ hNo hNi hNp Cc hCc η
  have hH' := isHecke_pow M ch hH (l ^ k)
  have hT' := trivAt_pow x0 ch hT (l ^ k)
  obtain ⟨Bp, Bm, ht, hn, hcard, hprod, a0, hBm⟩ :=
    hArt l p hp hlp ka K g K0 om ψ pi hE N hNo hNi hNp Cc hCc η M x0 (ch ^ (l ^ k)) hx0 hdeg hH' hT'
  refine ⟨Bp, Bm, fun m hm => (ht m hm).1, hn, hcard, hprod, ?_⟩
  have hq1 := norm_card_pow_sub_one_lt_one (l := l) ka hp hlp
  have hqn : ‖(Nat.card ka : PadicAlgCl l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
  have hoe : orderOf (ch ^ (l ^ k)) ∣ e :=
    (orderOf_char_pow_dvd ch o hch (l ^ k)).trans (Dvd.intro ((l - 1) * D * R) (by rw [he]; ring))
  have hle : (l - 1) ∣ e := Dvd.intro (o * D * R) (by rw [he]; ring)
  have hBmg : ∀ b ∈ Bm, ‖b ^ e - 1‖ < 1 := fun b hb =>
    norm_pow_sub_one_lt_one_of_pow_eq _ hqn hq1 b _ a0 e hoe hle (hBm b hb)
  obtain ⟨a, B0, hB0, hy1, hy2⟩ := indFun_pow_eq_index_and_bounded Cc η hNp
  have hSe : ∀ x ∈ S, x.deg * o ∣ e := fun x hx => by
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun x => x.deg) hx
    exact Dvd.intro ((l - 1) * t * R) (by rw [he, hD, ht]; ring)
  have hBpg : ∀ b ∈ Bp, ‖b ^ e - 1‖ < 1 := by
    refine pow_near_one_of_powerSum_tendsto Bp (fun b hb => hn b (Multiset.mem_add.2 (Or.inl hb))) e
      ((Bm.card : PadicAlgCl l) - (0 + (Cc.index : PadicAlgCl l) *
        ((Bm0.card : PadicAlgCl l) - (Bp0.card : PadicAlgCl l)) +
        (Cc.index : PadicAlgCl l) * ∑ x ∈ S \ HeckeConductorPlaces M (ch ^ (l ^ k)), (x.deg : PadicAlgCl l))) ?_
    intro m hm
    have hcmp := fun N' => norm_trace_comparison_le hFP pi S (HeckeConductorPlaces M (ch ^ (l ^ k)))
      (conductor_pow_subset M ch (l ^ k)) (fun t => indFun Cc η (QuotientGroup.mk t)) Cc.index a
      (fun g' j hj => by simp only [QuotientGroup.mk_pow]; exact hy1 _ j hj) B0 hB0
      (fun g' => hy2 _) ch o ho hch k e he1 hSe m hm N'
    have L1 := tendsto_powerSum_mul_prime_pow_card Bm e hBmg m
    have L2 := tendsto_powerSum_mul_prime_pow_card Bm0 e hgM (m * l ^ k)
    have L3 := tendsto_powerSum_mul_prime_pow_card Bp0 e hgP (m * l ^ k)
    have L4 := squeeze_zero_norm hcmp (tendsto_mul_norm_prime_pow_sub_zero B0 a)
    refine (L1.sub ((L4.add ((L2.sub L3).const_mul (Cc.index : PadicAlgCl l))).add
      tendsto_const_nhds)).congr fun N' => ?_
    have hpos : 1 ≤ e * m * l ^ N' := Nat.mul_pos (Nat.mul_pos he1 hm) (pow_pos hl.pos _)
    have hpos' : 1 ≤ e * (m * l ^ k) * l ^ N' :=
      Nat.mul_pos (Nat.mul_pos he1 (Nat.mul_pos hm (pow_pos hl.pos _))) (pow_pos hl.pos _)
    have h1 := (ht (e * m * l ^ N') hpos).1
    have h2 := (hB0t (e * (m * l ^ k) * l ^ N') hpos').1
    have hidx : e * m * l ^ N' * l ^ k = e * (m * l ^ k) * l ^ N' := by ring
    simp only [hidx, h1, h2]
    ring
  intro b hb
  rcases Multiset.mem_add.1 hb with h | h
  · exact hBpg b h
  · exact hBmg b h

end FunctionFieldLFunctionRoots
end G
end PadicSections
