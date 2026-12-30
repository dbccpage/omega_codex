import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootExponent.UnitPowerSums

noncomputable section

open scoped Classical
open Filter Topology

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime]

theorem near_one_of_powerSum_tendsto (W : Multiset (PadicAlgCl l)) (hW : ∀ w ∈ W, ‖w‖ = 1)
    (Kc : PadicAlgCl l)
    (hT : ∀ m : ℕ, 1 ≤ m → Tendsto (fun N : ℕ => ps W (m * l ^ N)) atTop (𝓝 Kc)) :
    ∀ w ∈ W, ‖w - 1‖ < 1 := by
  have hex : ∀ w : PadicAlgCl l, ∃ r : ℕ, ∃ ζ : PadicAlgCl l,
      0 < r ∧ (‖w‖ = 1 → ζ ^ r = 1 ∧ ‖w - ζ‖ < 1) := by
    intro w
    by_cases h1 : ‖w‖ = 1
    · obtain ⟨r, hr, hr1⟩ := unitHasPowerNearOne_holds l w h1
      obtain ⟨ζ, hζ, hζ1⟩ := exists_rootOfUnity_norm_sub_lt_one w r hr hr1
      exact ⟨r, ζ, hr, fun _ => ⟨hζ, hζ1⟩⟩
    · exact ⟨1, 1, one_pos, fun h => absurd h h1⟩
  choose rr zz hrr hzz using hex
  set R := (W.map rr).prod with hR
  have hRpos : 0 < R := by
    rw [hR, Nat.pos_iff_ne_zero, Ne, Multiset.prod_eq_zero_iff]
    intro h0
    obtain ⟨w, -, hw⟩ := Multiset.mem_map.1 h0
    exact (hrr w).ne' hw
  have hzR : ∀ w ∈ W, zz w ^ R = 1 := by
    intro w hw
    obtain ⟨t, ht⟩ : rr w ∣ R := Multiset.dvd_prod (Multiset.mem_map_of_mem rr hw)
    rw [ht, pow_mul, (hzz w (hW w hw)).1, one_pow]
  have hzn : ∀ w ∈ W, ‖zz w‖ = 1 := by
    intro w hw
    have h1 : ‖zz w‖ ^ R = 1 := by rw [← norm_pow, hzR w hw, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hRpos.ne').1 h1
  set C := R.factorization l with hC
  set R' := R / l ^ C with hR'
  have hRR : l ^ C * R' = R := Nat.ordProj_mul_ordCompl_eq_self R l
  have hcop : Nat.Coprime l R' := Nat.coprime_ordCompl (Fact.out) hRpos.ne'
  have hR'pos : 0 < R' := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hRR; omega)
  set ph := Nat.totient R' with hph
  have hphpos : 0 < ph := Nat.totient_pos.2 hR'pos
  set tau : PadicAlgCl l → PadicAlgCl l := fun w => zz w ^ (l ^ C) with htau
  have htauR : ∀ w ∈ W, tau w ^ R' = 1 := by
    intro w hw; simp only [htau]; rw [← pow_mul, hRR, hzR w hw]
  have hcyc : ∀ w ∈ W, ∀ j : ℕ, zz w ^ (l ^ (C + ph * j)) = tau w := by
    intro w hw j
    have hmod : l ^ (ph * j) % R' = 1 % R' := by
      have := (Nat.ModEq.pow_totient hcop).pow j
      rw [one_pow, ← pow_mul] at this
      exact this
    rw [pow_add, pow_mul]
    change tau w ^ l ^ (ph * j) = tau w
    rw [pow_eq_pow_mod_of_pow_eq_one₄ _ R' (htauR w hw), hmod, ← pow_eq_pow_mod_of_pow_eq_one₄ _ R' (htauR w hw), pow_one]
  have hsub : Tendsto (fun j : ℕ => C + ph * j) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => ?_⟩
    nlinarith
  have hlim : ∀ m : ℕ, ∀ w ∈ W,
      Tendsto (fun j : ℕ => w ^ (m * l ^ (C + ph * j))) atTop (𝓝 (tau w ^ m)) := by
    intro m w hw
    have hz0 : zz w ≠ 0 := by intro h0; have := hzn w hw; rw [h0, norm_zero] at this; exact zero_ne_one this
    set u := w * (zz w)⁻¹ with hu
    have hu1 : ‖u ^ 1 - 1‖ < 1 := by
      have e1 : u ^ 1 - 1 = (w - zz w) * (zz w)⁻¹ := by rw [pow_one, hu]; field_simp
      rw [e1, norm_mul, norm_inv, hzn w hw, inv_one, mul_one]
      exact (hzz w (hW w hw)).2
    have hgu := (tendsto_pow_mul_prime_pow_one u 1 hu1 m).comp hsub
    have heq : ∀ j : ℕ, w ^ (m * l ^ (C + ph * j)) =
        tau w ^ m * u ^ (1 * m * l ^ (C + ph * j)) := by
      intro j
      have hw' : w = zz w * u := by rw [hu]; field_simp
      conv_lhs => rw [hw']
      rw [mul_pow, one_mul, mul_comm m, pow_mul, hcyc w hw j]
    refine Tendsto.congr (fun j => (heq j).symm) ?_
    simpa using (tendsto_const_nhds (x := tau w ^ m)).mul hgu
  have hsum : ∀ m : ℕ, 1 ≤ m → (W.map fun w => tau w ^ m).sum = Kc := by
    intro m hm
    have h1 := (hT m hm).comp hsub
    have h2 := tendsto_multiset_map_sum_padicAlgCl W (fun w j => w ^ (m * l ^ (C + ph * j))) (fun w => tau w ^ m)
      (fun w hw => hlim m w hw)
    exact tendsto_nhds_unique h2 (h1.congr fun j => by simp [ps])
  have hKc : Kc = (W.card : PadicAlgCl l) := by
    rw [← hsum R' hR'pos]
    rw [Multiset.map_congr rfl (fun w hw => htauR w hw)]
    simp
  have hav : (W.map fun w => if tau w = 1 then (R' : PadicAlgCl l) else 0).sum =
      (R' : PadicAlgCl l) * W.card := by
    have e1 : ∑ i ∈ Finset.range R', (W.map fun w => tau w ^ (i + 1)).sum =
        (R' : PadicAlgCl l) * W.card := by
      rw [Finset.sum_congr rfl (fun i _ => hsum (i + 1) (by omega)), hKc]
      simp
    rw [finset_sum_multiset_map_sum_comm] at e1
    rw [← e1]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun w hw => ?_)
    by_cases h1 : tau w = 1
    · simp [h1]
    · rw [if_neg h1, sum_range_pow_succ_eq_zero_of_pow_eq_one _ R' (htauR w hw) h1]
  have hnat : (W.map fun w => if tau w = 1 then 0 else R').sum = 0 := by
    have h3 : (((W.map fun w => if tau w = 1 then 0 else R').sum : ℕ) : PadicAlgCl l) = 0 := by
      have h4 : (((W.map fun w => if tau w = 1 then 0 else R').sum : ℕ) : PadicAlgCl l) +
          (W.map fun w => if tau w = 1 then (R' : PadicAlgCl l) else 0).sum =
          (R' : PadicAlgCl l) * W.card := by
        rw [Nat.cast_multiset_sum, Multiset.map_map, ← Multiset.sum_map_add]
        rw [Multiset.map_congr rfl (fun w _ => show ((Nat.cast ∘ fun w =>
          if tau w = 1 then 0 else R') w : PadicAlgCl l) +
            (if tau w = 1 then (R' : PadicAlgCl l) else 0) = R' by
              by_cases h : tau w = 1 <;> simp [h])]
        simp [mul_comm]
      rw [hav] at h4
      simpa using h4
    exact_mod_cast h3
  intro w hw
  have hz : tau w = 1 := by
    by_contra h1
    have := (Multiset.sum_eq_zero_iff.1 hnat) _ (Multiset.mem_map_of_mem _ hw)
    rw [if_neg h1] at this
    omega
  have hz1 : ‖zz w - 1‖ < 1 := by
    refine norm_sub_one_lt_of_norm_pow_prime_pow_sub_one_lt C ?_
    change ‖tau w - 1‖ < 1
    rw [hz, sub_self, norm_zero]; exact one_pos
  have e2 : w - 1 = (w - zz w) + (zz w - 1) := by ring
  rw [e2]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
    (max_lt (hzz w (hW w hw)).2 hz1)

theorem pow_near_one_of_powerSum_tendsto (V : Multiset (PadicAlgCl l)) (hV : ∀ v ∈ V, ‖v‖ = 1) (e : ℕ)
    (Kc : PadicAlgCl l)
    (hT : ∀ m : ℕ, 1 ≤ m → Tendsto (fun N : ℕ => ps V (e * m * l ^ N)) atTop (𝓝 Kc)) :
    ∀ v ∈ V, ‖v ^ e - 1‖ < 1 := by
  have hW1 : ∀ w ∈ V.map (fun v => v ^ e), ‖w‖ = 1 := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hw
    rw [norm_pow, hV v hv, one_pow]
  have hTW : ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun N : ℕ => ps (V.map fun v => v ^ e) (m * l ^ N)) atTop (𝓝 Kc) := by
    intro m hm
    refine (hT m hm).congr fun N => ?_
    rw [powerSum_map_pow₂, mul_assoc]
  intro v hv
  exact near_one_of_powerSum_tendsto _ hW1 Kc hTW _ (Multiset.mem_map_of_mem _ hv)

end FunctionFieldLFunctionRoots
end G
end PadicSections
