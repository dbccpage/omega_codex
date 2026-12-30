import Gln.AutomorphicForms.GeneralLinear.Proofs.WhittakerRays.MultisetCounts
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlaceNorms.Part01

open NumberField IsDedekindDomain Filter RamanujanSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.WhittakerRays GeneralLinearForms.RankinSelbergDefinitions

namespace GeneralLinearForms.Proofs₂.IwahoriExponentProducts

theorem main : GeneralLinearForms.AdelicAnalysis.AdelesLocallyCompact → St_o0 → St_o3 → St_o4 → St_mul → IwahoriExponentsMultiply := by
  intro hadl ho0 ho3 ho4 hmul k _ _ _ v c d W α β hW hc hd
  haveI := hadl k
  have hq1 := GeneralLinearForms.Proofs₂.PlaceNormsFirst.main k
  haveI : Infinite (Pl k) := hq1.2.1
  have hq : (1 : ℝ) < q v := by linarith [hq1.1 v]
  have hq0 : (0 : ℝ) < q v := by linarith
  have hEc : Eigen c := hW.mono fun u ⟨a, _, h, _⟩ => ⟨a, h⟩
  have hEW : ∀ i, Eigen (W.f i) := fun i => hW.mono fun u ⟨_, _, _, _, bb, h, _⟩ => ⟨bb i, h i⟩
  obtain ⟨o, ho⟩ := ho0 k v c hEc
  choose o' ho' using fun i => ho0 k v (W.f i) (hEW i)
  choose γ p hγ0 hp0 hγl hγE hγo using fun i => ho4 k v (W.f i) (o' i) (ho' i) (hEW i)
  have hoc := ho3 k v c o α ho hc
  have hM := hmul k v c d W β o o' hW hd ho ho'
  have hr : ∀ i, (((q v ^ (-W.x i) : ℝ)) : ℂ) ≠ 0 := fun i => by
    exact_mod_cast (Real.rpow_pos_of_pos hq0 _).ne'
  have hinv : ∀ (i : Fin W.r) (z : ℂ), z / (((q v ^ (-W.x i) : ℝ)) : ℂ) = z * ((q v ^ W.x i : ℝ) : ℂ) := fun i z => by
    rw [Real.rpow_neg hq0.le]; push_cast; rw [div_inv_eq_mul]
  have hx0 : ∀ i, (((q v ^ W.x i : ℝ)) : ℂ) ≠ 0 := fun i => by
    exact_mod_cast (Real.rpow_pos_of_pos hq0 _).ne'
  have hnm : ∀ (s : Fin W.r → Multiset ℂ), (∀ i, (0 : ℂ) ∉ s i) → (0 : ℂ) ∉ ∑ i, (s i).map (· * ((q v ^ (-W.x i) : ℝ) : ℂ)) := by
    intro s hs h
    rw [Multiset.mem_sum] at h
    obtain ⟨i, _, hi⟩ := h
    obtain ⟨a, ha, hab⟩ := Multiset.mem_map.1 hi
    rcases mul_eq_zero.1 hab with h0 | h0
    · exact hs i (h0 ▸ ha)
    · exact hr i h0
  have hcore := core (q v : ℂ) (by simpa [abs_of_pos hq0] using hq) (ten α β)
    (∑ i, ((γ i : Multiset ℂ).map (· * ((q v ^ (-W.x i) : ℝ) : ℂ)))) (∑ i, ((p i).map (· * ((q v ^ (-W.x i) : ℝ) : ℂ))))
    (zero_notMem_ten_of_zero_notMem (by simpa using hc.2.1) (by simpa using hd.2.1)) (hnm _ fun i => by simpa using hγ0 i) (hnm _ hp0) (by
      intro z hz
      rw [← rhs (α : Multiset ℂ) (q v : ℂ) o (by simpa using hoc) β hd.2.1 z hz, ← hM z hz]
      simp only [Multiset.count_sum', count_mul _ (hr _), hinv, Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hγo i _ (mul_ne_zero hz (hx0 i)), Multiset.coe_count, Multiset.coe_count, div_mul_eq_mul_div])
  have hrank : ∑ i, (W.f i).n = c.n * d.n := by
    obtain ⟨u, a, b, ha, hb, bb, hbb, e⟩ := hW.exists
    have := congrArg Multiset.card e
    rw [card_tensor_eq_mul₃, ha.1, hb.1, Multiset.card_sum] at this
    rw [this]
    exact Finset.sum_congr rfl fun i _ => by rw [Multiset.card_map, (hbb i).1]
  have hcard : ∑ i, (γ i).length = ∑ i, (W.f i).n := by
    have := congrArg Multiset.card hcore.2
    rw [card_tensor_eq_mul₃, Multiset.card_sum] at this
    simp only [Multiset.card_map, Multiset.coe_card] at this
    rw [this, hrank, hc.1, hd.1]
  have hall := (Finset.sum_eq_sum_iff_of_le fun i _ => hγl i).1 hcard
  exact ⟨γ, fun i => hγE i (hall i (Finset.mem_univ i)), hcore.2⟩

end GeneralLinearForms.Proofs₂.IwahoriExponentProducts
