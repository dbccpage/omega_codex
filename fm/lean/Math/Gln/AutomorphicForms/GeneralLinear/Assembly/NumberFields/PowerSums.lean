import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.AllNumberFields
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.PowerSums

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground

theorem powerSum_induced_twist {K : Type} [Field K] [NumberField K] (α : Sys K) (e : Pl K → ℂ) (w : Pl ℚ) (T : Finset (Pl K))
    (hT : ∀ v, v ∈ T ↔ v.under (𝓞 ℚ) = w) (m : ℕ) (hm : 0 < m) :
    ((inductionToRat (tw α e) w).map (· ^ m)).sum = ∑ y ∈ T.filter (fun y => y.asIdeal.inertiaDeg (𝓞 ℚ) ∣ m),
      (y.asIdeal.inertiaDeg (𝓞 ℚ) : ℂ) * ((α y).map (· ^ (m / y.asIdeal.inertiaDeg (𝓞 ℚ)))).sum * e y ^ (m / y.asIdeal.inertiaDeg (𝓞 ℚ)) := by
  have s : {v : Pl K | v.under (𝓞 ℚ) = w} = ↑T := Set.ext fun v => (hT v).symm
  rw [inductionToRat, WhittakerExponentBound.ind, s, finsum_mem_coe_finset, Finset.sum_filter]
  refine (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun z : ℂ => z ^ m)) _ T).trans
    (Finset.sum_congr rfl fun v _ => ?_)
  show (Multiset.map _ _).sum = _
  have hf := ((Main.Top.numberFieldPlaces_aux_holds ℚ K).2.2 v).1
  rw [Multiset.map_bind, Multiset.sum_bind, tw, Multiset.map_map]
  split_ifs with hd
  · rw [mul_assoc, ← Multiset.sum_map_mul_right, ← Multiset.sum_map_mul_left]
    refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
    rw [Function.comp_apply, Main.Top.eisenstein_sums_aux_two _ _ _ hf hm, if_pos hd, mul_pow]
  · refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx
    rw [Function.comp_apply, Main.Top.eisenstein_sums_aux_two _ _ _ hf hm, if_neg hd]

theorem separationAllFieldsImplication_holds : SeparationAllFieldsImplication := by
  rintro dg chr fam K _ _ α β ⟨_, ha⟩ ⟨_, hb⟩ h
  obtain ⟨r, μ, hμ, sep⟩ := fam K
  have up := (Main.Top.numberFieldPlaces_aux_holds ℚ K).2.2
  have mon : ∀ l : List (Fin r), Chr fun v => (l.map (μ · v)).prod := fun l => by
    induction l with
    | nil => exact (chr K).one
    | cons i l ih => exact (chr K).mul _ _ (hμ i) ih
  have all := (eventually_all_finite (List.finite_length_le (Fin r) (Module.finrank ℚ K))).2 fun l _ => h _ (mon l)
  filter_upwards [(dg K).up _ all, ha, hb] with v hv ha hb
  refine Main.Top.vandermonde_moment_uniqueness.2 _ _ (fun z => ?_) fun j hj => ?_
  · simpa using (Multiset.mem_add.1 z).elim (ha.2 0) (hb.2 0)
  obtain ⟨T, hd, hT⟩ := (dg K).fib (v.under (𝓞 ℚ))
  obtain ⟨m, em⟩ : ∃ m, m = v.asIdeal.inertiaDeg (𝓞 ℚ) * j := ⟨_, rfl⟩
  have hm : 0 < m := em ▸ Nat.mul_pos (up v).1 hj
  have hk : ∀ y ∈ T.filter (fun y => y.asIdeal.inertiaDeg (𝓞 ℚ) ∣ m),
      0 < m / y.asIdeal.inertiaDeg (𝓞 ℚ) ∧ q y ^ (m / y.asIdeal.inertiaDeg (𝓞 ℚ)) = q (v.under (𝓞 ℚ)) ^ m := fun y hy => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
    exact ⟨Nat.div_pos (Nat.le_of_dvd hm h2) (up y).1, by rw [(up y).2, ← pow_mul, Nat.mul_div_cancel' h2, (hT y).1 h1]⟩
  have key := Sp.weights (T.filter fun y => y.asIdeal.inertiaDeg (𝓞 ℚ) ∣ m) _ ((Finset.card_filter_le _ _).trans hd)
    (fun i y => μ i y ^ (m / y.asIdeal.inertiaDeg (𝓞 ℚ)))
    (fun y => (y.asIdeal.inertiaDeg (𝓞 ℚ) : ℂ) * (((α y).map (· ^ (m / y.asIdeal.inertiaDeg (𝓞 ℚ)))).sum - ((β y).map (· ^ (m / y.asIdeal.inertiaDeg (𝓞 ℚ)))).sum))
    (fun y hy z hz ne => sep y z _ _ ne (hk y hy).1 (hk z hz).1 ((hk y hy).2.trans (hk z hz).2.symm)) (fun l hl => by
      have e := congrArg (fun c : Multiset ℂ => (c.map (· ^ m)).sum) (hv l hl)
      simp only [powerSum_induced_twist _ _ _ T hT m hm] at e
      replace e := sub_eq_zero.2 e
      rw [← Finset.sum_sub_distrib] at e
      refine (Finset.sum_congr rfl fun y _ => ?_).trans e
      have : ∀ k : ℕ, (l.map (μ · y ^ k)).prod = (l.map (μ · y)).prod ^ k := fun k => by
        clear hl e
        induction l with
        | nil => simp
        | cons i l ih => simp only [List.map_cons, List.prod_cons, mul_pow, ih]
      rw [this, mul_sub, sub_mul]) v (Finset.mem_filter.2 ⟨(hT v).2 rfl, em ▸ dvd_mul_right _ _⟩)
  have ek : m / v.asIdeal.inertiaDeg (𝓞 ℚ) = j := em ▸ Nat.mul_div_cancel_left j (up v).1
  simp only [ek] at key
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left (Nat.cast_ne_zero.2 (up v).1.ne'))

end GeneralLinearForms.LanglandsGroupStatements
