import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground

theorem Sp.weights {V ι : Type} (T : Finset V) (d : ℕ) (hd : T.card ≤ d) (x : ι → V → ℂ) (a : V → ℂ)
    (hx : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → ∃ i, x i v ≠ x i w)
    (h : ∀ l : List ι, l.length ≤ d → ∑ v ∈ T, a v * (l.map (x · v)).prod = 0) : ∀ v ∈ T, a v = 0 := by
  intro v hv
  choose i hi using fun w : T.erase v => hx v hv w (Finset.mem_of_mem_erase w.2) (Finset.ne_of_mem_erase w.2).symm
  have key : ∑ y ∈ T, a y * ∏ w : T.erase v, (x (i w) y + -x (i w) w) = 0 := by
    simp only [Finset.prod_add, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    have := h (s.toList.map i) (by
      rw [List.length_map, Finset.length_toList]
      exact (Finset.card_le_univ s).trans ((Fintype.card_coe _).le.trans (Finset.card_erase_le.trans hd)))
    simp only [List.map_map, Finset.prod_map_toList, Function.comp_apply] at this
    rw [← Finset.sum_mul, this, zero_mul]
  rw [Finset.sum_eq_single_of_mem v hv fun y hy ne => by
    rw [Finset.prod_eq_zero (Finset.mem_univ (⟨y, Finset.mem_erase.2 ⟨ne, hy⟩⟩ : T.erase v)) (add_neg_cancel _), mul_zero]] at key
  exact (mul_eq_zero.1 key).resolve_right (Finset.prod_ne_zero_iff.2 fun w _ => by
    rw [← sub_eq_add_neg]
    exact sub_ne_zero.2 (hi w))

theorem Sp.power {K : Type} [Field K] [NumberField K] (α : Sys K) (e : Pl K → ℂ) (w : Pl ℚ) (T : Finset (Pl K))
    (hT : ∀ v, v ∈ T ↔ v.under (𝓞 ℚ) = w) (f j : ℕ) (hf : 0 < f) (hj : 0 < j) (h : ∀ v ∈ T, v.asIdeal.inertiaDeg (𝓞 ℚ) = f) :
    ((inductionToRat (tw α e) w).map (· ^ (f * j))).sum = f * ∑ v ∈ T, ((α v).map (· ^ j)).sum * e v ^ j := by
  have s : {v : Pl K | v.under (𝓞 ℚ) = w} = ↑T := Set.ext fun v => (hT v).symm
  rw [inductionToRat, WhittakerExponentBound.ind, s, finsum_mem_coe_finset, Finset.mul_sum]
  refine (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun z : ℂ => z ^ (f * j))) _ T).trans
    (Finset.sum_congr rfl fun v hv => ?_)
  show (Multiset.map _ _).sum = _
  rw [h v hv, Multiset.map_bind, Multiset.sum_bind, tw, Multiset.map_map, ← Multiset.sum_map_mul_right, ← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
  rw [Function.comp_apply, Main.Top.eisenstein_sums_aux_two f _ _ hf (Nat.mul_pos hf hj), if_pos (dvd_mul_right f j),
    Nat.mul_div_cancel_left j hf, mul_pow]

theorem s_sep : St_sep := by
  rintro dg chr fam K _ _ _ α β ⟨_, ha⟩ ⟨_, hb⟩ h
  obtain ⟨r, μ, hμ, sep⟩ := fam K
  have gal := Main.Top.separating_hecke_characters_galois_statement ℚ K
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
  have hf : ∀ y ∈ T, y.asIdeal.inertiaDeg (𝓞 ℚ) = v.asIdeal.inertiaDeg (𝓞 ℚ) := fun y hy => by
    obtain ⟨σ, rfl⟩ := gal.trans v y ((hT y).1 hy).symm
    exact (gal.under σ v).2.1
  refine sub_eq_zero.1 (Sp.weights T _ hd (fun i y => μ i y ^ j) (fun y => ((α y).map (· ^ j)).sum - ((β y).map (· ^ j)).sum)
    (fun y hy z hz ne => ?_) (fun l hl => ?_) v ((hT v).2 rfl))
  · obtain ⟨i, hi⟩ := sep y z ne (by rw [(up y).2, (up z).2, hf y hy, hf z hz, (hT y).1 hy, (hT z).1 hz])
    refine ⟨i, fun e => hi (isOfFinOrder_iff_pow_eq_one.2 ⟨j, hj, ?_⟩)⟩
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (norm_ne_zero_iff.1 (by rw [(chr K).norm _ (hμ i)]; exact one_ne_zero)))]
    exact e
  · have e := congrArg (fun c : Multiset ℂ => (c.map (· ^ (v.asIdeal.inertiaDeg (𝓞 ℚ) * j))).sum) (hv l hl)
    simp only [Sp.power _ _ _ T hT _ j (up v).1 hj hf] at e
    replace e := sub_eq_zero.2 (mul_left_cancel₀ (Nat.cast_ne_zero.2 (up v).1.ne') e)
    rw [← Finset.sum_sub_distrib] at e
    refine (Finset.sum_congr rfl fun y _ => ?_).trans e
    have : (l.map (μ · y ^ j)).prod = (l.map (μ · y)).prod ^ j := by
      clear hl e
      induction l with
      | nil => simp
      | cons i l ih => simp only [List.map_cons, List.prod_cons, mul_pow, ih]
    rw [this, sub_mul]

end GeneralLinearForms.LanglandsGroupStatements
