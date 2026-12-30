import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part25

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.S
open ProPGrothendieck.CurveTowers.W.X (IsGluedSection X8)
open scoped Pointwise
theorem x8_of (s1 : S1) : X8 := by
  intro p Y V hp ok nV G G' h j k fG fG' hG ⟨y', yG, z', zG, tr⟩ fh ag ag' H
  have := Fact.mk hp
  have : CharP Y.E p := charP_of_injective_algebraMap (algebraMap Y.k Y.E).injective p
  obtain rfl | h0 := eq_or_ne h 0
  · exact ⟨0, .of_forall fun a => ⟨0, zero_mem _, by simp [hp.ne_zero]⟩⟩
  obtain ⟨e, he⟩ := ok.2.1 V
  have : Finite (Y.F ⧸ V.toSubgroup) := Nat.finite_of_card_ne_zero (he ▸ pow_ne_zero e hp.ne_zero :)
  let _ := Fintype.ofFinite (Y.F ⧸ V.toSubgroup)
  have z0 : z' ≠ 0 := fun o => tr (by simpa [o] using isAlgebraic_zero)
  have up : ∀ {z : Y.E} {i a : ℕ} (b : ℕ), z ^ p ^ a ∈ productSumsSubgroup G (p ^ (i + a)) → z ^ p ^ (a + b) ∈ productSumsSubgroup G (p ^ (i + (a + b))) := fun {z i a} b o => by
    rw [← add_assoc, pow_add p (i + a) b, pow_add p a b, pow_mul]; exact pow_mem_productSumsSubgroup o _
  obtain ⟨a₀, hh⟩ := exists_section_pow_mem_productSumsSubgroup s1 hp ok.1 fG yG zG tr ag
  obtain ⟨c, hc⟩ : ∃ c, ∀ z ∈ G', z ^ p ^ c ∈ productSumsSubgroup G (p ^ (k + c)) := ((Filter.eventually_all_finite fG').2 fun z m => by
    obtain ⟨a, o⟩ := exists_section_pow_mem_productSumsSubgroup s1 hp ok.1 fG yG zG tr (ag' z m)
    exact Filter.eventually_atTop.2 ⟨a, fun b le => by obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le; exact up d o⟩).exists
  obtain ⟨n, hn⟩ : ∃ n, n = p ^ (j + a₀) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = h ^ p ^ a₀ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = p ^ (k + c) := ⟨_, rfl⟩
  rw [← hn, ← hw] at hh
  simp only [← hP] at hc
  have w0 : w ≠ 0 := hw ▸ pow_ne_zero _ h0
  have n0 : 0 < n := hn ▸ pow_pos hp.pos _
  have fw : ∀ g : Y.F, g • w = w := fun g => by rw [hw, smul_pow', fh g trivial]
  have kk : ∀ (g : Y.F) b i, g • (b * w ^ i) = g • b * w ^ i := fun g b i => by rw [smul_mul', smul_pow', fw]
  have us : ∀ {b i} l, b * w ^ i ∈ productSumsSubgroup G (n * i) → b * w ^ (i + l) ∈ productSumsSubgroup G (n * (i + l)) := fun l o => by
    rw [pow_add, mul_add, ← mul_assoc]; exact mul_mem_productSumsSubgroup o (pow_mem_productSumsSubgroup hh l)
  have uj : ∀ (b : Y.E) (i m l : ℕ), b * w ^ i ∈ productPowerAddSpan G G' (p ^ c) m → b * w ^ (i + l) ∈ productPowerAddSpan G G' (p ^ c) (n * l + m) := fun b i m l o => by
    rw [pow_add, ← mul_assoc, mul_comm (b * w ^ i)]; exact mul_mem_productPowerAddSpan (pow_mem_productSumsSubgroup hh l) o
  let S : Subring Y.E :=
    { carrier := {b | ∃ i, b * w ^ i ∈ productSumsSubgroup G (n * i)}
      one_mem' := ⟨0, by rw [one_mul]; exact pow_mem_productSumsSubgroup hh 0⟩
      zero_mem' := ⟨0, by simp⟩
      mul_mem' := fun ⟨i, a⟩ ⟨i', b⟩ => ⟨i + i', by rw [pow_add, mul_add, mul_mul_mul_comm]; exact mul_mem_productSumsSubgroup a b⟩
      add_mem' := fun ⟨i, a⟩ ⟨i', b⟩ => ⟨i + i', by rw [add_mul]; exact add_mem (us i' a) (add_comm i' i ▸ us i b)⟩
      neg_mem' := fun ⟨i, a⟩ => ⟨i, by rw [neg_mul]; exact neg_mem a⟩ }
  let J : AddSubgroup Y.E :=
    { carrier := {b | ∃ i m, n * i = P + m ∧ b * w ^ i ∈ productPowerAddSpan G G' (p ^ c) m}
      zero_mem' := ⟨P, n * P - P, (Nat.add_sub_cancel' (Nat.le_mul_of_pos_left P n0)).symm, by simp⟩
      add_mem' := fun ⟨i, m, e, a⟩ ⟨i', m', e', b⟩ => ⟨i + i', n * i' + m, by rw [mul_add, e]; omega, by
        rw [add_mul]
        refine add_mem (uj _ _ _ i' a) ?_
        rw [show n * i' + m = n * i + m' by omega, add_comm i i']
        exact uj _ _ _ i b⟩
      neg_mem' := fun ⟨i, m, e, a⟩ => ⟨i, m, e, by rw [neg_mul]; exact neg_mem a⟩ }
  obtain ⟨b, ⟨i, m, e, o⟩, t⟩ | ⟨W', sW, alt⟩ := one_eq_trace_or_fixes_point_or_ideal_vanishes (U := V.toSubgroup) S J (fun t ⟨i, m, e, o⟩ => ⟨i, e ▸ mem_productSumsSubgroup_of_mem_productPowerAddSpan hc o⟩)
    (fun x ⟨i, a⟩ t ⟨i', m, e, o⟩ => ⟨i + i', n * i + m, by rw [mul_add, e]; omega, by rw [pow_add, mul_mul_mul_comm]; exact mul_mem_productPowerAddSpan a o⟩)
    (fun g b ⟨i, o⟩ => ⟨i, kk g b i ▸ (productSumsSubgroup_fixed_and_smul_mem (V := V.toSubgroup) hG o).2 g⟩)
    fun b ⟨i, o⟩ u a => mul_right_cancel₀ (pow_ne_zero i w0) (kk u b i ▸ (productSumsSubgroup_fixed_and_smul_mem (V := V.toSubgroup) hG o).1 u a)
  · refine ⟨c, Filter.eventually_atTop.2 ⟨a₀ + i, fun a le => ?_⟩⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨l, ql⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right i d).trans (Nat.lt_pow_self hp.one_lt).le)
    have idx : p ^ (j + (a₀ + i + d)) - p ^ (k + c) = n * l + m := by
      have : p ^ (j + (a₀ + i + d)) = n * i + n * l := by rw [← mul_add, ← ql, hn, ← pow_add]; congr 1; omega
      rw [this, e, ← hP]; omega
    have hx : h ^ p ^ (a₀ + i + d) = w ^ (i + l) := by rw [add_assoc, pow_add, pow_mul, ← hw, ql]
    refine ⟨b * w ^ (i + l), by rw [idx]; exact uj _ _ _ l o, ?_⟩
    rw [hx]
    simp only [finsum_eq_sum_of_fintype, kk, ← Finset.sum_mul, t, one_mul]
  exfalso
  obtain ⟨W, pw, hy, alt⟩ : ∃ W, IsPlaceTrivialOnConstants Y.k W ∧ (∀ y ∈ G, y ^ n / w ∈ W) ∧ ((∃ g ∉ V.toSubgroup, ∀ b ∈ S, W.valuation (g • b - b) < 1) ∨ ∀ t ∈ J, W.valuation t < 1) := by
    by_cases o : W' = ⊤
    · obtain ⟨W, pw, dm, bm⟩ := exists_place_regular_on_ratios hp ok.1 fG yG zG tr z0 (z' ^ n / w)
      have zz : ∀ {x}, W'.valuation x < 1 → W.valuation x < 1 := fun r => by
        rw [((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 r).resolve_right (not_not.2 (o.ge trivial)), map_zero]; exact zero_lt_one
      refine ⟨W, pw, fun y m => ?_, alt.imp (fun ⟨g, ng, r⟩ => ⟨g, ng, fun b m => zz (r b m)⟩) fun r t m => zz (r t m)⟩
      rw [show y ^ n / w = (y / z') ^ n * (z' ^ n / w) by rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero n z0)]]
      exact mul_mem (pow_mem (dm y m) n) bm
    · exact ⟨W', isPlace_of_ne_top_of_algebraic_over_prime_field hp ok.1 o, fun y m => sW _ ⟨1, by simpa [w0] using pow_mem_productSumsSubgroup (mem_productSumsSubgroup_one m) n⟩, alt⟩
  obtain ⟨y, my, y0, mx, -⟩ := exists_max_coordinate_valuation_section_le hp ok.1 (RingHom.id _) W fG zG z0 ag
  simp only [RingHom.id_apply] at mx
  have vy : 0 < W.valuation y := (Valuation.pos_iff _).2 y0
  have dm : ∀ z ∈ G, z / y ∈ W := fun z m => by rw [← ValuationSubring.valuation_le_one_iff, map_div₀, div_le_one₀ vy]; exact mx z m
  have ew : w / y ^ n = (h / y ^ p ^ j) ^ p ^ a₀ := by rw [div_pow, ← pow_mul, ← pow_add, hw, hn]
  have uu : W.valuation (w / y ^ n) = 1 := le_antisymm (by rw [ew]; exact (W.valuation_le_one_iff _).2 (pow_mem (ag W pw y my y0 dm).1 _)) (by
    have := (W.valuation_le_one_iff _).2 (hy y my)
    rwa [← inv_div, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (div_ne_zero w0 (pow_ne_zero n y0)))] at this)
  have hu : W.valuation (h / y ^ p ^ j) = 1 := by
    rw [ew, map_pow] at uu
    exact (pow_eq_one_iff_left (pow_ne_zero a₀ hp.ne_zero)).1 uu
  obtain ⟨⟨z₀, m₀, u⟩, fr⟩ := H W pw y my y0 dm hu
  obtain ⟨g, ng, r⟩ | r := alt
  · obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := Nat.exists_eq_add_of_le' n0
    have k1 : ∀ z ∈ G, W.valuation ((g • y / y) ^ n' * (g • z / y) - z / y) < 1 := fun z m => by
      have := r (y ^ n' * z / w) ⟨1, by
        rw [pow_one, div_mul_cancel₀ _ w0, mul_one, hn']
        simpa using mul_mem_productSumsSubgroup (pow_mem_productSumsSubgroup (mem_productSumsSubgroup_one my) n') (mem_productSumsSubgroup_one m)⟩
      rw [smul_div₀', fw, smul_mul', smul_pow', ← sub_div] at this
      rw [show (g • y / y) ^ n' * (g • z / y) - z / y = ((g • y) ^ n' * g • z - y ^ n' * z) / w * (w / y ^ n) by
        rw [hn', div_mul_div_cancel₀ w0, div_pow, div_mul_div_comm, sub_div, pow_succ, mul_div_mul_left _ _ (pow_ne_zero n' y0)], map_mul, uu, mul_one]
      exact this
    refine ng (fr g fun z m => ?_)
    rw [sub_div]
    exact valuation_sub_lt_one_of_fixes_ratios (p := p) (e := j + a₀) (hn.symm.trans hn') (dm _ ((hG y my).2 g)) (dm z m) (dm _ ((hG z m).2 g)) (by have := k1 y my; rwa [div_self y0] at this) (k1 z m)
  · have em : n * P = P + (n * P - P) := (Nat.add_sub_cancel' (Nat.le_mul_of_pos_left P n0)).symm
    refine (r (z₀ ^ p ^ c * y ^ (n * P - P) / w ^ P) ⟨P, _, em, by
      rw [div_mul_cancel₀ _ (pow_ne_zero P w0)]
      exact AddSubgroup.subset_closure ⟨z₀, m₀, fun _ => y, fun _ => my, by simp⟩⟩).ne ?_
    generalize n * P - P = m at em ⊢
    rw [show z₀ ^ p ^ c * y ^ m / w ^ P = (z₀ / y ^ p ^ k) ^ p ^ c * ((w / y ^ n) ^ P)⁻¹ by
      rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_add, ← hP, em, pow_add]; field_simp, map_mul, map_pow, u, map_inv₀, map_pow, uu]
    simp
end ProPGrothendieck.CurveTowers.W
