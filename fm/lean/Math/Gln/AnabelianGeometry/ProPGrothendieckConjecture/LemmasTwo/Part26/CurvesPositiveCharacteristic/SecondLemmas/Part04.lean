import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F Polynomial IntermediateField MulSemiringAction
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v)
include hv in
theorem u1_exp {ι : Type} [Fintype ι] (h : v p < 1) {s : F} {z : ι → F} (hs : v s ≤ 1) (hz : ∀ i, v (z i) ≤ 1) (n : ι → F) (m : ι → Fin p → F) (hm : ∀ i j, v (m i j) ≤ 1)
    (e : ∀ i, v (n i - ∑ j, s ^ j.1 * m i j ^ p) < 1) : v (∑ i, n i * z i ^ p - ∑ j : Fin p, s ^ j.1 * (∑ i, m i j * z i) ^ p) < 1 := by
  refine et_tr hv (b := ∑ i, (∑ j, s ^ j.1 * m i j ^ p) * z i ^ p) ?_ ?_
  · exact abv_sum_sub_sum_lt_one hv _ _ _ fun i _ => by rw [← sub_mul]; exact abv_mul_lt_of_lt_of_le_one (e i) (st_p1 (hz i) p)
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine abv_sum_sub_sum_lt_one hv _ _ _ fun j _ => ?_
    have := abv_mul_lt_of_lt_of_le_one (abv_sum_pow_sub_sum_pow_lt_one hv h (s := Finset.univ) (f := fun i => m i j * z i) fun i _ => st_mul (hm i j) (hz i)) (st_p1 hs j)
    rw [v.map_sub]
    convert this using 2
    rw [sub_mul, mul_comm, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
variable [Algebra (Qb p) F] {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} (E : IntermediateField L F)
theorem derivation_mem_of_isSeparable [Algebra.IsSeparable L E] (h : ∀ a ∈ L, D a ∈ L) (a : E) : D a ∈ E := by
  have k : ∀ P : L[X], D (aeval a.1 P) - aeval a.1 P.derivative * D a ∈ E := fun P => by
    induction P using Polynomial.induction_on' with
    | add P Q x y =>
      convert add_mem x y using 1
      simp only [map_add]
      ring
    | monomial n c =>
      convert mul_mem (pow_mem a.2 n) (E.algebraMap_mem ⟨_, h _ c.2⟩) using 1
      simp only [derivative_monomial, aeval_monomial, D.leibniz, D.leibniz_pow, map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul, IntermediateField.algebraMap_apply]
      ring
  have q : ∀ P : L[X], aeval a.1 P = (aeval a P :) := aeval_algebraMap_apply F a
  have z : aeval a.1 (minpoly L a) = 0 := by rw [q, minpoly.aeval]; rfl
  have n := (Algebra.IsSeparable.isSeparable L a).aeval_derivative_ne_zero z
  have := k (minpoly L a)
  rw [z, map_zero, zero_sub, neg_mem_iff] at this
  rw [← inv_mul_cancel_left₀ n (D a)]
  exact mul_mem (inv_mem (q _ ▸ Subtype.prop _)) this
variable (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) [FiniteDimensional L E] [IsGalois L E] (hI : ∀ σ : E ≃ₐ[L] E, (∀ a : E, v a ≤ 1 → v (σ a - a) < 1) → σ = 1)
include hv hc hI
theorem exists_basis_conjugate_pow_expansion_repr_le : ∃ (t : E) (n : ℕ) (b : Fin n → E) (β : Module.Basis (Fin n) L E), largeAtOneSmallAtOthers L (v.comp (algebraMap E F).injective) t ∧ (∀ j (σ : E ≃ₐ[L] E), v (σ (b j)) ≤ 1) ∧
    ∀ a : E, (∀ σ : E ≃ₐ[L] E, (σ a).1 = ∑ j, (β.repr a j).1 * (σ (b j)).1 ^ p) ∧ ∀ j, ∃ σ : E ≃ₐ[L] E, v (β.repr a j) ≤ v (σ a) := by
  obtain ⟨c, c1⟩ := NormedField.exists_one_lt_norm (Qb p)
  obtain ⟨t, ht⟩ := u1_t (w := v.comp (algebraMap E F).injective) (π := algebraMap (Qb p) L c) (c1.trans_eq (hc c).symm)
  obtain ⟨n, b, β, h1, h2⟩ := u1_bas (fun a b => hv a.1 b.1) ht hI (p := p) (show v (algebraMap E F p) < 1 by rw [map_natCast, s0_nat hc]; exact Padic.norm_p_lt_one)
  refine ⟨t, n, b, β, ht, fun j => (h1 j).2, fun a => ⟨fun σ => ?_, h2 a⟩⟩
  conv_lhs => rw [← β.sum_repr a]
  simp only [map_sum, Algebra.smul_def, map_mul, AlgEquiv.commutes, (h1 _).1, map_pow, AddSubmonoidClass.coe_finsetSum]
  rfl
theorem smooth_restrictScalars_of_normal_of_trivial_inertia {s : F} (sm : IsSmoothWithCoordinate v D L s) : IsSmoothWithCoordinate v D (E.restrictScalars (Qb p)) s := by
  classical
  obtain ⟨⟨sL, vs, rd⟩, c2, c3, d0, c4⟩ := sm
  have vp : v p < 1 := by rw [s0_nat hc]; exact Padic.norm_p_lt_one
  obtain ⟨t, n, b, β, ht, hb, hr⟩ := exists_basis_conjugate_pow_expansion_repr_le hv E hc hI
  have ap : ∀ {a : E} {r : ℝ}, 0 < r → v a ≤ r → ∃ e : E, (∀ S : Subfield E, t ∈ S → e ∈ S) ∧ v (e - 1) < 1 ∧ ∀ σ : E ≃ₐ[L] E, v (σ e) ≤ 1 ∧ v (σ (a * e)) ≤ r ∧
    ((∀ a, v (σ a) = v a) ∨ v (σ e) < 1 ∧ v (σ (a * e)) < r) := fun x y => u1_e (fun a b => hv a.1 b.1) ht x y
  have ex : ∀ a : E, a.1 = ∑ j, (β.repr a j).1 * (b j).1 ^ p := fun a => (hr a).1 1
  have bd : ∀ {a : E} {r : ℝ}, (∀ σ : E ≃ₐ[L] E, v (σ a) ≤ r) → ∀ j, v (β.repr a j) ≤ r := fun {a r} h j => let ⟨σ, o⟩ := (hr a).2 j; o.trans (h σ)
  have vb : ∀ j, v (b j) ≤ 1 := fun j => hb j 1
  have ne := β.index_nonempty
  have cl : ∀ {a e : F}, v a ≤ 1 → v (e - 1) < 1 → v (a - a * e) < 1 := fun {a e} x y => by rw [v.map_sub, ← mul_sub_one, mul_comm]; exact abv_mul_lt_of_lt_of_le_one y x
  have val : ∀ a : E, a.1 ≠ 0 → ∃ e : E, (∀ S : Subfield E, t ∈ S → e ∈ S) ∧ ∃ j, v a = v (β.repr (a * e) j) := fun a a0 => by
    obtain ⟨e, m, e1, he⟩ := ap (v.pos a0) le_rfl
    obtain ⟨j, -, o⟩ := hv.finset_image_add_of_nonempty (fun j => (β.repr (a * e) j).1 * (b j).1 ^ p) Finset.univ_nonempty
    rw [← ex, MulMemClass.coe_mul, map_mul, abv_eq_one_of_abv_sub_one_lt_one hv e1, mul_one, mul_comm] at o
    exact ⟨e, m, j, le_antisymm (o.trans (st_mul (st_p1 (vb j) p) le_rfl)) (bd (fun σ => (he σ).2.1) j)⟩
  have ds := v.pos d0
  have d1 : ∀ a : E, (∀ σ : E ≃ₐ[L] E, v (σ a) ≤ 1) → ∀ C, v (D s) ≤ C → (∀ j, v p * v (D (b j)) ≤ C) → v (D a) ≤ C := fun a h C x y => by
    rw [ex, map_sum]
    refine abv_sum_le_of_forall_le hv (ds.le.trans x) fun j _ => ?_
    rw [D.leibniz, D.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, mul_left_comm (p : F)]
    refine st_le hv (st_mul (bd h j) (st_mul (st_p1 (vb j) _) (by rw [map_mul]; exact y j))) (st_mul (st_p1 (vb j) _) ?_)
    exact ((c4 _ (β.repr a j).2).2.trans (mul_le_of_le_one_left ds.le (bd h j))).trans x
  have d2 : ∀ a : E, (∀ σ : E ≃ₐ[L] E, v (σ a) ≤ 1) → v (D a) ≤ v (D s) := fun a h => by
    obtain ⟨m, mx⟩ := Finite.exists_max fun j => v (D (b j))
    have := d1 _ (hb m) _ (le_max_left _ (v p * v (D (b m)))) fun j => le_max_of_le_right (mul_le_mul_of_nonneg_left (mx j) (v.nonneg _))
    have k : v (D (b m)) ≤ v (D s) := (le_max_iff.1 this).elim id fun o => by nlinarith
    exact d1 a h _ le_rfl fun j => (mul_le_of_le_one_left (v.nonneg _) vp.le).trans ((mx j).trans k)
  have d3 : ∀ a : E, v a ≤ 1 → v (D a) ≤ v (D s) := fun a h => by
    obtain ⟨e, -, e1, he⟩ := ap one_pos h
    have := (s0_sub hv _ _).trans (max_le (d2 _ fun σ => (he σ).2.1) (st_mul h (d2 _ fun σ => (he σ).1)))
    rwa [MulMemClass.coe_mul, D.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left, map_mul, abv_eq_one_of_abv_sub_one_lt_one hv e1, one_mul] at this
  have e4 : ∀ a ∈ E, D a ∈ E ∧ v (D a) ≤ v a * v (D s) := fun a m => ⟨derivation_mem_of_isSeparable E (fun a h => (c4 a h).1) ⟨a, m⟩, by
    by_cases a0 : a = 0
    · simp [a0]
    obtain ⟨e, -, j, o⟩ := val ⟨a, m⟩ a0
    obtain ⟨N, ϖ, -, n2, -, n4⟩ := c2 {β.repr (⟨a, m⟩ * e) j}
    obtain ⟨k, q⟩ := (n4 _ (n2 _ (Finset.mem_singleton_self _))).1 (v.pos_iff.1 (o ▸ v.pos a0))
    rw [← o, ← norm_zpow] at q
    have po := v.pos a0
    have := d3 ⟨(ϖ ^ k)⁻¹ • a, (E.restrictScalars (Qb p)).smul_mem m⟩ (by rw [d1_smul hc, norm_inv, ← q, inv_mul_cancel₀ po.ne'])
    rwa [D.map_smul, d1_smul hc, norm_inv, ← q, inv_mul_le_iff₀ po] at this⟩
  have iL : ∀ x ∈ L, x ∈ E := fun x hx => E.algebraMap_mem ⟨x, hx⟩
  refine ⟨⟨iL _ sL, vs, fun b hb => ?_⟩, fun A => ?_, fun a va h => ?_, d0, e4⟩
  · by_contra! c
    have vb := et_le1 hp.out.ne_zero (et_int hv c vs)
    have a1 := (e4 _ (sub_mem (iL _ sL) (pow_mem hb p))).2.trans_lt (mul_lt_of_lt_one_left ds c)
    have a2 : v (D (b ^ p)) < v (D s) := by
      rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, map_mul]
      exact (mul_le_mul_of_nonneg_left (d3 ⟨b, hb⟩ vb) (v.nonneg _)).trans_lt (mul_lt_of_lt_one_left ds (abv_mul_lt_of_lt_of_le_one vp (st_p1 vb _)))
    have := et_alt hv a1 a2
    rw [map_sub, sub_add_cancel] at this
    exact this.false
  · let T : Set E := insert t (insert 1 (Set.range b ∪ Set.range (fun i : Fin n × Fin n => β i.1 * β i.2) ∪ Set.range fun a : A => ⟨a.1.1, a.1.2⟩))
    have fin : (Set.image2 (fun a j => β.repr a j) T Set.univ).Finite :=
      (((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).insert _).insert _).image2 _ Set.finite_univ
    obtain ⟨N, ϖ, n1, n2, n3, n4⟩ := c2 fin.toFinset
    have hN : ∀ a ∈ T, ∀ j, β.repr a j ∈ N.comap (algebraMap L F) := fun a m j => n2 _ (fin.mem_toFinset.2 ⟨a, m, j, trivial, rfl⟩)
    obtain ⟨S, s1, s2⟩ := exists_subfield_mem_iff_repr_mem β _ (hN 1 (.inr (.inl rfl))) fun i j => hN _ (.inr (.inr (.inl (.inr ⟨(i, j), rfl⟩))))
    have tS := (s2 t).2 (hN t (.inl rfl))
    have iN : ∀ x ∈ N, x ∈ S.map (algebraMap E F) := fun x m => ⟨_, s1 ⟨x, n1 m⟩ m, rfl⟩
    refine ⟨S.map (algebraMap E F), ϖ, ?_, fun a m => ⟨_, (s2 _).2 (hN _ (.inr (.inr (.inr ⟨⟨a, m⟩, rfl⟩)))), rfl⟩, iN _ n3, ?_⟩ <;> rintro _ ⟨a, m, rfl⟩
    · exact a.2
    refine ⟨fun a0 => ?_, fun va => ?_⟩
    · obtain ⟨e, eS, j, o⟩ := val a a0
      exact ((n4 _ ((s2 _).1 (mul_mem m (eS S tS)) j)).1 (v.pos_iff.1 ((v.pos a0).trans_eq o))).imp fun _ => o.trans
    obtain ⟨e, eS, e1, he⟩ := ap one_pos va
    have c1 := bd fun σ => (he σ).2.1
    choose μ hμ using fun i => (n4 _ ((s2 _).1 (mul_mem m (eS S tS)) i)).2 (c1 i)
    refine ⟨fun j => ⟨∑ i, (μ i j).1 * (b i).1, sum_mem fun i _ => mul_mem (iN _ (μ i j).2) ⟨_, (s2 _).2 (hN _ (.inr (.inr (.inl (.inl ⟨i, rfl⟩))))), rfl⟩⟩, et_tr hv (cl va e1) ?_⟩
    rw [show algebraMap E F a * e.1 = _ from ex (a * e)]
    refine u1_exp hv vp vs vb _ (fun i j => (μ i j).1) (fun i j => et_le1 hp.out.ne_zero ?_) hμ
    rw [map_pow]
    exact (s0_one hv vp L.toSubfield sL vs rd _ (fun j => n1 (μ i j).2) j).trans (et_int hv (hμ i) (c1 i))
  have : ∀ k, ∃ y : E, v (a - y ^ p ^ k) < 1 ∧ ∀ σ : E ≃ₐ[L] E, v (σ y) ≤ 1 ∧ ((∀ a, v (σ a) = v a) ∨ v (σ y) < 1) := fun k => by
    obtain ⟨z, m, o⟩ := h k
    have z1 := et_le1 (pow_ne_zero k hp.out.ne_zero) (et_int hv o va)
    obtain ⟨e, -, e1, he⟩ := ap (a := ⟨z, m⟩) one_pos z1
    exact ⟨_, et_tr hv o ((st_pow hv z1 (he 1).2.1 _).trans_lt (cl z1 e1)), fun σ => ⟨(he σ).2.1, (he σ).2.2.imp_right (·.2)⟩⟩
  choose y y1 y2 using this
  have y0 : v (y 0 - a) < 1 := by simpa [v.map_sub] using y1 0
  have cp := fun k => abs_charpoly_coeff_sub_pow_lt_one (K := L) (w := v.comp (algebraMap E F).injective) (fun a b => hv a.1 b.1) (show v (algebraMap E F p) < 1 by rwa [map_natCast]) (fun σ => (y2 0 σ).1) (fun σ => (y2 k σ).1) k fun σ => by
    by_cases o : ∀ a, v (σ a) = v a
    · rw [← map_pow, ← map_sub]
      exact (o _).trans_lt (et_tr hv y0 (y1 k))
    · refine (s0_sub hv (σ (y 0)).1 ((σ (y k)).1 ^ p ^ k)).trans_lt (max_lt ((y2 0 σ).2.resolve_left o) ?_)
      rw [map_pow]
      exact pow_lt_one₀ (v.nonneg _) ((y2 k σ).2.resolve_left o) (pow_ne_zero k hp.out.ne_zero)
  choose c hc2 using fun i => c3 _ (cp 0 i).1 fun k => by
    obtain ⟨d, o⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L) _).2 (smul_coeff_charpoly (y k) i)
    have := (cp k i).2
    rw [← o] at this
    exact ⟨d, d.2, this⟩
  have hq := monic_charpoly (E ≃ₐ[L] E) (y 0)
  have e := congrArg (algebraMap E F) (eval_charpoly (E ≃ₐ[L] E) (y 0))
  generalize charpoly (E ≃ₐ[L] E) (y 0) = q at hc2 hq e
  by_contra! h2
  have h1 : v (y 0) ≤ 1 := (y2 0 1).1
  have e2 := norm_coeff_le_aeval hv hc h1 (fun c => not_lt.1 fun o => (h2 c).not_gt (et_tr hv (by rwa [v.map_sub]) o)) (∑ i ∈ Finset.range (q.natDegree + 1), monomial i (c i)) q.natDegree
  have e3 : v (algebraMap E F (q.coeff q.natDegree) - _) < 1 := hc2 q.natDegree
  rw [hq.coeff_natDegree, map_one, v.map_sub] at e3
  rw [show coeff (∑ i ∈ Finset.range (q.natDegree + 1), monomial i (c i)) q.natDegree = c q.natDegree by simp [coeff_monomial], ← hc, abv_eq_one_of_abv_sub_one_lt_one hv e3] at e2
  refine e2.not_gt ?_
  rw [eval_eq_sum_range, map_sum, map_zero] at e
  rw [← v.map_neg, ← zero_sub, ← e, map_sum]
  refine abv_sum_sub_sum_lt_one hv _ _ _ fun i _ => ?_
  rw [aeval_monomial, map_mul, map_pow, IntermediateField.algebraMap_apply _ (y 0), ← sub_mul]
  exact abv_mul_lt_of_lt_of_le_one (hc2 i) (st_p1 h1 _)
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
