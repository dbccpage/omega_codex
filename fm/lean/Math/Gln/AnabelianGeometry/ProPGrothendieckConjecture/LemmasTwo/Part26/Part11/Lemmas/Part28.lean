import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part27

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.M ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar Polynomial IntermediateField Module
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
  {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} (E : IntermediateField L F) {n : ℕ} (b : Fin n → E) (β : Basis (Fin n) L E)
  (vb : ∀ j, v (b j) ≤ 1) (hb : ∀ j, β j = b j ^ p) (bd : ∀ (a : E) j, v (β.repr a j) ≤ v a)
include hv hc vb hb bd
theorem smooth_restrictScalars_of_orthonormal {s : F} (sm : IsSmoothWithCoordinate v D L s) : IsSmoothWithCoordinate v D (E.restrictScalars (Qb p)) s := by
  classical
  obtain ⟨⟨sL, vs, rd⟩, c2, c3, d0, c4⟩ := sm
  have vp : v p < 1 := by rw [s0_nat hc]; exact Padic.norm_p_lt_one
  have ex : ∀ a : E, a.1 = ∑ j, (β.repr a j).1 * (b j).1 ^ p := fun a => by
    conv_lhs => rw [← β.sum_repr a]
    simp only [Algebra.smul_def, hb, AddSubmonoidClass.coe_finsetSum]
    rfl
  have ne := β.index_nonempty
  have val : ∀ a : E, a.1 ≠ 0 → ∃ j, v a = v (β.repr a j) := fun a a0 => by
    obtain ⟨j, -, o⟩ := hv.finset_image_add_of_nonempty (fun j => (β.repr a j).1 * (b j).1 ^ p) Finset.univ_nonempty
    rw [← ex, mul_comm] at o
    exact ⟨j, le_antisymm (o.trans (st_mul (st_p1 (vb j) p) le_rfl)) (bd a j)⟩
  have ds := v.pos d0
  have d1 : ∀ a : E, v a ≤ 1 → ∀ C, v (D s) ≤ C → (∀ j, v p * v (D (b j)) ≤ C) → v (D a) ≤ C := fun a h C x y => by
    rw [ex, map_sum]
    refine abv_sum_le_of_forall_le hv (ds.le.trans x) fun j _ => ?_
    rw [D.leibniz, D.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, mul_left_comm (p : F)]
    refine st_le hv (st_mul ((bd a j).trans h) (st_mul (st_p1 (vb j) _) (by rw [map_mul]; exact y j))) (st_mul (st_p1 (vb j) _) ?_)
    exact ((c4 _ (β.repr a j).2).2.trans (mul_le_of_le_one_left ds.le ((bd a j).trans h))).trans x
  have d3 : ∀ a : E, v a ≤ 1 → v (D a) ≤ v (D s) := fun a h => by
    obtain ⟨m, mx⟩ := Finite.exists_max fun j => v (D (b j))
    have := d1 _ (vb m) _ (le_max_left _ (v p * v (D (b m)))) fun j => le_max_of_le_right (mul_le_mul_of_nonneg_left (mx j) (v.nonneg _))
    have k : v (D (b m)) ≤ v (D s) := (le_max_iff.1 this).elim id fun o => by nlinarith [v.nonneg (D (b m).1)]
    exact d1 a h _ le_rfl fun j => (mul_le_of_le_one_left (v.nonneg _) vp.le).trans ((mx j).trans k)
  have := Module.Finite.of_basis β
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (Qb p) L).injective
  have e4 : ∀ a ∈ E, D a ∈ E ∧ v (D a) ≤ v a * v (D s) := fun a m => ⟨derivation_mem_of_isSeparable E (fun a h => (c4 a h).1) ⟨a, m⟩, by
    by_cases a0 : a = 0
    · simp [a0]
    obtain ⟨j, o⟩ := val ⟨a, m⟩ a0
    obtain ⟨N, ϖ, -, n2, -, n4⟩ := c2 {β.repr ⟨a, m⟩ j}
    obtain ⟨k, q⟩ := (n4 _ (n2 _ (Finset.mem_singleton_self _))).1 (v.pos_iff.1 (o ▸ v.pos a0))
    rw [← o, ← norm_zpow] at q
    have po := v.pos a0
    have := d3 ⟨(ϖ ^ k)⁻¹ • a, (E.restrictScalars (Qb p)).smul_mem m⟩ (by rw [d1_smul hc, norm_inv, ← q, inv_mul_cancel₀ po.ne'])
    rwa [D.map_smul, d1_smul hc, norm_inv, ← q, inv_mul_le_iff₀ po] at this⟩
  have iL : ∀ x ∈ L, x ∈ E := fun x hx => E.algebraMap_mem ⟨x, hx⟩
  refine ⟨⟨iL _ sL, vs, fun y hy => ?_⟩, fun A => ?_, ?_, d0, e4⟩
  · by_contra! c
    have vy := et_le1 hp.out.ne_zero (et_int hv c vs)
    have a1 := (e4 _ (sub_mem (iL _ sL) (pow_mem hy p))).2.trans_lt (mul_lt_of_lt_one_left ds c)
    have a2 : v (D (y ^ p)) < v (D s) := by
      rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, map_mul]
      exact (mul_le_mul_of_nonneg_left (d3 ⟨y, hy⟩ vy) (v.nonneg _)).trans_lt (mul_lt_of_lt_one_left ds (abv_mul_lt_of_lt_of_le_one vp (st_p1 vy _)))
    have := et_alt hv a1 a2
    rw [map_sub, sub_add_cancel] at this
    exact this.false
  · let T : Set E := insert 1 (Set.range b ∪ Set.range (fun i : Fin n × Fin n => β i.1 * β i.2) ∪ Set.range fun a : A => ⟨a.1.1, a.1.2⟩)
    have fin : (Set.image2 (fun a j => β.repr a j) T Set.univ).Finite :=
      ((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).insert _).image2 _ Set.finite_univ
    obtain ⟨N, ϖ, n1, n2, n3, n4⟩ := c2 fin.toFinset
    have hN : ∀ a ∈ T, ∀ j, β.repr a j ∈ N.comap (algebraMap L F) := fun a m j => n2 _ (fin.mem_toFinset.2 ⟨a, m, j, trivial, rfl⟩)
    obtain ⟨S, s1, s2⟩ := exists_subfield_mem_iff_repr_mem β _ (hN 1 (.inl rfl)) fun i j => hN _ (.inr (.inl (.inr ⟨(i, j), rfl⟩)))
    have iN : ∀ x ∈ N, x ∈ S.map (algebraMap E F) := fun x m => ⟨_, s1 ⟨x, n1 m⟩ m, rfl⟩
    refine ⟨S.map (algebraMap E F), ϖ, ?_, fun a m => ⟨_, (s2 _).2 (hN _ (.inr (.inr ⟨⟨a, m⟩, rfl⟩))), rfl⟩, iN _ n3, ?_⟩ <;> rintro _ ⟨a, m, rfl⟩
    · exact a.2
    refine ⟨fun a0 => ?_, fun va => ?_⟩
    · obtain ⟨j, o⟩ := val a a0
      exact ((n4 _ ((s2 _).1 m j)).1 (v.pos_iff.1 ((v.pos a0).trans_eq o))).imp fun _ => o.trans
    have c1 := fun j => (bd a j).trans va
    choose μ hμ using fun i => (n4 _ ((s2 _).1 m i)).2 (c1 i)
    refine ⟨fun j => ⟨∑ i, (μ i j).1 * (b i).1, sum_mem fun i _ => mul_mem (iN _ (μ i j).2) ⟨_, (s2 _).2 (hN _ (.inr (.inl (.inl ⟨i, rfl⟩)))), rfl⟩⟩, ?_⟩
    rw [show algebraMap E F a = _ from ex a]
    refine u1_exp hv vp vs vb _ (fun i j => (μ i j).1) (fun i j => et_le1 hp.out.ne_zero ?_) hμ
    rw [map_pow]
    exact (s0_one hv vp L.toSubfield sL vs rd _ (fun j => n1 (μ i j).2) j).trans (et_int hv (hμ i) (c1 i))
  · obtain ⟨k, κ, _, _, _, _, _, _, _, _, _, Γ, S⟩ := cm_res hv hc
    exact exists_val_sub_algebraMap_lt_one_of_orthonormal S E b β vb hb bd c3
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
