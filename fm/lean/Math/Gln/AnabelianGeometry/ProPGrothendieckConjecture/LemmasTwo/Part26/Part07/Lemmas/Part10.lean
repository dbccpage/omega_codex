import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open Filter Topology Function
section
variable {P : Type} [Group P]
def groupAffineMap (g : P) (φ : P →* P) : P → P := fun y => g * φ y
theorem affine_iterate_eq_iterate_one_mul (g : P) (φ : P →* P) (n : ℕ) (y : P) : (groupAffineMap g φ)^[n] y = (groupAffineMap g φ)^[n] 1 * φ^[n] y := by
  induction n with
  | zero => simp
  | succ n h => rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', h]; simp only [groupAffineMap, map_mul, mul_assoc]
theorem conj_mul_pow_apply_eq_affine_iterate (g : P) (c : MulAut P) (n : ℕ) (y : P) : ((MulAut.conj g * c) ^ n) y = (groupAffineMap g c.toMonoidHom)^[n] y * ((groupAffineMap g c.toMonoidHom)^[n] 1)⁻¹ := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ', MulAut.mul_apply, h, iterate_succ_apply', iterate_succ_apply']; simp [groupAffineMap, mul_assoc]
theorem mulAut_pow_apply_eq_iterate₃ (c : MulAut P) (n : ℕ) (y : P) : (c ^ n) y = c^[n] y := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ', MulAut.mul_apply, h, iterate_succ_apply']
theorem groupAffineMap_iterate_mul_card_eq_id (g : P) (φ : P →* P) {m : ℕ} (h : φ^[m] = id) : (groupAffineMap g φ)^[m * Nat.card P] = id := by
  have e : (groupAffineMap g φ)^[m] = fun y => (groupAffineMap g φ)^[m] 1 * y := funext fun y => by rw [affine_iterate_eq_iterate_one_mul, h, id]
  rw [iterate_mul, e, mul_left_iterate, pow_card_eq_one']; exact funext one_mul
theorem iterate_eq_id_of_dvd {A : Type} {f : A → A} {m n : ℕ} (h : f^[m] = id) (d : m ∣ n) : f^[n] = id := by
  obtain ⟨t, rfl⟩ := d; rw [iterate_mul, h, iterate_id]
theorem eventually_pow_factorial_dvd_and_eq_add_one {p : ℕ} (hp : p.Prime) (a : ℕ) {M : ℕ} (h : ¬ p ∣ M) : ∀ᶠ k : ℕ in atTop, p ^ a ∣ p ^ k.factorial ∧ ∃ t, M ∣ t ∧ p ^ k.factorial = t + 1 := by
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop M.totient] with k h1 h2
  refine ⟨pow_dvd_pow p (h1.trans k.self_le_factorial), p ^ k.factorial - 1, ?_, (Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)).symm⟩
  obtain ⟨t, e⟩ := Nat.dvd_factorial (Nat.totient_pos.2 (Nat.pos_of_ne_zero (n := M) fun z => h (z ▸ dvd_zero p))) h2
  have := (Nat.ModEq.pow_totient ((Nat.Prime.coprime_iff_not_dvd hp).2 h)).pow t
  rw [← pow_mul, ← e, one_pow] at this
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).1 this.symm
variable [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] {p : ℕ} [hp : Fact p.Prime] {c : MulAut P}
omit hp in
theorem exists_stable_open_normal_subgroup_subset [TotallyDisconnectedSpace P] (h : HasOrderPrimeToP p c) {U : Set P} (o : IsOpen U) (u : 1 ∈ U) : ∃ W : Subgroup P, IsOpen (W : Set P) ∧ W.Normal ∧ (∀ d ∈ W, c d ∈ W) ∧ (W : Set P) ⊆ U := by
  obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o u
  obtain ⟨m, hm, e⟩ := h.2 N.toOpenSubgroup
  have m0 : 0 < m := Nat.pos_of_ne_zero fun z => hm (z ▸ dvd_zero p)
  have := N.isNormal'
  refine ⟨⨅ i : Fin m, N.toSubgroup.comap (c ^ i.1).toMonoidHom, ?_, Subgroup.normal_iInf_normal fun i => inferInstance, fun d hd => ?_, fun d hd => n (Subgroup.mem_iInf.1 hd ⟨0, m0⟩)⟩
  · rw [Subgroup.coe_iInf]
    refine isOpen_iInter_of_finite fun i => N.isOpen.preimage ?_
    exact (h.1.iterate i.1).congr fun y => (mulAut_pow_apply_eq_iterate₃ c i y).symm
  · rw [Subgroup.mem_iInf] at hd ⊢
    intro i
    show (c ^ (i.1 + 1)) d ∈ N.toSubgroup
    rcases (Nat.succ_le_of_lt i.2).eq_or_lt with k | k
    · rw [show i.1 + 1 = m from k]
      simpa using N.toSubgroup.mul_mem (e d) (hd ⟨0, m0⟩)
    · exact hd ⟨_, k⟩
theorem exists_affine_iterate_eq_mod_level (h : HasOrderPrimeToP p c) {g g' : P} (cl : MapClusterPt g' atTop fun k : ℕ => (groupAffineMap g c.toMonoidHom)^[p ^ k.factorial] 1) (W : Subgroup P) [W.Normal] (o : IsOpen (W : Set P)) (s : ∀ d ∈ W, c d ∈ W) :
    ∃ n M, ¬ p ∣ M ∧ (∀ y : P, ((groupAffineMap g' c.toMonoidHom y : P) : P ⧸ W) = ((groupAffineMap g c.toMonoidHom)^[n] y : P)) ∧ (∀ y, (((groupAffineMap g' c.toMonoidHom)^[M] y : P) : P ⧸ W) = y) ∧ (¬ p ∣ W.index → (g' : P ⧸ W) = g) := by
  let φ : P ⧸ W →* P ⧸ W := QuotientGroup.map W W c.toMonoidHom s
  have sc : ∀ a : P, Semiconj (fun y : P => (y : P ⧸ W)) (groupAffineMap a c.toMonoidHom) (groupAffineMap a φ) := fun _ _ => rfl
  obtain ⟨m, hm, e⟩ := h.2 ⟨W, o⟩
  have e' : φ^[m] = id := funext fun q => q.inductionOn fun y => by
    have := (show Semiconj (fun y : P => (y : P ⧸ W)) c φ from fun _ => rfl).iterate_right m y
    exact this.symm.trans (QuotientGroup.eq_iff_div_mem.2 (by rw [← mulAut_pow_apply_eq_iterate₃, div_eq_mul_inv]; exact e y))
  have := W.quotient_finite_of_isOpen o
  have := W.finiteIndex_of_finite_quotient
  obtain ⟨a, r, hr, ix⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Subgroup.FiniteIndex.index_ne_zero (H := W)) p hp.out.ne_one
  have hM : ¬ p ∣ m * r := fun d => (hp.out.dvd_mul.1 d).elim hm hr
  have pe := groupAffineMap_iterate_mul_card_eq_id (g : P ⧸ W) φ e'
  rw [← Subgroup.index_eq_card, ix] at pe
  have nb : {y : P | g'⁻¹ * y ∈ W} ∈ 𝓝 g' := (o.preimage (continuous_const_mul g'⁻¹)).mem_nhds (by simp)
  obtain ⟨k, k1, k2, t, k3, k4⟩ := ((mapClusterPt_iff_frequently.1 cl _ nb).and_eventually (eventually_pow_factorial_dvd_and_eq_add_one hp.out a hM)).exists
  have g1 : (g' : P ⧸ W) = (groupAffineMap (g : P ⧸ W) φ)^[p ^ k.factorial] 1 := (QuotientGroup.eq.2 k1).trans ((sc g).iterate_right _ 1)
  have E : groupAffineMap (g' : P ⧸ W) φ = (groupAffineMap (g : P ⧸ W) φ)^[p ^ k.factorial] := funext fun y => by
    rw [affine_iterate_eq_iterate_one_mul, ← g1, k4, iterate_succ, iterate_eq_id_of_dvd e' ((dvd_mul_right m r).trans k3)]; rfl
  refine ⟨p ^ k.factorial, m * r, hM, fun y => ((sc g' y).trans (congrFun E y)).trans ((sc g).iterate_right _ y).symm, fun y => ((sc g').iterate_right _ y).trans ?_, fun n => ?_⟩
  · rw [E, ← iterate_mul, iterate_eq_id_of_dvd pe (by rw [mul_left_comm]; exact mul_dvd_mul_right k2 _), id]
  · obtain rfl : a = 0 := by_contra fun z => n (ix ▸ (dvd_pow_self p z).mul_right r)
    rw [g1, k4, iterate_succ, iterate_eq_id_of_dvd pe (by simpa using k3)]; simp [groupAffineMap]
end
theorem tamePartOfMap_holds : TamePartOfMap := by
  intro p _ X c g h
  obtain ⟨g', cl⟩ : ∃ g', MapClusterPt g' atTop fun k : ℕ => (groupAffineMap g c.toMonoidHom)^[p ^ k.factorial] 1 := exists_clusterPt_of_compactSpace _
  refine ⟨g', ⟨((continuous_const.mul h.1).mul continuous_const :), fun U => ?_⟩, fun H hH => ⟨fun k d hd => ⟨?_, (k d hd).2⟩, fun k hg => ?_⟩, fun V t => ?_⟩
  · obtain ⟨W, o, _, s, u⟩ := exists_stable_open_normal_subgroup_subset h U.isOpen U.one_mem
    obtain ⟨n, M, hM, -, e, -⟩ := exists_affine_iterate_eq_mod_level h cl W o s
    refine ⟨M, hM, fun y => u ((QuotientGroup.eq_one_iff _).1 ?_)⟩
    rw [conj_mul_pow_apply_eq_affine_iterate]; simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, e]; simp
  · by_contra z
    obtain ⟨W, o, _, s, u⟩ := exists_stable_open_normal_subgroup_subset h (hH.isOpen_compl.preimage (continuous_const_mul ((MulAut.conj g' * c) d))) (by simpa using z)
    obtain ⟨n, M, -, e, -⟩ := exists_affine_iterate_eq_mod_level h cl W o s
    have m : ((MulAut.conj g * c) ^ n) d ∈ H := by
      rw [mulAut_pow_apply_eq_iterate₃]; exact Set.MapsTo.iterate (s := (H : Set X.P)) (fun d hd => (k d hd).1) n hd
    have q : (((MulAut.conj g' * c) d : X.P) : X.P ⧸ W) = ((MulAut.conj g * c) ^ n) d := by
      rw [← pow_one (MulAut.conj g' * c), conj_mul_pow_apply_eq_affine_iterate, conj_mul_pow_apply_eq_affine_iterate]; simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← e, iterate_one]
    exact u (QuotientGroup.eq.1 q) (by simp only [mul_inv_cancel_left]; exact m)
  · exact hH.mem_of_mapClusterPt cl (Eventually.of_forall fun j => Set.MapsTo.iterate (s := (H : Set X.P)) (fun d hd => H.mul_mem hg (k d hd).1) _ H.one_mem)
  · have : V.toSubgroup.Normal := ⟨fun d hd s => (t.2.2.1 d hd).2 s trivial⟩
    obtain ⟨n, M, -, -, -, e⟩ := exists_affine_iterate_eq_mod_level h cl V.toSubgroup V.isOpen fun d hd => (t.2.2.1 d hd).1
    rw [← div_eq_mul_inv]
    exact QuotientGroup.eq_iff_div_mem.1 (e (by simpa using t.2.2.2.2))
end ProPGrothendieck.MotivicMarkedExtensions.T1.G
