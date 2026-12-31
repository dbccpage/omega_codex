import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open Multiplicative Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CurveTowers.T.K
variable {p : ℕ} [hp : Fact p.Prime] {G Z : Type} [Group G]
theorem lt_cob [MulAction G Z] {R : Type} [CommRing R] {E : G → Z → R} (h : ∀ u v x, E (u * v) x = E u x + E v (u⁻¹ • x)) {y : G}
    (st : ∀ t ∈ Subgroup.zpowers y, ∀ z, t • z = z → E t z = 0) : ∃ u : Z → R, ∀ z, E y z = u z - u (y⁻¹ • z) := by
  let s := MulAction.orbitRel (Subgroup.zpowers y) Z
  choose c hc using fun z : Z => (MulAction.orbitRel_apply.1 (s.symm (Quotient.mk_out (s := s) z)) : ∃ c : Subgroup.zpowers y, c • (Quotient.mk s z).out = z)
  refine ⟨fun z => E (c z) z, fun z => ?_⟩
  have e : Quotient.mk s (y⁻¹ • z) = Quotient.mk s z := Quotient.sound ⟨⟨_, inv_mem (Subgroup.mem_zpowers y)⟩, rfl⟩
  have t : (y * c (y⁻¹ • z) * (c z).1⁻¹) • z = z := by
    rw [mul_smul, mul_smul, show (c z).1⁻¹ • z = _ from inv_smul_eq_iff.2 (hc z).symm, ← e, show (c (y⁻¹ • z)).1 • _ = _ from hc _, smul_inv_smul]
  have := h (y * c (y⁻¹ • z) * (c z).1⁻¹) (c z) z
  rw [st _ (mul_mem (mul_mem (Subgroup.mem_zpowers y) (c _).2) (inv_mem (c z).2)) z t, inv_smul_eq_iff.2 t.symm, inv_mul_cancel_right, h] at this
  linear_combination this
theorem lt_op (k : ℕ) : IsOpen (Ideal.span {(p : ℤ_[p]) ^ k} : Set ℤ_[p]) := by
  have : (Ideal.span {(p : ℤ_[p]) ^ k} : Set ℤ_[p]) = Metric.closedBall 0 ((p : ℝ) ^ (-k : ℤ)) := by
    ext z
    rw [mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow]; rfl
  rw [this]
  exact IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))
theorem continuous_padicInt_toZMod₃ : Continuous (PadicInt.toZMod (p := p)) := by
  refine continuous_of_continuousAt_zero PadicInt.toZMod (Filter.Tendsto.mono_right (tendsto_pure.2 ?_) (pure_le_nhds _))
  filter_upwards [(lt_op 1).mem_nhds (zero_mem _)] with z m
  rw [pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod] at m
  exact m.trans (map_zero _).symm
theorem lt_main [TopologicalSpace G] [Pf G] {r : ℕ} {x : Fin (r + 2) → G} (fe : A.IsFreeProPOn₂ p x) {H : Type} [Group H] [TopologicalSpace H] (j : H →* G) (je : IsOpenEmbedding j)
    (χ : H →* Multiplicative (ZMod p)) (c : IsLocallyConstant χ) (n : Fin (r + 2) → ℕ) (a : ∀ i g, g⁻¹ * (x i ^ n i * g) ∈ j.range)
    (b : ∀ i, n i = 0 ∨ ∀ t ∈ Subgroup.zpowers (x i), ∀ g w, j w = g⁻¹ * (t * g) → χ w = 1) : ∃ l : H →* Multiplicative ℤ_[p], Continuous l ∧ (∀ d, PadicInt.toZMod (l d).toAdd = (χ d).toAdd) ∧
      ∃ K : Subgroup G, K.Normal ∧ IsClosed (K : Set G) ∧ (∀ i, x i ^ n i ∈ K) ∧ ∀ d, j d ∈ K → l d = 1 := by
  have o : IsOpen (j.range : Set G) := je.isOpen_range
  have : Finite (G ⧸ j.range) := Subgroup.quotient_finite_of_isOpen _ o
  have : j.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : DiscreteTopology (G ⧸ j.range) := QuotientGroup.discreteTopology o
  have km : ∀ (g : G) (q : G ⧸ j.range), q.out⁻¹ * (g * (g⁻¹ • q).out) ∈ j.range := fun g q =>
    QuotientGroup.eq.1 (by rw [QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq', smul_inv_smul])
  choose k hk using km
  have tr : ∀ i (ξ : G ⧸ j.range), x i ^ n i • ξ = ξ := fun i => QuotientGroup.mk_surjective.forall.2 fun g => (QuotientGroup.eq.2 (a i g)).symm
  obtain ⟨E, hE⟩ : ∃ E : G → G ⧸ j.range → ZMod p, ∀ g z, E g z = (χ (k g z)).toAdd := ⟨_, fun _ _ => rfl⟩
  have ec : ∀ z, Continuous (E · z) := fun z => by
    simp only [hE]
    refine continuous_toAdd.comp (c.continuous.comp (je.isInducing.continuous_iff.2 ?_))
    simp only [Function.comp_def, hk]
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    exact continuous_const.mul (continuous_id.mul ((continuous_of_discreteTopology (f := fun q : G ⧸ j.range => q.out)).comp (QuotientGroup.continuous_mk.comp (continuous_inv.mul (continuous_const (y := z))))))
  have h : ∀ u v z, E (u * v) z = E u z + E v (u⁻¹ • z) := fun u v z => by
    rw [hE, hE, hE, ← toAdd_mul, ← map_mul]
    exact congrArg (fun y => (χ y).toAdd) (je.injective (by simp only [map_mul, hk, mul_inv_rev, mul_smul]; group))
  choose L hL using ZMod.ringHom_surjective (PadicInt.toZMod (p := p))
  have : ∀ i, ∃ φ : G ⧸ j.range → ℤ_[p], (∀ z, PadicInt.toZMod (φ z) = E (x i) z) ∧ (n i = 0 ∨ ∃ w : G ⧸ j.range → ℤ_[p], ∀ ξ, φ ξ = w ξ - w ((x i)⁻¹ • ξ)) := fun i => by
    obtain n0 | b := b i
    · exact ⟨_, fun z => hL _, .inl n0⟩
    obtain ⟨u, hu⟩ := lt_cob h (y := x i) fun t m z e => by rw [hE, b t m z.out _ (by rw [hk, inv_smul_eq_iff.2 e.symm])]; rfl
    exact ⟨_, fun z => by rw [map_sub, hL, hL, hu], .inr ⟨fun z => L (u z), fun _ => rfl⟩⟩
  choose φ p1 p2 using this
  have o' : IsOpen ((MulAction.toPermHom G (G ⧸ j.range)).ker : Set G) :=
    j.range.normalCore_eq_ker ▸ Subgroup.isOpen_of_isClosed_of_finiteIndex _ (j.range.normalCore_isClosed (Subgroup.isClosed_of_isOpen _ o))
  obtain ⟨m, hm⟩ := fe.1 ⟨_, o'⟩
  obtain ⟨F, f1, f2, f3, K, k1, k2, k3⟩ := exists_cocycle_basis_values_closed_kernel fe (X := G ⧸ j.range) (.of_card ((Subgroup.index_ker _).symm.trans hm)) (MulAction.toPermHom G _).rangeRestrict (by rwa [MonoidHom.ker_rangeRestrict]) φ
  replace f2 : fkC F := fun u v x => by rw [f2, ← map_inv]; rfl
  have e0 : ∀ z, PadicInt.toZMod (F 1 z) = E 1 z := fun z => by rw [cocycle_one_apply f2, map_zero, eq_comm]; simpa using h 1 1 z
  have fE : ∀ g z, PadicInt.toZMod (F g z) = E g z := A.mem_closed_subgroup_of_free_generators_mem fe
    { carrier := {g | ∀ z, PadicInt.toZMod (F g z) = E g z}
      one_mem' := e0
      mul_mem' := fun {u v} c d z => by rw [f2, h, map_add, c, d]
      inv_mem' := fun {u} c z => by
        have := e0 z
        rwa [← inv_mul_cancel u, f2, h, map_add, c, add_left_inj] at this } (by
      change IsClosed {g | ∀ z, _}
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun z => isClosed_eq (continuous_padicInt_toZMod₃.comp ((continuous_apply z).comp f1)) (ec z)) fun i z => by rw [f3, p1]
  have j1 : ∀ y, (j y)⁻¹ • ((1 : G) : G ⧸ j.range) = (1 : G) := fun y => QuotientGroup.eq.2 ⟨y, by simp⟩
  refine ⟨.mk' (fun w => ofAdd (F (j w) (1 : G))) fun u v => by rw [map_mul, f2, j1, ofAdd_add], continuous_ofAdd.comp ((continuous_apply _).comp (f1.comp je.continuous)), fun y => (fE _ _).trans ?_,
    K, k1, k2, fun i => (k3 _).2 ⟨?_, Subtype.ext (Equiv.ext (tr i))⟩, fun d m => congrArg ofAdd (congrFun ((k3 _).1 m).1 _)⟩
  · obtain ⟨s, hs⟩ : ((1 : G) : G ⧸ j.range).out ∈ j.range := by simpa using QuotientGroup.eq.1 (QuotientGroup.out_eq' ((1 : G) : G ⧸ j.range))
    rw [hE, show k (j y) (1 : G) = s⁻¹ * (y * s) from je.injective (by rw [hk, j1, ← hs]; simp)]
    simp
  obtain n0 | ⟨w, hw⟩ := p2 i
  · rw [n0, pow_zero]; exact funext (cocycle_one_apply f2)
  have : ∀ k ξ, F (x i ^ k) ξ = w ξ - w ((x i ^ k)⁻¹ • ξ) := fun k => by
    induction k with
    | zero => simp [cocycle_one_apply f2]
    | succ k o => exact fun ξ => by rw [pow_succ, f2, o, f3, hw, mul_inv_rev, mul_smul]; ring
  exact funext fun ξ => by rw [this, inv_smul_eq_iff.2 (tr i ξ).symm]; exact sub_self _
omit hp in
theorem lt_holds : CharactersLift₂ := by
  intro p _ Y U r x s n k χ fe sc hn c en
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have : Pf U.toSubgroup := {}
  have le : T.B.CharacterLevelSubgroup₂ s k ≤ U.toSubgroup := Subgroup.map_subtype_le _
  have mm : ∀ g : U.toSubgroup, g.1 ∈ T.B.CharacterLevelSubgroup₂ s k ↔ (p : ℤ_[p]) ^ k ∣ (s g).toAdd := fun g =>
    (Subgroup.mem_map_iff_mem (f := U.toSubgroup.subtype) Subtype.val_injective).trans Ideal.mem_span_singleton
  have oV : IsOpen (T.B.CharacterLevelSubgroup₂ s k : Set Y.Q) := U.isOpen.isOpenMap_subtype_val _ ((lt_op k).preimage (continuous_toAdd.comp sc))
  have kk : ∀ K : Subgroup U.toSubgroup, K.Normal → IsClosed (K : Set U.toSubgroup) → (∀ i, x i ^ n i ∈ K) → Kx x n ≤ K.map U.toSubgroup.subtype := fun K _ k2 k3 =>
    Subgroup.topologicalClosure_minimal _ (Subgroup.map_mono (Subgroup.normalClosure_le_normal (Set.range_subset_iff.2 k3))) (U.isClosed.isClosedMap_subtype_val _ k2)
  have nV : Kx x n ≤ T.B.CharacterLevelSubgroup₂ s k := kk _ inferInstance (Subgroup.isClosed_of_isOpen _ ((lt_op k).preimage (continuous_toAdd.comp sc))) fun i => Ideal.mem_span_singleton.2 (by
    obtain ⟨e, -⟩ | ⟨e, f⟩ := hn i <;> simp [*])
  have m : ∀ i (z : ℤ) (g : U.toSubgroup), (g⁻¹ * ((x i ^ n i) ^ z * g)).1 ∈ Kx x n := fun i z g => Subgroup.le_topologicalClosure _
    ⟨_, Subgroup.normalClosure_normal.conj_mem' _ (zpow_mem (Subgroup.subset_normalClosure (Set.mem_range_self i)) z) g, congrArg _ (mul_assoc _ _ _)⟩
  obtain ⟨l, l1, l2, K, k1, k2, k3, k4⟩ := lt_main fe (Subgroup.inclusion le) (IsOpenEmbedding.inclusion le (oV.preimage continuous_subtype_val)) χ c n
    (fun i g => ⟨⟨_, nV (zpow_one (x i ^ n i) ▸ m i 1 g)⟩, rfl⟩) fun i => or_iff_not_imp_left.2 fun n0 _ ⟨z, e⟩ g w f => en w (by
      obtain ⟨y, rfl⟩ : (n i : ℤ) ∣ z := by
        obtain ⟨-, o⟩ | ⟨o, o'⟩ := hn i
        · simp [show n i = 1 by omega]
        have := (mm (Subgroup.inclusion le w)).1 w.2
        rw [f, ← e] at this
        rw [o', Nat.cast_pow, ← PadicInt.pow_p_dvd_int_iff]
        simpa [o] using this
      have := m i y g
      rwa [← zpow_natCast, ← zpow_mul, show x i ^ ((n i : ℤ) * y) = _ from e, ← f] at this)
  refine ⟨l, ⟨nV, l1, fun d m => k4 d ?_⟩, l2⟩
  obtain ⟨g, a, b⟩ := kk K k1 k2 k3 m
  exact (Subtype.ext b : g = Subgroup.inclusion le d) ▸ a
end ProPGrothendieck.CurveTowers.U.M
namespace ProPGrothendieck.CurveTowers.U
theorem lt_of : M.CharactersLift₂ := M.lt_holds
end ProPGrothendieck.CurveTowers.U
