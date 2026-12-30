import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FibreSums.ConstantFibreSum
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FibreSums.OrbitDegreeBound

noncomputable section
namespace ProPGrothendieck.FibreSums
open IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {S : Set X.Ω}
theorem of_sum {I J C A : Type} [Fintype I] [Fintype J] [AddCommMonoid A] (y : I → C) (z : J → C) (φ : C → A) (h : ∀ c, {i | y i = c}.ncard = {j | z j = c}.ncard) : ∑ i, φ (y i) = ∑ j, φ (z j) := by
  have e : ∀ c, Nonempty ({i // y i = c} ≃ {j // z j = c}) := fun c => Finite.card_eq.1 (h c)
  exact Fintype.sum_equiv (Equiv.ofFiberEquiv fun c => (e c).some) _ _ fun i => congrArg φ (Equiv.ofFiberEquiv_map (f := y) (g := z) _ i).symm
theorem of_orb {A B : Type} [Group A] [MulAction A B] (G J : Subgroup A) (le : J ≤ G) (W : B) (a : G) :
    {q : G ⧸ J.subgroupOf G | ∃ j ∈ J, j • q.out.1⁻¹ • a.1 • W = W}.ncard = (J ⊓ MulAction.stabilizer A W).relIndex (G ⊓ MulAction.stabilizer A W) := by
  let I := (MulAction.stabilizer A W).subgroupOf G
  have e : {q : G ⧸ J.subgroupOf G | ∃ j ∈ J, j • q.out.1⁻¹ • a.1 • W = W} = (a • ·) '' MulAction.orbit I ((1 : G) : G ⧸ J.subgroupOf G) := by
    ext q
    constructor
    · rintro ⟨j, hj, e⟩
      refine ⟨_, ⟨(⟨⟨j, le hj⟩ * q.out⁻¹ * a, by simpa [I, Subgroup.mem_subgroupOf, mul_smul] using e⟩ : I)⁻¹, rfl⟩, ?_⟩
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      refine QuotientGroup.eq.2 ?_
      simpa [Subgroup.mem_subgroupOf, Subgroup.smul_def] using hj
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (J.subgroupOf G) (a * (i.1 * 1))
      refine ⟨u.1.1, u.2, ?_⟩
      erw [hu]
      simpa [mul_smul, inv_smul_eq_iff] using (show i.1.1 • W = W from i.2).symm
  rw [e, Set.ncard_image_of_injective _ (MulAction.injective a), ← MulAction.index_stabilizer, ← Subgroup.relIndex_subgroupOf (L := G) inf_le_left, Subgroup.inf_subgroupOf_left]
  congr 1
  ext i
  have : i.1.1 ∈ MulAction.stabilizer A W := i.2
  simp only [MulAction.mem_stabilizer_iff (G := I), Subgroup.mem_subgroupOf, Subgroup.mem_inf, this, and_true]
  exact QuotientGroup.eq.trans (by simp [Subgroup.mem_subgroupOf, Subgroup.smul_def])
theorem of_cnt (cg : InertiaGeneration) (hp : p ≠ 2) (fi : S.Finite) {w : X.Ω} (m : w ∈ adjoin (Qb p) S) (hw : Transcendental (Qb p) w) (G : Subgroup X.Au) (hG : G = X.PointwiseFixingSubgroup (insert w X.ConstantField₃)) {V W : X.ValuationRings}
    (hV : V ∈ X.PP w {0}) (pw : IsPlaceTrivialOnConstants ℚ_[p] W) {u : X.Ω} (hu : IsUniformiserIn X (adjoin (Qb p) S) W u) {k : ℤ} (hk : W.valuation w = W.valuation u ^ k) :
    {q : G ⧸ (X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃)).subgroupOf G | AreConjugatePlaces S (q.out.1⁻¹ • V) W}.ncard = max k 0 := by
  subst hG
  obtain ⟨u0, -, h⟩ := (cg p X hp _ w m hw (germ_mem_fixing_adjoin_of_finite fi) W pw).2.2 u hu
  have le : X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) ≤ X.PointwiseFixingSubgroup (insert w X.ConstantField₃) := fun s hs => mem_Fx_insert_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 (Fx_adjoin_Qb_eq_Fx_union_Cs S ▸ hs) w m, Fx_le_Fx_of_subset Set.subset_union_right hs⟩
  have lt : W.valuation w < 1 ↔ 0 < k := by rw [hk]; exact zpow_lt_one_iff_right_of_lt_one₀ ((Valuation.pos_iff _).2 u0) hu.2.1
  by_cases k0 : 0 < k
  · obtain ⟨a, ha, rfl⟩ := exists_smul_eq_of_mem_PP_singleton hw (V := W) ⟨pw, (mem_and_ev_eq_iff_valuation_sub_c_lt_one pw).2 (by simpa using lt.2 k0)⟩ hV
    obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le k0.le
    have := ((h w m e (by rw [hk, zpow_natCast])).2 (by omega)).1
    rw [Fx_adjoin_Qb_eq_Fx_union_Cs, ← of_orb _ _ le W ⟨a, ha⟩] at this
    rw [max_eq_left k0.le]
    exact congrArg _ this
  · rw [max_eq_right (not_lt.1 k0), Nat.cast_eq_zero]
    refine (congrArg _ (Set.eq_empty_of_forall_notMem ?_)).trans (Set.ncard_empty _)
    rintro q ⟨j, hj, e⟩
    refine k0 (lt.1 ?_)
    have := smul_mem_PP_of_mem_Fx_insert_Cs (le hj) (smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem q.out.2) hV)
    rw [e] at this
    exact (ev_eq_zero_iff_valuation_lt_one pw this.2.1).1 this.2.2
theorem lo_O2 (cg : InertiaGeneration) : O2 := by
  classical
  intro p _ X hp S l fi ne ad co I J _ _ f y z ⟨m, f0, py, pz, h⟩
  obtain ⟨t, tm, ht⟩ := exists_transcendental_of_adjoin_ne_bot ne
  have key : ∀ (I J : Type) [Fintype I] [Fintype J] (y : I → X.ValuationRings) (z : J → X.ValuationRings), (∀ i, IsPlaceTrivialOnConstants ℚ_[p] (y i)) → (∀ j, IsPlaceTrivialOnConstants ℚ_[p] (z j)) →
      (∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → {i | AreConjugatePlaces S (y i) W}.ncard = {j | AreConjugatePlaces S (z j) W}.ncard) → ∑ i, la S l (y i) = ∑ j, la S l (z j) := fun I J _ _ y z py pz h => by
    let φ := fun c => la S l (Function.invFun (cm S) c)
    have e : ∀ U, IsPlaceTrivialOnConstants ℚ_[p] U → la S l U = φ (cm S U) := fun U u => (lo_O0 p X hp S l fi ne ad co U u).2 _ ((sm_iff_cm_eq ne).2 (Function.invFun_eq ⟨U, rfl⟩).symm)
    simp only [e _ (py _), e _ (pz _)]
    refine of_sum (fun i => cm S (y i)) (fun j => cm S (z j)) φ fun c => ?_
    by_cases a : ∃ W, IsPlaceTrivialOnConstants ℚ_[p] W ∧ cm S W = c
    · obtain ⟨W, w, rfl⟩ := a
      simpa only [sm_iff_cm_eq ne] using h W w
    · rw [Set.eq_empty_of_forall_notMem (s := {i | _}) fun i e => a ⟨_, py i, e⟩, Set.eq_empty_of_forall_notMem (s := {i | _}) fun i e => a ⟨_, pz i, e⟩, Set.ncard_empty, Set.ncard_empty]
  have od : ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → ∃ u, IsUniformiserIn X (adjoin (Qb p) S) W u ∧ u ≠ 0 ∧ W.valuation f = W.valuation u ^ (({i | AreConjugatePlaces S (y i) W}.ncard : ℤ) - {j | AreConjugatePlaces S (z j) W}.ncard) := fun W w => by
    obtain ⟨⟨u, hu⟩, -, k⟩ := cg p X hp _ t (subset_adjoin _ _ tm) ht (germ_mem_fixing_adjoin_of_finite fi) W w
    have u0 := (Valuation.ne_zero_iff W.valuation).2 (k u hu).1
    refine ⟨u, hu, (k u hu).1, ?_⟩
    rw [zpow_sub₀ u0, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ u0), ← map_pow, ← map_pow, ← map_mul, h W u w hu]
  by_cases hf : IsAlgebraic (Qb p) f
  · obtain ⟨a, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 hf
    refine (key I J y z py pz fun W w => ?_).eventuallyEq
    obtain ⟨u, hu, u0, e⟩ := od W w
    rw [valuation_c_eq_one w fun e => f0 (by simp [e]), eq_comm, zpow_eq_one_iff_right₀ zero_le' hu.2.1.ne] at e
    omega
  have hf' : Transcendental (Qb p) f⁻¹ := fun a => hf (IsAlgebraic.inv_iff.1 a)
  have : ((X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃)).subgroupOf (X.PointwiseFixingSubgroup (insert f X.ConstantField₃))).FiniteIndex := by
    convert finiteIndex_Fx_subgroupOf ev_holds₂ hp hf (J := X.PointwiseFixingSubgroup (insert f X.ConstantField₃)) (Fx_le_Fx_of_subset (by simp)) fi using 1
    ext s
    simp [Subgroup.mem_subgroupOf, Fx_union_eq_inf, (mem_Fx_insert_iff.1 s.2).2]
  have := Fintype.ofFinite (X.PointwiseFixingSubgroup (insert f X.ConstantField₃) ⧸ (X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃)).subgroupOf (X.PointwiseFixingSubgroup (insert f X.ConstantField₃)))
  obtain ⟨V, hV⟩ := PP_singleton_nonempty hf 0
  obtain ⟨V', hV'⟩ := PP_singleton_nonempty hf' 0
  have e := key _ _ (Sum.elim y fun q : X.PointwiseFixingSubgroup (insert f X.ConstantField₃) ⧸ (X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃)).subgroupOf _ => q.out.1⁻¹ • V') (Sum.elim z fun q : X.PointwiseFixingSubgroup (insert f X.ConstantField₃) ⧸ (X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃)).subgroupOf _ => q.out.1⁻¹ • V)
    (Sum.rec py fun _ => Pl_smul_valuationSubring hV'.1 _) (Sum.rec pz fun _ => Pl_smul_valuationSubring hV.1 _) fun W w => by
      obtain ⟨u, hu, -, e⟩ := od W w
      have a := of_cnt cg hp fi m hf _ rfl hV w hu e
      have b := of_cnt cg hp fi (inv_mem m) hf' (X.PointwiseFixingSubgroup (insert f X.ConstantField₃)) (by ext s; simp [mem_Fx_insert_Cs_iff]) hV' w hu (by rw [map_inv₀, e, ← zpow_neg])
      rw [ncard_sumElim_eq_add (AreConjugatePlaces S · W), ncard_sumElim_eq_add (AreConjugatePlaces S · W)]
      omega
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at e
  filter_upwards [fibre_sum_eventuallyEq cg p X hp S l fi ne ad co f hf _ rfl V V' hV.1 hV'.1] with σ k
  have := congrFun e σ
  rw [Pi.add_apply, Pi.add_apply, k] at this
  exact add_right_cancel this
end ProPGrothendieck.FibreSums
