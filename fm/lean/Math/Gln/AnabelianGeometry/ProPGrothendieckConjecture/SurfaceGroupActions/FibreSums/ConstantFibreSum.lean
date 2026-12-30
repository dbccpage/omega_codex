import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FibreSums.InertiaKilled
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.NormStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part14

noncomputable section
namespace ProPGrothendieck.FibreSums
open IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {S : Set X.Ω} {l : X.Au → ℤ_[p]}
theorem germ_mem_fixing_adjoin_of_finite {T : Set X.Ω} (f : T.Finite) : AutomorphismCondition X (· ∈ X.PointwiseFixingSubgroup (adjoin (Qb p) T)) := ⟨T, f, fun s h => by rwa [Fx_adjoin_Qb_eq_Fx_union_Cs]⟩
theorem unramified_character_on_line_eq_zero (cg : InertiaGeneration) (hp : p ≠ 2) {f : X.Ω} (hf : Transcendental (Qb p) f) (ad : ∀ s ∈ X.PointwiseFixingSubgroup (insert f X.ConstantField₃), ∀ s' ∈ X.PointwiseFixingSubgroup (insert f X.ConstantField₃), l (s * s') = l s + l s')
    (co : ∀ ε > 0, ∃ R : Set X.Ω, R.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup R, s ∈ X.PointwiseFixingSubgroup (insert f X.ConstantField₃) → ‖l s‖ ≤ ε) (un : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ s ∈ X.PointwiseFixingSubgroup (insert f X.ConstantField₃), s • V = V → l s = 0) :
    ∀ s ∈ X.PointwiseFixingSubgroup (insert f X.ConstantField₃), l s = 0 := fun s hs => rootOfUnityPadicPow_inj (X := X) fun n => by
  have E : X.PointwiseFixingSubgroup ((Qb p)⟮f⟯ : IntermediateField _ _) = X.PointwiseFixingSubgroup (insert f X.ConstantField₃) := Fx_adjoin_Qb_eq_Fx_union_Cs {f}
  obtain ⟨r, r0, k⟩ := exists_resolvent_rootOfUnityPadicPow (l := l) (Qb p)⟮f⟯ (mem_adjoin_simple_self _ f) hf (by rwa [E]) (by rwa [E]) n
  rw [E] at k
  obtain ⟨y, hy, e⟩ := FinitelyGeneratedFields.exists_mem_adjoin_pow_eq_of_valuation_eq f hf _ (prime_pow_ne_zero₂ (p := p) n) r r0 ((mem_adjoin_iff_fixed hf).2 fun g hg => by rw [map_pow, k g hg, mul_pow, rootOfUnityPadicPow_pow_eq_one, one_mul]) fun V v1 v2 => by
    have v : IsPlaceTrivialOnConstants ℚ_[p] V := Pl_iff_ne_top_and_c_mem.2 ⟨v1, v2⟩
    obtain ⟨w, m, w1, w2⟩ : ∃ w ∈ (Qb p)⟮f⟯, V.valuation w < 1 ∧ w ≠ 0 ∧ ∀ g ∈ X.PointwiseFixingSubgroup (insert w X.ConstantField₃), g f = f := by
      by_cases h : f ∈ V
      · refine ⟨f - X.c (X.ev V f), sub_mem (mem_adjoin_simple_self _ f) (IntermediateField.algebraMap_mem _ _), valuation_sub_placeValue_lt_one v h, fun e => hf (isAlgebraic_Qb_iff_mem_Cs.2 ⟨_, (sub_eq_zero.1 e).symm⟩), fun g hg => ?_⟩
        have := mem_Fx_insert_Cs_iff.1 hg
        simpa [this.2] using this.1
      · exact ⟨f⁻¹, inv_mem (mem_adjoin_simple_self _ f), Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.2 (.inr (by rwa [inv_inv])), inv_ne_zero fun e => h (e ▸ zero_mem _), fun g hg => by simpa using (mem_Fx_insert_Cs_iff.1 hg).1⟩
    have fm : f ∈ adjoin (Qb p) {f, r} := subset_adjoin _ _ (by simp)
    obtain ⟨⟨u, hu⟩, -, h⟩ := cg p X hp (adjoin (Qb p) {f, r}) f fm hf (germ_mem_fixing_adjoin_of_finite (Set.toFinite _)) V v
    obtain ⟨u0, h1, h2⟩ := h u hu
    have wm := adjoin_simple_le_iff.2 fm m
    obtain ⟨a, ha⟩ := h1 w wm w2.1
    obtain ⟨b, hb⟩ := h1 r (subset_adjoin _ _ (by simp)) r0
    have a0 : 0 < a := by rw [ha] at w1; exact (zpow_lt_one_iff_right_of_lt_one₀ ((Valuation.pos_iff _).2 u0) hu.2.1).1 w1
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le a0.le
    have := ((h2 w wm a (by rw [ha, zpow_natCast])).2 (by omega)).1
    replace this := this.symm.trans (Subgroup.relIndex_eq_one.2 fun g hg => Subgroup.mem_inf.2 ⟨by
      have gm : g ∈ X.PointwiseFixingSubgroup (insert f X.ConstantField₃) := mem_Fx_insert_Cs_iff.2 ⟨w2.2 g hg.1, (mem_Fx_insert_Cs_iff.1 hg.1).2⟩
      have := k g gm
      rw [un V v g gm hg.2, rootOfUnityPadicPow_zero, map_one, one_mul] at this
      rw [Fx_adjoin_Qb_eq_Fx_union_Cs, Fx_union_eq_inf]
      exact ⟨mem_Fx_iff_forall_apply_eq.2 (by simp [this, w2.2 g hg.1]), mem_Fx_Cs_iff.2 (mem_Fx_insert_Cs_iff.1 hg.1).2⟩, hg.2⟩)
    subst this
    exact ⟨w ^ b, zpow_mem m b, by rw [map_zpow₀, ha, hb]; simp⟩
  have y0 : y ≠ 0 := by rintro rfl; exact pow_ne_zero _ r0 (e.trans (zero_pow (prime_pow_ne_zero₂ n)))
  obtain ⟨a, ha⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (IsAlgebraic.of_pow (Nat.pos_of_ne_zero (prime_pow_ne_zero₂ (p := p) n)) (r := r / y) (by rw [div_pow, e, div_self (pow_ne_zero _ y0)]; exact isAlgebraic_one))
  have s2 : s (r / y) = r / y := ha ▸ (mem_Fx_insert_Cs_iff.1 hs).2 a
  rw [map_div₀, apply_eq_self_of_mem_adjoin hs hy, div_left_inj' y0, k s hs, mul_left_eq_self₀] at s2
  rw [rootOfUnityPadicPow_zero]
  exact X.c.injective ((s2.resolve_right r0).trans (map_one _).symm)
theorem exists_transfer_eq_sum_cosets {G : Type} [Group G] {A : Type} [AddCommGroup A] (J : Subgroup G) [Fintype (G ⧸ J)] (l : G → A) (ad : ∀ s ∈ J, ∀ s' ∈ J, l (s * s') = l s + l s') :
    ∃ v : G → A, (∀ s s', v (s * s') = v s + v s') ∧ ∀ s, (∀ h : G, h⁻¹ * s * h ∈ J) → v s = ∑ q : G ⧸ J, l (q.out⁻¹ * s * q.out) := by
  have m : ∀ (s : G) (q : G ⧸ J), (s • q).out⁻¹ * s * q.out ∈ J := fun s q => by
    rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
  refine ⟨fun s => ∑ q : G ⧸ J, l ((s • q).out⁻¹ * s * q.out), fun s s' => ?_, fun s h => Finset.sum_congr rfl fun q _ => ?_⟩
  · beta_reduce
    rw [← Equiv.sum_comp (MulAction.toPerm s') fun q : G ⧸ J => l ((s • q).out⁻¹ * s * q.out), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [MulAction.toPerm_apply, ← ad _ (m _ _) _ (m _ _), mul_smul]
    congr 1
    simp [mul_assoc]
  · have : s • q = q := by
      conv_lhs => rw [← QuotientGroup.out_eq' q, MulAction.Quotient.smul_mk]
      rw [eq_comm]
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rw [QuotientGroup.eq, smul_eq_mul, ← mul_assoc]; exact h _
    rw [this]
theorem fibre_sum_eventuallyEq (cg : InertiaGeneration) : ForAllFiniteSetsAndCharacters fun p _ X S l => ∀ f, Transcendental (Qb p) f → ∀ (G : Subgroup X.Au) [Fintype (G ⧸ (X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃)).subgroupOf G)], G = X.PointwiseFixingSubgroup (insert f X.ConstantField₃) → ∀ V W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → IsPlaceTrivialOnConstants ℚ_[p] W →
    ∑ q : G ⧸ (X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃)).subgroupOf G, la S l (q.out.1⁻¹ • V) =ᶠ[𝓝 1] ∑ q : G ⧸ (X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃)).subgroupOf G, la S l (q.out.1⁻¹ • W) := by
  classical
  intro p _ X hp S l fi ne ad co f hf G _ hG V W v w
  subst hG
  have le : X.PointwiseFixingSubgroup (insert f X.ConstantField₃) ≤ X.PointwiseFixingSubgroup {f} := Fx_le_Fx_of_subset (by simp)
  have st : ∀ R : Set X.Ω, R.Finite → ∃ T : Set X.Ω, T.Finite ∧ ∀ g ∈ X.PointwiseFixingSubgroup T, ∀ h ∈ X.PointwiseFixingSubgroup (insert f X.ConstantField₃), h⁻¹ * g * h ∈ X.PointwiseFixingSubgroup R := fun R r => by
    obtain ⟨T, a, b, c, -⟩ := exists_finite_superset_stable_Fx_singleton ev_holds₂ hp hf r
    exact ⟨T, b, fun g hg h hh => mem_Fx_iff_forall_apply_eq.2 fun x hx => by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 hg _ (c h (le hh) x (a hx))]; exact h.symm_apply_apply x⟩
  obtain ⟨ν, n1, n2⟩ := exists_transfer_eq_sum_cosets ((X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃)).subgroupOf (X.PointwiseFixingSubgroup (insert f X.ConstantField₃))) (fun s => l s.1) fun a ha b hb => ad _ (fixing_union_constants_le ha) _ (fixing_union_constants_le hb)
  obtain ⟨T, tf, hT⟩ := st S fi
  have rs : ∀ h : X.PointwiseFixingSubgroup (insert f X.ConstantField₃), X.res h.1 = 1 := fun h => res_eq_one_iff_fixes_Cs.2 (mem_Fx_insert_iff.1 h.2).2
  have mj : ∀ s h : X.PointwiseFixingSubgroup (insert f X.ConstantField₃), s.1 ∈ X.PointwiseFixingSubgroup T → h.1⁻¹ * s.1 * h.1 ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) := fun s h a => mem_fixing_union_constants_iff.2 ⟨hT _ a _ h.2, by simp [rs]⟩
  let ν' : X.Au → ℤ_[p] := fun s => if h : s ∈ X.PointwiseFixingSubgroup (insert f X.ConstantField₃) then ν ⟨s, h⟩ else 0
  have e' : ∀ s h, ν' s = ν ⟨s, h⟩ := fun s h => dif_pos h
  have ad' : ∀ s ∈ X.PointwiseFixingSubgroup (insert f X.ConstantField₃), ∀ s' ∈ X.PointwiseFixingSubgroup (insert f X.ConstantField₃), ν' (s * s') = ν' s + ν' s' := fun a ha b hb => by rw [e' _ ha, e' _ hb, e' _ (mul_mem ha hb), ← n1]; rfl
  have z := unramified_character_on_line_eq_zero (l := ν') cg hp hf ad' (fun ε e => by
    obtain ⟨R, r, h⟩ := co ε e
    obtain ⟨T', t', h'⟩ := st R r
    refine ⟨T ∪ T', tf.union t', fun s a b => ?_⟩
    rw [Fx_union_eq_inf] at a
    rw [e' _ b, n2 ⟨_, b⟩ fun h => mj ⟨_, b⟩ h a.1]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg e.le fun q _ => h _ (h' _ a.2 _ q.out.2)) fun U u s hs e => by
    obtain ⟨n, n0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (finiteIndex_Fx_subgroupOf ev_holds₂ hp hf le tf).index_ne_zero ⟨s, hs⟩
    have := additive_character_pow ad' hs n
    rw [e' _ (pow_mem hs n), n2 ⟨_, pow_mem hs n⟩ fun h => mj ⟨_, pow_mem hs n⟩ h hn] at this
    replace this := this.symm.trans (Finset.sum_eq_zero fun q _ => character_eq_zero_on_inertia p X hp S l fi ne ad co (q.out.1⁻¹ • U) (Pl_smul_valuationSubring u _) _ (mj ⟨_, pow_mem hs n⟩ q.out hn) (by
      show (q.out.1⁻¹ * s ^ n * q.out.1) • _ = _
      rw [mul_smul, mul_smul, smul_inv_smul, show (s ^ n) • U = U from pow_mem (MulAction.mem_stabilizer_iff.2 e) n]))
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 n0.ne')
  have k : ∀ U : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] U → ∀ g ∈ X.PointwiseFixingSubgroup T, g • U = U → ∀ h : X.PointwiseFixingSubgroup (insert f X.ConstantField₃), la S l (h.1⁻¹ • U) (X.res g) = l (h.1⁻¹ * g * h.1) := fun U u g hg e h => by
    have := (lo_O0 p X hp S l fi ne ad co _ (Pl_smul_valuationSubring u h.1⁻¹)).1 _ (hT g hg _ h.2) (by rw [mul_smul, mul_smul, smul_inv_smul, e])
    simpa [rs] using this
  filter_upwards [eventually_exists_stabilising_lift v (tf.insert f), eventually_exists_stabilising_lift w (tf.insert f)]
  rintro σ ⟨g, g1, g2, g3⟩ ⟨s, s1, s2, s3⟩
  rw [mem_Fx_insert_iff] at g1 s1
  have a := k V v g g1.2 g2
  have b := k W w s s1.2 s2
  rw [g3] at a; rw [s3] at b
  have m : g * s⁻¹ ∈ X.PointwiseFixingSubgroup (insert f X.ConstantField₃) := mem_Fx_insert_iff.2 ⟨mem_Fx_singleton_iff.1 (mul_mem (mem_Fx_singleton_iff.2 g1.1) (inv_mem (mem_Fx_singleton_iff.2 s1.1))), res_eq_one_iff_fixes_Cs.1 (by simp [g3, s3])⟩
  have m' := mul_mem g1.2 (inv_mem s1.2)
  have c := z _ m
  rw [e' _ m, n2 ⟨_, m⟩ fun h => mj ⟨_, m⟩ h m'] at c
  simp only [Finset.sum_apply, a, b]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← c]
  refine Finset.sum_congr rfl fun q _ => sub_eq_iff_eq_add.2 ?_
  refine Eq.trans ?_ (ad _ (hT _ m' _ q.out.2) _ (hT _ s1.2 _ q.out.2))
  congr 1
  group
end ProPGrothendieck.FibreSums
