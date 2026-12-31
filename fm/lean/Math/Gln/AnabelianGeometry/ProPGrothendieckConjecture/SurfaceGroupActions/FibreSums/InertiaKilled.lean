import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.DecompositionGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.PlaceConjugacyCriterion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.OneCurveFibre
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.FiniteExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.Kummer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part12

noncomputable section
namespace ProPGrothendieck.FibreSums
open IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {S : Set X.Ω} {l : X.Au → ℤ_[p]}
theorem exists_transcendental_of_adjoin_ne_bot (h : adjoin (Qb p) S ≠ ⊥) : ∃ t ∈ S, Transcendental (Qb p) t := by
  by_contra n
  push Not at n
  refine h (le_bot_iff.1 (adjoin_le_iff.2 fun t ht => ?_))
  obtain ⟨a, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (not_not.1 (n t ht))
  exact IntermediateField.algebraMap_mem _ a
section
variable {J : Subgroup X.Au} (ad : ∀ s ∈ J, ∀ s' ∈ J, l (s * s') = l s + l s')
include ad
theorem additive_character_one : l 1 = 0 := by simpa using ad 1 J.one_mem 1 J.one_mem
theorem additive_character_inv {s : X.Au} (h : s ∈ J) : l s⁻¹ = -l s := by
  have := ad s h s⁻¹ (J.inv_mem h)
  rw [mul_inv_cancel, additive_character_one ad] at this
  linear_combination -this
theorem apply_conj_eq_of_mem {s g : X.Au} (h : s ∈ J) (k : g ∈ J) : l (g * s * g⁻¹) = l s := by
  rw [ad _ (J.mul_mem k h) _ (J.inv_mem k), ad _ k _ h, additive_character_inv ad k]; ring
theorem additive_character_pow {s : X.Au} (h : s ∈ J) (n : ℕ) : l (s ^ n) = n * l s := by
  induction n with
  | zero => simpa using additive_character_one ad
  | succ n i => rw [pow_succ, ad _ (J.pow_mem h n) _ h, i]; push_cast; ring
end
theorem rootOfUnityPadicPow_add₂ (m : ℕ) (a b : ℤ_[p]) : rootOfUnityPadicPow X m (a + b) = rootOfUnityPadicPow X m a * rootOfUnityPadicPow X m b := by
  have := rootOfUnityPadicPow_add_cyclotomicChar_mul (X := X) m a b 1
  rw [map_one, Units.val_one, one_mul, AlgEquiv.one_apply] at this
  rw [this, mul_comm]
theorem rootOfUnityPadicPow_pow_eq_one (m : ℕ) (a : ℤ_[p]) : X.c (rootOfUnityPadicPow X m a) ^ p ^ m = 1 := by
  rw [← map_pow, rootOfUnityPadicPow, ← pow_mul, mul_comm, pow_mul, (X.ep m).1.pow_eq_one, one_pow, map_one]
theorem exists_resolvent_rootOfUnityPadicPow (L : IntermediateField (Qb p) X.Ω) {t : X.Ω} (m : t ∈ L) (ht : Transcendental (Qb p) t) (ad : ∀ s ∈ X.PointwiseFixingSubgroup L, ∀ s' ∈ X.PointwiseFixingSubgroup L, l (s * s') = l s + l s')
    (co : ∀ ε > 0, ∃ R : Set X.Ω, R.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup R, s ∈ X.PointwiseFixingSubgroup L → ‖l s‖ ≤ ε) (n : ℕ) : ∃ r ≠ 0, ∀ s ∈ X.PointwiseFixingSubgroup L, s r = X.c (rootOfUnityPadicPow X n (l s)) * r := by
  have := SurfaceActionWeightCriterion.isAlgebraic_of_mem_of_transcendental m ht
  have : IsAlgClosure L X.Ω := ⟨inferInstance, this⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  let k : X.PointwiseFixingSubgroup L →* X.Ωˣ := MonoidHom.mk' (fun s => Units.mk0 (X.c (rootOfUnityPadicPow X n (l s))) ((map_ne_zero _).2 (rootOfUnityPadicPow_ne n _))) fun a b => Units.ext (by
    simp only [Units.val_mk0, Units.val_mul, Subgroup.coe_mul]; rw [ad _ a.2 _ b.2, rootOfUnityPadicPow_add₂, map_mul])
  have o : IsOpen (SurfaceActionWeightCriterion.algEquivMulEquivFixing X L ⁻¹' k.ker) := (SurfaceActionWeightCriterion.isOpen_preimage_algEquivMulEquivFixing_iff _).2 (by
    obtain ⟨R, f, h⟩ := co ((p : ℝ) ^ (-(n : ℤ))) (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)
    refine ⟨R, f, fun s hs => Units.ext ?_⟩
    have z : PadicInt.toZModPow n (l s) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]; exact h s hs s.2
    simp [k, rootOfUnityPadicPow, z])
  let k' := k.comp (SurfaceActionWeightCriterion.algEquivMulEquivFixing X L).toMonoidHom
  have lc : IsLocallyConstant k' := (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨(x⁻¹ * ·) ⁻¹' (SurfaceActionWeightCriterion.algEquivMulEquivFixing X L ⁻¹' k.ker), o.preimage (by fun_prop), by simp, fun y hy => by
    have : k' (x⁻¹ * y) = 1 := hy
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm⟩
  obtain ⟨r, r0, h⟩ := FinitelyGeneratedFields.km L X.Ω ⊤ (k'.comp (Subgroup.subtype _)) (lc.comp_continuous continuous_subtype_val) fun g h => g.1.commutes (algebraMap (Qb p) L _)
  exact ⟨r, r0, fun s hs => h ⟨(SurfaceActionWeightCriterion.algEquivMulEquivFixing X L).symm ⟨s, hs⟩, trivial⟩⟩
theorem valuation_apply_eq_of_smul_eq {t : X.Ω} (ht : Transcendental (Qb p) t) {V : X.ValuationRings} {g : X.Au} (e : g t = t) (h : g • V = V) (x : X.Ω) : V.valuation (g x) = V.valuation x := by
  have := isAlgebraic_adjoin_simple_of_transcendental ht
  exact FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ (F := ℚ_[p]⟮t⟯) V { g.toRingEquiv with commutes' := fun y => apply_eq_self_of_mem_Fx_of_mem_adjoin (mem_Fx_singleton_iff.2 e) y.2 } (smul_valuationSubring_eq_iff₂.1 h) x
theorem fixing_union_constants_le : X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) ≤ X.PointwiseFixingSubgroup S := Fx_le_Fx_of_subset Set.subset_union_left
theorem mem_fixing_union_constants_iff {s : X.Au} : s ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) ↔ s ∈ X.PointwiseFixingSubgroup S ∧ X.res s = 1 := by rw [Fx_union_eq_inf, Subgroup.mem_inf, res_eq_one_iff_fixes_Cs]
theorem character_eq_zero_on_inertia : ForAllFiniteSetsAndCharacters fun p _ X S l => ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ s ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃), s • V = V → l s = 0 := by
  intro p _ X hp S l fi ne ad co V v s hs e
  obtain ⟨t, m, ht⟩ := exists_transcendental_of_adjoin_ne_bot ne
  obtain ⟨U, hU⟩ := exists_openSubgroup_res_lift_stabilizer v fi
  obtain ⟨_, h⟩ := tb_holds₃ p hp U
  obtain ⟨σ, ⟨h1, -⟩, h2, -⟩ := h 1 one_pos
  obtain ⟨g, g1, g2, rfl⟩ := hU σ h1
  have key : l s = 0 + padicCyclotomicChar (X.res g) * l s := rootOfUnityPadicPow_inj (X := X) fun n => by
    obtain ⟨r, r0, k⟩ := exists_resolvent_rootOfUnityPadicPow (l := l) (adjoin (Qb p) S) (subset_adjoin _ _ m) ht (by
      rw [Fx_adjoin_Qb_eq_Fx_union_Cs]; exact fun a ha b hb => ad a (fixing_union_constants_le ha) b (fixing_union_constants_le hb)) (fun ε h => (co ε h).imp fun R k => ⟨k.1, fun s a _ => k.2 s a⟩) n
    rw [Fx_adjoin_Qb_eq_Fx_union_Cs] at k
    have c := k (g * s * g⁻¹) (mem_fixing_union_constants_iff.2 ⟨mul_mem (mul_mem g1 (fixing_union_constants_le hs)) (inv_mem g1), by simp [(mem_fixing_union_constants_iff.1 hs).2]⟩)
    rw [apply_conj_eq_of_mem ad (fixing_union_constants_le hs) g1] at c
    have i : FinitelyGeneratedFields.In V s := fun x hx => by
      have a := ev_smul_apply_of_fixes_c v (mem_Fx_Cs_iff.1 (res_eq_one_iff_fixes_Cs.1 (mem_fixing_union_constants_iff.1 hs).2)) hx
      have b : s x ∈ V := (smul_valuationSubring_eq_iff₂.1 e x).2 hx
      rw [e] at a
      rw [← ev_eq_zero_iff_valuation_lt_one v (sub_mem b hx), place_ev_sub v b hx, a, sub_self]
    have := (FinitelyGeneratedFields.tm X.Ω V s.toRingEquiv g.toRingEquiv (p ^ n) r _ _ (by
      rw [← map_natCast X.c]; exact valuation_c_eq_one v (Nat.cast_ne_zero.2 (prime_pow_ne_zero₂ n))) i (valuation_apply_eq_of_smul_eq ht (mem_Fx_iff_forall_apply_eq.1 g1 t m) g2)).2 r0 (rootOfUnityPadicPow_pow_eq_one n _) (rootOfUnityPadicPow_pow_eq_one n _) (k s hs) c
    rw [rootOfUnityPadicPow_add_cyclotomicChar_mul, rootOfUnityPadicPow_zero, mul_one]
    exact X.c.injective (this.trans (c_res_eq_apply_c g _).symm)
  by_contra n
  refine h2 (Units.ext (mul_right_cancel₀ n ?_))
  rw [zero_add] at key
  rw [← key, Units.val_one, one_mul]
theorem lo_O0 : O0 := by
  intro p _ X hp S l fi ne ad co V v
  refine ⟨fun s hs e => ?_, ?_⟩
  · obtain ⟨s', h1, h2, h3, h4⟩ := Classical.epsilon_spec (p := fun a => ∃ s' ∈ X.PointwiseFixingSubgroup S, s' • V = V ∧ X.res s' = X.res s ∧ l s' = a) ⟨_, s, hs, e, rfl, rfl⟩
    have := character_eq_zero_on_inertia p X hp S l fi ne ad co V v (s' * s⁻¹) (mem_fixing_union_constants_iff.2 ⟨mul_mem h1 (inv_mem hs), by simp [h3]⟩) (by rw [mul_smul, inv_smul_eq_iff.2 e.symm, h2])
    rw [ad _ h1 _ (inv_mem hs), additive_character_inv ad hs, h4] at this
    exact add_neg_eq_zero.1 this
  · have k : ∀ V g σ a, g ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) → (∃ s ∈ X.PointwiseFixingSubgroup S, s • V = V ∧ X.res s = σ ∧ l s = a) → ∃ s ∈ X.PointwiseFixingSubgroup S, s • g • (V : X.ValuationRings) = g • V ∧ X.res s = σ ∧ l s = a :=
      fun V g σ a hg ⟨s, h1, h2, h3, h4⟩ => ⟨g * s * g⁻¹, mul_mem (mul_mem (fixing_union_constants_le hg) h1) (inv_mem (fixing_union_constants_le hg)), by rw [mul_smul, mul_smul, inv_smul_smul, h2],
        by simp [(mem_fixing_union_constants_iff.1 hg).2, h3], by rw [apply_conj_eq_of_mem ad h1 (fixing_union_constants_le hg), h4]⟩
    rintro W ⟨g, hg, rfl⟩
    funext σ
    unfold la
    congr 1
    funext a
    exact propext ⟨k V g σ a hg, fun h => by simpa using k _ g⁻¹ σ a (inv_mem hg) h⟩
theorem eventually_exists_stabilising_lift {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {T : Set X.Ω} (f : T.Finite) : ∀ᶠ σ in 𝓝 1, ∃ s ∈ X.PointwiseFixingSubgroup T, s • V = V ∧ X.res s = σ := by
  obtain ⟨U, h⟩ := exists_openSubgroup_res_lift_stabilizer v f
  exact mem_of_superset U.mem_nhds_one h
theorem lo_O1 (lc : SurfaceActionWeightCriterion.LC) : O1 := by
  intro p _ X hp S l fi ne ad co V v
  obtain ⟨h, m, C, h1, h2⟩ := lc p X hp S l ⟨fi, ad, co⟩ ne (character_eq_zero_on_inertia p X hp S l fi ne ad co) V v
  have n : h ∉ V := (h1 V v).2 ⟨1, one_mem _, one_smul _ _⟩
  have c0 : 0 < max C 1 := lt_max_of_lt_right one_pos
  refine ⟨{h⁻¹}, (max C 1)⁻¹, inv_pos.2 c0, by simpa using ⟨m, (inv_mem_and_ev_inv_eq_zero_of_notMem v n).1⟩, fun W w k => ?_⟩
  obtain ⟨k1, k2⟩ := k _ (Finset.mem_singleton_self _)
  obtain ⟨T, f, hT⟩ := h2 W w fun a => by
    have h0 : h ≠ 0 := fun e => n (e ▸ zero_mem _)
    have e := place_ev_mul w a k1
    rw [mul_inv_cancel₀ h0, placeValue_one w] at e
    rw [(inv_mem_and_ev_inv_eq_zero_of_notMem v n).2, sub_zero, eq_inv_of_mul_eq_one_right e.symm, norm_inv, inv_lt_inv₀ (norm_pos_iff.2 (left_ne_zero_of_mul_eq_one e.symm)) c0] at k2
    exact (le_max_left _ _).trans k2.le
  filter_upwards [eventually_exists_stabilising_lift v (f.union fi), eventually_exists_stabilising_lift w (f.union fi)]
  rintro σ ⟨g, g1, g2, g3⟩ ⟨s, s1, s2, s3⟩
  rw [Fx_union_eq_inf] at g1 s1
  have a := (lo_O0 p X hp S l fi ne ad co V v).1 g g1.2 g2
  have b := (lo_O0 p X hp S l fi ne ad co W w).1 s s1.2 s2
  rw [g3] at a; rw [s3] at b
  rw [a, b]; exact hT g g1.1 s s1.1 g2 s2 (g3.trans s3.symm)
theorem lo_O5 (o1 : O1) (o2 : O2) (o3 : O3) (o4 : O4) : O5 := by
  intro p _ X hp S l fi ne ad co V W v w
  obtain ⟨g, Y, hY, h⟩ := o3 p X hp S l fi ne ad co V W v w
  choose f y hy hd using h
  have pl : ∀ k i, IsPlaceTrivialOnConstants ℚ_[p] (y k i) := fun k i => (hd k).2.2.1 (.inl i)
  have k : ∀ i, ∃ Z, ∀ᶠ k in hyperfilter ℕ, la S l Z =ᶠ[𝓝 1] la S l (y k i) := fun i => by
    obtain ⟨Z, z, hz⟩ := o4 p X hp S l fi ne ad co (hyperfilter ℕ) (y · i) (pl · i) fun f m => (hY f m).imp fun d h _ ⟨k, e⟩ => h _ (e ▸ hy k i)
    obtain ⟨A, ε, e0, a, b⟩ := o1 p X hp S l fi ne ad co Z z
    refine ⟨Z, ((eventually_all_finset A).2 fun x hx => ?_).mono fun k => b _ (pl k i)⟩
    have := hz x (a x hx).1 (a x hx).2
    exact this.1.and ((Metric.tendsto_nhds.1 this.2 ε e0).mono fun k h => by rwa [dist_eq_norm] at h)
  choose Z hZ using k
  have e := eventually_all.2 hZ
  obtain ⟨a, ha⟩ := e.exists
  obtain ⟨b, hb, ab⟩ := (e.and (hyperfilter_le_cofinite (eventually_cofinite_ne a))).exists
  filter_upwards [eventually_all.2 ha, eventually_all.2 hb, o2 p X hp S l fi ne ad co _ _ _ _ _ (hd a), o2 p X hp S l fi ne ad co _ _ _ _ _ (hd b)] with σ h1 h2 h3 h4
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Finset.sum_apply, ← h1, ← h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3 h4
  refine mul_left_cancel₀ (a := (b : ℤ_[p]) - a) (sub_ne_zero.2 (Nat.cast_injective.ne ab)) ?_
  linear_combination h3 - h4
end ProPGrothendieck.FibreSums
