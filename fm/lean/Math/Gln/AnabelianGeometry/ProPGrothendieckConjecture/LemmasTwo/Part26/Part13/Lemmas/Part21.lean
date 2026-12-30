import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part01
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open IntermediateField Polynomial ProPGrothendieck.SurfaceActionLimitTower.A ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MotivicMarkedExtensions.T1.H ProPGrothendieck.CurveTowers.G
theorem valuation_trace_sub_sum_lt_one {K F : Type} [Field K] [Field F] [Algebra K F] (M : IntermediateField K F) [FiniteDimensional K M] [Algebra.IsSeparable K M] [Algebra.IsAlgebraic M F] (V₀ : ValuationSubring F) :
    ∃ (ι : Type) (_ : Fintype ι) (V : ι → ValuationSubring F), (∀ i (r : K), (algebraMap K F r ∈ V i ↔ algebraMap K F r ∈ V₀) ∧ ((V i).valuation (algebraMap K F r) < 1 ↔ V₀.valuation (algebraMap K F r) < 1)) ∧
      (∃ i, ∀ a ∈ M, (V i).valuation a < 1 → V₀.valuation a < 1) ∧ ∀ (x : M) (a : ι → K), (∀ i, (V i).valuation (x - algebraMap K F (a i)) < 1) → V₀.valuation (algebraMap K F (Algebra.trace K M x - ∑ i, a i)) < 1 := by
  let E := AlgebraicClosure F
  obtain ⟨W, h⟩ := CurvesPositiveChar.u2_ext (algebraMap F E) V₀
  choose s e using IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := K) (L := M) (M := E) (E := F)
  replace e (i) (x : M) : s i x = i x := AlgHom.congr_fun (e i) x
  have l (i z) : (W.comap (s i : F →+* E)).valuation z < 1 ↔ W.valuation (s i z) < 1 := (valuation_map_lt_one_iff_of_mem_iff₂ (fun _ => .rfl) z).symm
  have c (i) (r : K) : s i (algebraMap K F r) = algebraMap F E (algebraMap K F r) := (s i).commutes r
  refine ⟨_, inferInstance, fun i => W.comap (s i : F →+* E), fun i r => ⟨(iff_of_eq (congrArg (· ∈ W) (c i r))).trans (h _), by rw [l, c, valuation_map_lt_one_iff_of_mem_iff₂ h]⟩, ⟨IsScalarTower.toAlgHom K M E, fun a m o => ?_⟩, fun x a o => ?_⟩
  · rw [l, e _ ⟨a, m⟩] at o; exact (valuation_map_lt_one_iff_of_mem_iff₂ h _).1 o
  rw [← valuation_map_lt_one_iff_of_mem_iff₂ h, ← IsScalarTower.algebraMap_apply, map_sub, trace_eq_sum_embeddings, map_sum, ← Finset.sum_sub_distrib]
  exact W.valuation.map_sum_lt one_ne_zero fun i _ => by simpa only [map_sub, e, AlgHom.commutes] using (l i _).1 (o i)
theorem exists_eq_pow_of_pow_le_of_max_lt_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ : Γ} (g : 0 < γ) (h : ∀ x < 1, x ≤ γ) (M : ℕ) : ∀ x ≤ 1, γ ^ M ≤ x → ∃ n, x = γ ^ n := by
  induction M with
  | zero => exact fun x a b => ⟨0, a.antisymm (by simpa using b) ▸ (pow_zero γ).symm⟩
  | succ M i =>
    intro x a b
    rcases a.eq_or_lt with rfl | a
    · exact ⟨0, (pow_zero γ).symm⟩
    obtain ⟨n, e⟩ := i (x / γ) ((div_le_one₀ g).2 (h x a)) (by rwa [le_div_iff₀ g, ← pow_succ])
    exact ⟨n + 1, by rw [pow_succ, ← e, div_mul_cancel₀ _ g.ne']⟩
variable {k F : Type} [Field k] [Field F] [Algebra k F] {u r y : F} {V V' : ValuationSubring F} {c : k}
theorem valuation_aeval_eq_pow_rootMultiplicity₅ (h : IsPlaceTrivialOnConstants k V) (E : hasValueAt₃ V u c) {q : k[X]} (q0 : q ≠ 0) : V.valuation (aeval u q) = V.valuation (u - algebraMap k F c) ^ q.rootMultiplicity c := by
  obtain ⟨β, e, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q q0 c
  conv_lhs => rw [e]
  simp [valuation_eq_one_of_hasValueAt h (hasValueAt_aeval h E β) (mt dvd_iff_isRoot.2 n)]
theorem div_sub_algebraMap_mem_of_valuation_lt_one (t0 : u - algebraMap k F c ≠ 0) (h : IsPlaceTrivialOnConstants k V) (E : hasValueAt₃ V u c) (h' : IsPlaceTrivialOnConstants k V') (E' : hasValueAt₃ V' u c) (m : r ∈ k⟮u⟯) (l : V.valuation r < 1) : r / (u - algebraMap k F c) ∈ V' := by
  obtain ⟨a, b, rfl⟩ := (mem_adjoin_simple_iff _ _).1 m
  obtain rfl | a0 := eq_or_ne a 0
  · simp
  obtain rfl | b0 := eq_or_ne b 0
  · simp
  have o (V : ValuationSubring F) : 0 < V.valuation (u - algebraMap k F c) := by simpa [pos_iff_ne_zero] using t0
  rw [map_div₀, valuation_aeval_eq_pow_rootMultiplicity₅ h E a0, valuation_aeval_eq_pow_rootMultiplicity₅ h E b0, div_lt_one₀ (pow_pos (o _) _), pow_lt_pow_iff_right_of_lt_one₀ (o _) E] at l
  refine div_mem_of_valuation_le₃ ?_
  rwa [map_div₀, valuation_aeval_eq_pow_rootMultiplicity₅ h' E' a0, valuation_aeval_eq_pow_rootMultiplicity₅ h' E' b0, div_le_iff₀ (pow_pos (o _) _), ← pow_succ', pow_le_pow_iff_right_of_lt_one₀ (o _) E']
variable [Algebra k[X] F] (hu : ∀ q, algebraMap k[X] F q = aeval u q) [Algebra.IsAlgebraic k[X] F]
include hu
theorem exists_valuation_sub_algebraMap_pow_le (h : IsPlaceTrivialOnConstants k V) (E : hasValueAt₃ V u c) (y0 : y ≠ 0) : ∃ M : ℕ, V.valuation (u - algebraMap k F c) ^ M ≤ V.valuation y := by
  obtain ⟨β, β0, i⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := k[X]) y⁻¹).exists_integral_multiple
  have := (V.valuation_le_one_iff _).2 (mem_valuationSubring_of_isIntegral₁₄ hu h (mem_place_of_valuation_sub_lt_one₃ h E) i)
  rw [Algebra.smul_def, hu, map_mul, valuation_aeval_eq_pow_rootMultiplicity₅ h E β0, map_inv₀, mul_inv_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 y0)), one_mul] at this
  exact ⟨_, this⟩
variable (ut : Transcendental k u) [IsAlgClosed k] [CharZero k]
include ut
theorem dual_basis_preserves_simple_pole_residue (M : IntermediateField k⟮u⟯ F) [FiniteDimensional k⟮u⟯ M] : ∃ (τ : M → k⟮u⟯) (n : ℕ) (b η : Fin n → M), (∀ i, IsIntegral k[X] (b i).1) ∧ (∀ x : M, x.1 = ∑ i, τ (x * b i) * (η i).1) ∧ ∀ V c, IsPlaceTrivialOnConstants k V → hasValueAt₃ V u c →
    (∀ i, V.valuation ((u - algebraMap k F c) * η i) < 1) ∧ ∀ (Q : AddSubmonoid k) (x : M), (∀ V', IsPlaceTrivialOnConstants k V' → hasValueAt₃ V' u c → ∃ a ∈ Q, hasValueAt₃ V' ((u - algebraMap k F c) * x) a) → ∃ a ∈ Q, hasValueAt₃ V ((u - algebraMap k F c) * τ x) a := by
  classical
  obtain ⟨_, _, _⟩ := exists_isFractionRing_adjoin_simple hu ut
  have : CharZero k⟮u⟯ := algebraRat.charZero _
  have : Algebra.IsAlgebraic k⟮u⟯ F := ⟨fun a => (IsFractionRing.isAlgebraic_iff k[X] k⟮u⟯ F).1 (Algebra.IsAlgebraic.isAlgebraic a)⟩
  have : Algebra.IsAlgebraic M F := .tower_top (K := k⟮u⟯) M
  have : FaithfulSMul k[X] M := .trans _ k⟮u⟯ _
  have := IsIntegralClosure.finite k[X] k⟮u⟯ M (integralClosure k[X] M)
  have := IsIntegralClosure.module_free k[X] k⟮u⟯ M (integralClosure k[X] M)
  have := IsIntegralClosure.isLocalization k[X] k⟮u⟯ M (integralClosure k[X] M)
  have : IsScalarTower k[X] M F := .of_algebraMap_eq fun _ => rfl
  have ii {x : M} : IsIntegral k[X] x.1 ↔ IsIntegral k[X] x := CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap M F).injective
  let b₀ := Module.finBasis k[X] (integralClosure k[X] M)
  let b := b₀.localizationLocalization k⟮u⟯ (nonZeroDivisors k[X]) M
  refine ⟨Algebra.trace k⟮u⟯ M, _, b, b.traceDual, fun i => ii.2 ((b₀.localizationLocalization_apply k⟮u⟯ (nonZeroDivisors k[X]) M i).symm ▸ (b₀ i).2), fun x => ?_, fun V c h E => ?_⟩
  · conv_lhs => rw [← b.traceDual.sum_repr x]
    rw [IntermediateField.coe_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [b.traceDual_repr_apply]; rfl
  obtain ⟨ι, _, W, w1, ⟨j, w2⟩, w3⟩ := valuation_trace_sub_sum_lt_one M V
  have t0 : u - algebraMap k F c ≠ 0 := fun e => ut (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap c)
  let t : k⟮u⟯ := ⟨_, sub_mem (mem_adjoin_simple_self k u) (IntermediateField.algebraMap_mem _ c)⟩
  have e (i) : hasValueAt₃ (W i) u c := (w1 i t).2.2 E
  have pl (i) : IsPlaceTrivialOnConstants k (W i) := place_of_ne_top_of_isAlgClosed (fun o => ((W i).mem_nonunits_iff_or.1 ((W i).mem_nonunits_iff.2 (e i))).resolve_left t0 (o.ge trivial)) fun a => (w1 i (algebraMap k _ a)).1.2 (place_algebraMap_mem h a)
  replace w3 (x : M) (a : ι → k) (o : ∀ i, hasValueAt₃ (W i) ((u - algebraMap k F c) * x) (a i)) : hasValueAt₃ V ((u - algebraMap k F c) * Algebra.trace k⟮u⟯ M x) (∑ i, a i) := by
    have := w3 (t • x) (fun i => algebraMap k _ (a i)) o
    rwa [map_smul, ← map_sum] at this
  refine ⟨fun i => lt_of_not_ge fun o => ?_, fun Q x o => ?_⟩
  swap
  · choose a a1 a2 using fun i => o _ (pl i) (e i)
    exact ⟨_, sum_mem fun i _ => a1 i, w3 x a a2⟩
  obtain ⟨s, s1, s2, s3, s4⟩ := exists_integral_unit_denominator₃ hu ut h E (L := M.restrictScalars k) (M.algebraMap_mem (AdjoinSimple.gen k u)) (inv_mem (t • b.traceDual i).2) ((V.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ o))
  let G (i) : Prop := ∀ a ∈ M, IsIntegral k[X] a → (W i).valuation a < 1 → V.valuation a < 1
  choose f f1 f2 f3 f4 using fun i => show ∃ f ∈ M, IsIntegral k[X] f ∧ V.valuation f = 1 ∧ (¬ G i → (W i).valuation f < 1) by
    by_contra! n
    exact (n 1 (one_mem _) isIntegral_one (map_one _)).1 fun a a1 a2 a3 => ((V.valuation_le_one_iff _).2 (mem_valuationSubring_of_isIntegral₁₄ hu h (mem_place_of_valuation_sub_lt_one₃ h E) a2)).lt_of_ne fun q => (n a a1 a2 q).2.not_gt a3
  have zi := (IsIntegral.prod f fun i (_ : i ∈ Finset.univ) => f2 i)
  obtain ⟨a, a1⟩ := exists_hasValueAt_of_mem hu ut h (mem_valuationSubring_of_isIntegral₁₄ hu h (mem_place_of_valuation_sub_lt_one₃ h E) (zi.mul s2))
  let z : M := ⟨_, mul_mem (prod_mem fun i (_ : i ∈ Finset.univ) => f1 i) s1⟩
  have := w3 (z * (t • b.traceDual i)⁻¹ * b.traceDual i) (fun i => if G i then a else 0) fun l => by
    rw [show (u - algebraMap k F c) * ↑(z * (t • b.traceDual i)⁻¹ * b.traceDual i) = (∏ i, f i) * s from (mul_left_comm ..).trans (inv_mul_cancel_right₀ (fun q : (u - algebraMap k F c) * b.traceDual i = 0 => by simp [q] at o) _)]
    split_ifs with g
    · obtain ⟨a', a2⟩ := exists_hasValueAt_of_mem hu ut (pl l) (mem_valuationSubring_of_isIntegral₁₄ hu (pl l) (mem_place_of_valuation_sub_lt_one₃ (pl l) (e l)) (zi.mul s2))
      rwa [place_residue_unique h a1 (g _ (sub_mem z.2 (M.algebraMap_mem (algebraMap k _ a'))) ((zi.mul s2).sub (isIntegral_polynomial_algebraMap_const hu a')) a2)]
    rw [hasValueAt₃, map_zero, sub_zero, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l), mul_right_comm]
    exact valuation_mul_lt_one_of_mem₄ (mem_valuationSubring_of_isIntegral₁₄ hu (pl l) (mem_place_of_valuation_sub_lt_one₃ (pl l) (e l)) ((IsIntegral.prod f fun i _ => f2 i).mul s2)) (f4 l g)
  have q := b.traceDual.traceDual_repr_apply (z * (t • b.traceDual i)⁻¹) i
  rw [b.traceDual_traceDual, Algebra.traceForm_apply] at q
  rw [← q, show b.repr (z * (t • b.traceDual i)⁻¹) i = _ from b₀.localizationLocalization_repr_algebraMap k⟮u⟯ _ M ⟨z * (t • b.traceDual i)⁻¹, ii.1 ((congrArg _ (mul_assoc _ s _)).mpr (zi.mul s3))⟩ i] at this
  have := place_residue_unique h (d := 0) this (by
    rw [map_zero, sub_zero, mul_comm]
    exact valuation_mul_lt_one_of_mem₄ (mem_valuationSubring_of_isIntegral₁₄ hu h (mem_place_of_valuation_sub_lt_one₃ h E) (isIntegral_algebraMap.map (IsScalarTower.toAlgHom k[X] k⟮u⟯ F))) E)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
  obtain rfl := this.resolve_left fun q => q (Finset.mem_univ j) fun a m _ => w2 a m
  simp [hasValueAt₃, f3, s4] at a1
omit [IsAlgClosed k] in
theorem exists_uniformizer_mem_of_rgE {L : IntermediateField k F} (uL : u ∈ L) (fd : FiniteDimensional k⟮(⟨u, uL⟩ : L)⟯ L) (h : IsPlaceTrivialOnConstants k V) (E : hasValueAt₃ V u c) : ∃ s ∈ L, V.valuation s < 1 ∧ ∀ a ∈ L, V.valuation a < 1 → V.valuation a ≤ V.valuation s := by
  obtain ⟨-, ⟨S, s1, s2⟩, -⟩ := exists_finite_span_and_integral_generator_mem hu ut uL fd
  have := Module.Finite.span_finset k[X] S
  let N : Submodule k[X] (Submodule.span k[X] (S : Set F)) := ⟨⟨⟨{a | a.1 ∈ L ∧ V.valuation a.1 < 1}, fun a b => ⟨add_mem a.1 b.1, V.valuation.map_add_lt a.2 b.2⟩⟩, zero_mem _, by simp⟩, fun q a o => by
    rw [Set.mem_ofPred_eq, Submodule.coe_smul, Algebra.smul_def, hu]
    exact ⟨mul_mem (aeval_mem_intermediateField uL q) o.1, valuation_mul_lt_one_of_mem₄ (place_aeval_mem h (mem_place_of_valuation_sub_lt_one₃ h E) q) o.2⟩⟩
  obtain ⟨T, e⟩ := IsNoetherian.noetherian N
  obtain ⟨s, m, l⟩ := Set.exists_max_image _ (fun a : Submodule.span k[X] (S : Set F) => V.valuation a.1) (T.finite_toSet.insert 0) (Set.insert_nonempty ..)
  have m : s ∈ N := m.elim (· ▸ zero_mem _) fun m => e.le (Submodule.subset_span m)
  refine ⟨s, m.1, m.2, fun a aL o => ?_⟩
  obtain ⟨t, t1, t2, t3, t4⟩ := exists_integral_unit_denominator₃ hu ut h E uL aL ((V.valuation_le_one_iff _).1 o.le)
  have : V.valuation (t * a) ≤ _ := Submodule.span_induction (p := fun a _ => V.valuation a.1 ≤ V.valuation s.1) (fun a m => l a (.inr m)) (by simp) (fun _ _ _ _ => V.valuation.map_add_le) (fun q a _ o => by
    rw [Submodule.coe_smul, Algebra.smul_def, hu, map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (place_aeval_mem h (mem_place_of_valuation_sub_lt_one₃ h E) q))).trans o) (e.ge (show ⟨_, (s2 _ (mul_mem t1 aL) t3).1⟩ ∈ N from ⟨mul_mem t1 aL, by simpa [t4] using o⟩))
  simpa [t4] using this
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
