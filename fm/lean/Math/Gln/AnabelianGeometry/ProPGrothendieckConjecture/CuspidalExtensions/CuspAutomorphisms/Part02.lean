import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspAutomorphisms.ActionOnTuples

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g n j : ℕ} {F G : Type} [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G] [Pf F]
  {S : ProPSurfaceGroup p g n F} {χ : G →* ℤ_[p]ˣ} {ac : G →* MulAut F} {N : Subgroup G}

theorem isClosed_subgroupOrCuspTuples (U : Subgroup F) (hU : IsOpen (U : Set F)) : IsClosed (SubgroupOrCuspTuples S U j) := by
  have e : SubgroupOrCuspTuples S U j = (⋂ a, (fun t => t a) ⁻¹' U) ∪ ⋃ i, Set.range fun z : F × (Fin j → Multiplicative ℤ_[p]) => fun a => z.1 * S.c i (z.2 a) * z.1⁻¹ := by
    ext t
    simp only [SubgroupOrCuspTuples, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iInter, Set.mem_iUnion, Set.mem_range, Set.mem_preimage, SetLike.mem_coe]
    refine or_congr_right (exists_congr fun i => ⟨fun ⟨y, h⟩ => ?_, fun ⟨z, h⟩ => ⟨z.1, fun a => ⟨z.2 a, (congrFun h a).symm⟩⟩⟩)
    choose s hs using h
    exact ⟨(y, s), (funext hs).symm⟩
  rw [e]
  have : CompactSpace (Multiplicative ℤ_[p]) := inferInstanceAs (CompactSpace ℤ_[p])
  exact (isClosed_iInter fun a => (U.isClosed_of_isOpen hU).preimage (continuous_apply a)).union
    (isClosed_iUnion_of_finite fun i => (isCompact_range (by fun_prop)).isClosed)

theorem profinite_of_isClosed_subgroup [Pf G] (H : Subgroup G) (h : IsClosed (H : Set G)) : Pf H := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 h.isCompact
  exact {}

variable (hF : IsCompactMarkedAutGroup S χ ac N)
include hF
theorem comp_mem_subgroupOrCuspTuples (U : Subgroup F) (hU : ∀ x, U.map (ac x).toMonoidHom = U) (x : G) (t : Fin j → F) (h : t ∈ SubgroupOrCuspTuples S U j) : ac x ∘ t ∈ SubgroupOrCuspTuples S U j := by
  rcases h with h | ⟨i, y, h⟩
  · exact Or.inl fun a => hU x ▸ Subgroup.mem_map_of_mem (ac x).toMonoidHom (h a)
  · obtain ⟨i', z, hz⟩ := action_cusp_eq_conj_cusp hF x i
    refine Or.inr ⟨i', ac x y * z, fun a => ?_⟩
    obtain ⟨s, hs⟩ := h a
    refine ⟨ofAdd (χ x * toAdd s), ?_⟩
    have := hz (toAdd s)
    rw [ofAdd_toAdd] at this
    simp only [Function.comp, hs, map_mul, map_inv, this]
    group

omit [Pf F] in
theorem Ok_action_iff_Ok_conj {R : Type} [Zero R] (Z : Set (Fin j → F)) (φ : (Fin j → F) → R) :
    IsInvariantVanishingOn (fun x : N => (ac x.1 ∘ ·)) Z φ ↔ IsInvariantVanishingOn (fun x : F => (MulAut.conj x ∘ ·)) Z φ := by
  refine and_congr_left' ⟨fun h y t => ?_, fun h x t => ?_⟩
  · obtain ⟨x, hx, e⟩ := exists_mem_action_eq_conj hF y
    simpa only [e] using h ⟨x, hx⟩ t
  · obtain ⟨y, e⟩ := action_eq_conj_of_mem hF x.2
    simpa only [e] using h y t

omit [Pf F] in
theorem isMeasureOnAdaptedFunctions_of_conj (Z : Set (Fin j → F)) {m : TestFunctionFunctional p (Fin j → F)} (h : IsMeasureOnAdaptedFunctions (fun x : F => (MulAut.conj x ∘ ·)) Z m) : IsMeasureOnAdaptedFunctions (fun x : N => (ac x.1 ∘ ·)) Z m := by
  simpa only [IsMeasureOnAdaptedFunctions, Ok_action_iff_Ok_conj hF] using h

omit [Pf F] in
theorem hi_u [Pf G] [IsTopologicalGroup F] (V : OpenSubgroup F) :
    ∃ U ≤ V.toSubgroup, IsOpen (U : Set F) ∧ U.Normal ∧ ∀ x, U.map (ac x).toMonoidHom = U := by
  let U : Subgroup F := ⨅ x, V.toSubgroup.comap (ac x).toMonoidHom
  have hU : ∀ f, f ∈ U ↔ ∀ x, ac x f ∈ V := fun f => Subgroup.mem_iInf
  have h1 : ∀ x f, f ∈ U → ac x f ∈ U := fun x f h => (hU _).2 fun y => by simpa using (hU f).1 h (y * x)
  refine ⟨U, fun f h => by simpa using (hU f).1 h 1, ?_, ⟨fun f h y => ?_⟩, fun x => le_antisymm ?_ fun f h => ⟨ac x⁻¹ f, h1 _ _ h, by simp⟩⟩
  · rw [← isClosed_compl_iff]
    convert isClosedMap_snd_of_compactSpace _ (V.isOpen.preimage hF.2.1).isClosed_compl using 1
    ext f
    simp [hU]
  · obtain ⟨x, -, e⟩ := exists_mem_action_eq_conj hF y
    simpa [e] using h1 x f h
  · rintro _ ⟨f, h, rfl⟩
    exact h1 x f h

theorem hi_k [Pf G] (hL : LF) (hW : ProfiniteActionLemma1) (hC : HyperbolicSurfaceCuspLemma) (hK : SurfaceGroupBasicProperties) (hg : 2 < 2 * g + n) {o o' : F → TestFunctionFunctional p (Fin (j + 1) → F)} (ho : Zce o) {x : G}
    (hx : ¬ IsOfFinOrder (χ x)) (h : IsScaledTransportOf (ac x) (χ x) o o') (a : vanishesOnCuspGroups S (o - o')) : IsCoboundaryOnCusps S o := by
  have hN := le_character_ker_of_hyperbolic hF hC hK hg
  have mul : ∀ x y, (∃ o', IsScaledTransportOf (ac x) (χ x) o o' ∧ vanishesOnCuspGroups S (o - o')) → (∃ o', IsScaledTransportOf (ac y) (χ y) o o' ∧ vanishesOnCuspGroups S (o - o')) →
      ∃ o', IsScaledTransportOf (ac (x * y)) (χ (x * y)) o o' ∧ vanishesOnCuspGroups S (o - o') := by
    rintro x y ⟨q, q1, q2⟩ ⟨r, r1, r2⟩
    obtain ⟨s, hs⟩ := exists_Mv_of_continuous (ac x) (continuous_action_apply₂ hF x) (χ x) r
    refine ⟨s, by rw [map_mul, map_mul]; exact Mv_trans₂ (continuous_action_apply₂ hF x) r1 hs, ?_⟩
    have := vanishesOnCuspGroups_sub q2 (vanishesOnCuspGroups_of_Mv hF (isScaledTransportOf_sub hs q1) (by simpa using vanishesOnCuspGroups_sub (vanishesOnCuspGroups_sub r2 r2) r2))
    simpa using this
  have inn : ∀ y ∈ N, ∃ o', IsScaledTransportOf (ac y) (χ y) o o' ∧ vanishesOnCuspGroups S (o - o') := fun y hy => by
    obtain ⟨s, hs⟩ := exists_Mv_of_continuous (ac y) (continuous_action_apply₂ hF y) (χ y) o
    obtain ⟨z, e⟩ := action_eq_conj_of_mem hF hy
    have := vanishesOnCuspGroups_of_Bc (S := S) (Bc_sub_of_Mv_conj ho z (by rwa [e, show χ y = 1 from hN hy] at hs))
    exact ⟨s, hs, by simpa using vanishesOnCuspGroups_sub (vanishesOnCuspGroups_sub this this) this⟩
  have pw : ∀ k, ∃ o', IsScaledTransportOf (ac (x ^ k)) (χ (x ^ k)) o o' ∧ vanishesOnCuspGroups S (o - o') := fun k => by
    induction k with
    | zero => exact inn _ (by simp)
    | succ k ih => rw [pow_succ]; exact mul _ _ ih ⟨o', h, a⟩
  obtain ⟨k, hk, H⟩ := exists_pow_eq_cuspStabilizer_mul hF hN x
  intro i l φ e
  obtain ⟨y, hy, z, hz, e'⟩ := H i
  obtain ⟨q, q1, q2⟩ := mul _ _ (pw k) (inn _ (inv_mem hz))
  rw [← e', mul_inv_cancel_right] at q1
  have := profinite_of_isClosed_subgroup _ (isClosed_cuspStabilizer hF i)
  let _ := tupleMulAction (ac.comp (cuspStabilizer (S.c i) χ ac).subtype) (j + 1)
  have := continuousSMul_tuples_of_continuous_action (j := j + 1) (ac.comp (cuspStabilizer (S.c i) χ ac).subtype) (hF.2.1.comp (f := fun z : cuspStabilizer (S.c i) χ ac × F => (z.1.1, z.2)) (by fun_prop))
  have := hF.2.2.2.1
  refine functional_eq_zero_of_sub_const (ho.2 _) φ (hW p _ _ (χ.comp (cuspStabilizer (S.c i) χ ac).subtype) (N.subgroupOf _) {1} j ⟨y, hy⟩ _ (hF.1.comp continuous_subtype_val) inferInstance
    (hF.2.2.2.2.1.preimage continuous_subtype_val) (fun b hb => hN hb) isClosed_singleton (by rintro b _ rfl; funext a; exact map_one (ac b.1))
    (fun b t ht hb => isOfFinOrder_character_of_fixed_tuple hF hL hg b.1 t ht hb) (fun f => hx ?_) ⟨fun k φ ψ _ _ => (ho.1.1 _).1 k φ ψ, fun k k' θ φ ψ _ => (ho.1.1 _).2 k k' θ φ ψ⟩
    (fun k φ ψ f1 f2 => ?_) l _ ⟨(invariant_cuspStabilizer_iff hF hC hg hN i _).2 fun t => ?_, by rintro _ rfl; exact sub_self (φ 1)⟩)
  · have : χ y = χ x ^ k := by rw [← map_pow, ← e', map_mul, show χ z = 1 from hN hz, mul_one]
    exact (show IsOfFinOrder (χ x ^ k) from this ▸ f).of_pow hk.ne'
  · have f3 := (invariant_cuspStabilizer_iff hF hC hg hN i φ).1 f1.1
    rw [← key_eq_of_isScaledPullback_conj_invariant hF ho hy q1 φ ψ f3 f2]
    exact sub_eq_zero.1 (Kc_of_vanishesOnCuspGroups q2 i k φ f3)
  · exact congrArg (· - φ 1) (e t)
end

theorem HI_of : LF → ObstructionMeasureOnOrbits → ProfiniteActionLemma1 → HyperbolicSurfaceCuspLemma → SurfaceGroupBasicProperties → FixedClassVanishing := by
  intro hL hO hW hC hK p _ g n F _ _ _ S j G _ _ _ χ ac N x o o' hg hF hx ho h hb
  have hk := hi_k hF hL hW hC hK hg ho hx h (vanishesOnCuspGroups_of_Bc hb)
  obtain ⟨μ, h1, h2⟩ := hO p g n F S j hg
  refine h2 o ho hk fun V => ?_
  obtain ⟨U, u1, u2, u3, u4⟩ := hi_u hF V
  refine ⟨U, u1, u2, u3, fun k φ e => ?_⟩
  let _ := tupleMulAction ac (j + 1)
  have := continuousSMul_tuples_of_continuous_action (j := j + 1) ac hF.2.1
  refine hW p G _ χ N (SubgroupOrCuspTuples S U _) j x _ hF.1 hF.2.2.2.1 hF.2.2.2.2.1 (le_character_ker_of_hyperbolic hF hC hK hg) (isClosed_subgroupOrCuspTuples U u2) (comp_mem_subgroupOrCuspTuples hF U u4)
    (fun b t ht hb => isOfFinOrder_character_of_fixed_tuple hF hL hg b t (by rintro rfl; exact ht (Or.inl fun _ => one_mem U)) hb) hx
    (isMeasureOnAdaptedFunctions_of_conj hF _ ((h1 U u2 u3).1 o ho hk)) (fun k φ ψ f1 f2 => ?_) k φ ((Ok_action_iff_Ok_conj hF _ _).2 e)
  obtain ⟨⟨l, z, ξ, a1, a2⟩, a3⟩ := (h1 U u2 u3).2 k φ ((Ok_action_iff_Ok_conj hF _ _).1 f1)
  rw [← a3 _ _ o o' ψ (continuous_action_apply₂ hF x) (hF.2.2.1 x) (u4 x) ho hk h f2, a2, a2, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  exact Bc_sum_eq_zero_of_cycle hb z ξ a1
end ProPGrothendieck.CuspidalExtension
