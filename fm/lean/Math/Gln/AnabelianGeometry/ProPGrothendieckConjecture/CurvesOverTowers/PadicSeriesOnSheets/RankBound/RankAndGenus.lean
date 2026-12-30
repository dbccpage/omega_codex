import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Forms.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise Classical
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] {D : FunctionFieldAdelesRiemannRoch.Dv k F}
theorem dim_riemannRochSpace_single_le_dim_zero (g : 1 ≤ gen k F) (P : Place k F) : dm k (LL (0 + Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv k F)) ≤ dm k (LL (0 : FunctionFieldAdelesRiemannRoch.Dv k F)) := by
  by_contra! l
  have := riemannRochSpace_finiteDimensional (0 : FunctionFieldAdelesRiemannRoch.Dv k F)
  obtain ⟨f, m, n⟩ := SetLike.not_le_iff_exists.1 fun a => l.not_ge (Submodule.finrank_mono (s := RiemannRochSubspace₄ _) (t := RiemannRochSubspace₄ _) a)
  rw [mem_riemannRochSpace_iff₆] at m n
  push Not at n
  obtain ⟨f0, R, r⟩ := n
  have m := m.resolve_left f0
  have o : ord P f = -1 := by have := m R; have := m P; by_cases e : P = R <;> simp [Finsupp.single_apply, e] at * <;> omega
  have st (n : ℕ) : n + 1 ≤ dm k (LL (Finsupp.single P n : FunctionFieldAdelesRiemannRoch.Dv k F)) := by
    induction n with
    | zero => simp [dim_riemannRoch_zero]
    | succ n ih =>
      have := riemannRochSpace_finiteDimensional (Finsupp.single P ((n + 1 : ℕ) : ℤ) : FunctionFieldAdelesRiemannRoch.Dv k F)
      rw [dim_eq_finrank_riemannRochSpace] at ih ⊢
      refine Nat.succ_le_of_lt (ih.trans_lt (Submodule.finrank_lt_finrank_of_lt (SetLike.lt_iff_le_and_exists.2 ⟨riemannRochSpace_mono₁₁ (Finsupp.single_mono (by omega)), f ^ (n + 1), (mem_riemannRochSpace_iff₆ _ _).2 (.inr fun V => ?_), fun a => ?_⟩)))
      · have := m V
        by_cases e : P = V
        · subst e; simp [ord_pow, o]
        · simp only [zero_add, Finsupp.single_apply, e, if_false, neg_zero, ord_pow] at this ⊢; positivity
      · simpa [ord_pow, o] using ((mem_riemannRochSpace_iff₆ _ _).1 a).resolve_left (pow_ne_zero _ f0) P
  have := (riemann_roch_of_large_deg (D := Finsupp.single P (2 * gen k F : ℕ)) (by rw [deg_single]; omega)).2
  have := st (2 * gen k F)
  rw [deg_single] at *
  omega
theorem exists_form_no_base_point_and_ratio (h : deg D < -2 ∨ D = 0 ∧ 2 ≤ gen k F) : (∀ P, ∃ f : F, f ≠ 0 ∧ (∀ R, D R ≤ formOrder₂ R f) ∧ formOrder₂ P f = D P) ∧ ∃ u f : F, Transcendental k u ∧ f ≠ 0 ∧ (∀ R, D R ≤ formOrder₂ R f) ∧ ∀ R, D R ≤ formOrder₂ R (u * f) := by
  have e P : deg (D + Finsupp.single P 1) = deg D + 1 := by rw [deg_add, deg_single]
  have le P R : D R ≤ (D + Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv k F) R := (le_add_of_nonneg_right (by simp) : D ≤ D + Finsupp.single P 1) R
  have j P : ∃ f : F, f ≠ 0 ∧ (∀ R, D R ≤ formOrder₂ R f) ∧ formOrder₂ P f = D P := by
    have a := riemann_roch₂ D
    have b := riemann_roch₂ (D + Finsupp.single P 1)
    have c : dm k (LL (D + Finsupp.single P 1)) ≤ dm k (LL D) := h.elim (fun h => (dim_riemannRoch_eq_zero_of_deg_neg (by have := e P; omega)).trans_le (Nat.zero_le _)) fun h => h.1 ▸ dim_riemannRochSpace_single_le_dim_zero (by omega) P
    rw [dm_WW_eq_finrank_WS] at a b
    have := finiteDimensional_WS (D + Finsupp.single P 1)
    obtain ⟨ω, m, n⟩ := SetLike.not_le_iff_exists.1 fun l : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (D + Finsupp.single P 1) => by
      have := Submodule.finrank_mono l
      have := e P
      omega
    rw [mem_formSubspaceOfDivisor_iff] at m n
    push Not at n
    obtain ⟨o, R, r⟩ := n
    have m := m.resolve_left o
    refine ⟨ω, o, m, ?_⟩
    have := m R
    rw [Finsupp.add_apply, Finsupp.single_apply] at r
    split_ifs at r with c
    · subst c; omega
    · omega
  obtain ⟨P⟩ := exists_place (k := k) (F := F)
  obtain ⟨f, f0, a, b⟩ := j P
  obtain ⟨w, m, w0⟩ := (Submodule.ne_bot_iff (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (D + Finsupp.single P 1))).1 fun o => by
    have c := riemann_roch₂ (D + Finsupp.single P 1)
    have d := dim_riemannRoch_mono (le P)
    rw [dm_WW_eq_finrank_WS, o, finrank_bot, e] at c
    rcases h with h | ⟨rfl, h⟩
    · omega
    · rw [dim_riemannRoch_zero] at d; rw [deg_zero] at c; omega
  have m := ((mem_formSubspaceOfDivisor_iff _ _).1 m).resolve_left w0
  refine ⟨j, w / f, f, fun t => ?_, f0, a, fun R => by rw [div_mul_cancel₀ _ f0]; exact (le P R).trans (m R)⟩
  obtain ⟨c, q⟩ := const_of_algebraic t
  have := ordw_mul_eq_ord_add_ordw P (div_ne_zero w0 f0) f0
  have := m P
  rw [div_mul_cancel₀ _ f0, q, ord_const] at *
  simp at this
  omega
end
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {g : ℕ}
theorem exists_zero_places_injective_ev_of_le_genus (p2 : p ≠ 2) (gn : IsFunctionFieldOfGenus (Qb p) M g) (S : Finset (Place (Qb p) M)) (h : 3 ≤ S.card ∨ S = ∅ ∧ 2 ≤ g) : ∃ u ∈ M, Transcendental (Qb p) u ∧ ∀ (Q : Type) [Group Q] [TopologicalSpace Q] (A : HyperbolicCurves.Cu X Q), A.J = X.PointwiseFixingSubgroup M →
    (∀ (b : Place (Qb p) M) (V : X.ValuationRings), V.comap (algebraMap M _) = b.1 → (b ∈ S ↔ A.IsCuspPlace V)) → (∀ W ∈ X.PP A.t A.Bᶜ, ∃ H, A.Lw ⊤ H ∧ X.ev W H ≠ 0) ∧ (∃ H ≠ 0, A.Lw ⊤ H ∧ A.Lw ⊤ (u * H)) ∧
    ∀ ω P, A.Lw ⊤ ω → (∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → V ∉ X.PP A.t A.Bᶜ → ∀ H, A.Lw ⊤ H → V.valuation H ≤ V.valuation ω) → HasSimpleSeparatedZeros A.t A.B A.J ω P → ∀ r, r + 2 ≤ 2 * g + S.card →
      ∃ W : Fin r → X.ValuationRings, (∀ i, W i ∈ X.PP A.t A.Bᶜ ∧ X.ev (W i) ω = 0) ∧ Function.Injective fun i => X.ev (W i) A.t := by
  have := isAlgebraic_of_gn gn
  have := isGalois_of_isAlgebraic_ambient (L := M)
  have : IsAlgClosure M X.Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨_, _, _, rfl⟩ := gn
  let D : FunctionFieldAdelesRiemannRoch.Dv (Qb p) M := -∑ k ∈ S, Finsupp.single k 1
  have dD : deg D = -S.card := by rw [deg_neg, deg_sum_single_one_eq_card S fun R => R]
  obtain ⟨jp, u, w, u1, w0, w1, w2⟩ := exists_form_no_base_point_and_ratio (D := D) (h.imp (by omega) fun h => ⟨by simp [D, h.1], h.2⟩)
  refine ⟨u, u.2, fun a => u1 ((isAlgebraic_algHom_iff M.val Subtype.val_injective).1 a), fun Q _ _ A eJ hS => ?_⟩
  have ht := A.mp.rc.1
  have hL f : f ∈ A.LayerFunctionSet ⊤ ↔ f ∈ M := ⟨fun m => by
    obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) f).2 fun s => m (fixingAutInclusion M s) ⟨eJ.ge ((fixingAutInclusion_range M).le ⟨s, rfl⟩), trivial⟩
    exact y.2, fun m s o => mem_Fx_iff_forall_apply_eq.1 (eJ.le o.1) f m⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : M, τ.1 = A.t := ⟨⟨A.t, (hL _).1 fun s m => mem_Fx_iff_forall_apply_eq.1 (A.mp.ft m.1) _ rfl⟩, rfl⟩
  have ht' : Transcendental (Qb p) τ.1 := hτ ▸ ht
  have hd : dx (Qb p) M τ ≠ 0 := fun e => (exists_const_of_dx_eq_zero e).elim fun a e => ht' (e ▸ isAlgebraic_algebraMap a)
  have q {f : M} (o : f ≠ 0) (R : Place (Qb p) M) : formOrder₂ R f = ord R (f / dx (Qb p) M τ) + formOrder₂ R (dx (Qb p) M τ) := by rw [← ordw_mul_eq_ord_add_ordw R (div_ne_zero o hd) hd, div_mul_cancel₀ _ hd]
  replace jp P : ∃ f : M, f ≠ 0 ∧ (∀ R, D R ≤ ord R f + formOrder₂ R (dx (Qb p) M τ)) ∧ ord P f + formOrder₂ P (dx (Qb p) M τ) = D P :=
    (jp P).elim fun f h => ⟨_, div_ne_zero h.1 hd, fun R => q h.1 R ▸ h.2.1 R, q h.1 P ▸ h.2.2⟩
  have := exists_place (k := Qb p) (F := M)
  choose! pl hpl using fun W : X.ValuationRings => (pl_iff_exists_place_comap_eq₂ (L := M) W).1
  have cj : ∀ {W W' : X.ValuationRings}, IsPlaceTrivialOnConstants ℚ_[p] W → IsPlaceTrivialOnConstants ℚ_[p] W' → (pl W = pl W' ↔ ∃ s ∈ A.J, s • W = W') := fun v v' => by
    refine (eq_comm.trans Subtype.ext_iff).trans ?_
    rw [← hpl _ v, ← hpl _ v', comap_eq_comap_iff_exists_smul_eq, eJ]
  have hD : ∀ {W}, IsPlaceTrivialOnConstants ℚ_[p] W → D (pl W) = if A.IsCuspPlace W then -1 else 0 := fun {W} v => by
    simp only [D, Finsupp.neg_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq', hS _ _ (hpl _ v)]
    split_ifs <;> rfl
  have ur : ∀ W ∈ X.PP A.t A.Bᶜ, D (pl W) = 0 ∧ formOrder₂ (pl W) (dx (Qb p) M τ) = 0 := fun W w =>
    ⟨(hD w.1).trans (if_neg fun ⟨_, s, a, b, c⟩ => c (A.mp.ur _ w s a b)), basePoints_aux (hpl _ w.1) p2 (by rw [hτ, ← eJ]; exact A.mp.rc) (by rw [hτ]; exact w)⟩
  have lw : ∀ {f : M}, f ≠ 0 → (∀ R, D R ≤ ord R f + formOrder₂ R (dx (Qb p) M τ)) → A.Lw ⊤ f := fun {f} f0 m => by
    refine ⟨(hL _).2 f.2, fun W => (i4_mem (hpl _ W.2.1) f).2 (by have := m (pl W); have := ur W W.2; omega), fun W w w' k => ?_⟩
    have v := pl_of_pm_homomorphismSpace k
    obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one (hpl _ v) ht' (hτ ▸ k)
    have a := m (pl W)
    rw [← IntermediateField.coe_mul, i4_mem (hpl _ v), i4_lt (hpl _ v), ord_mul _ u0 f0, or_iff_not_imp_left]
    rw [hD v] at a
    refine ⟨by split_ifs at a <;> omega, fun c => .inr ?_⟩
    rw [if_neg c] at a
    omega
  have u0 : u * w ≠ 0 := mul_ne_zero (fun z => u1 (z ▸ isAlgebraic_zero)) w0
  refine ⟨fun W w => ?_, ⟨(w / dx (Qb p) M τ : M), by simp [w0, hd], lw (div_ne_zero w0 hd) fun R => q w0 R ▸ w1 R, ?_⟩, fun ω P l mx z r le => ?_⟩
  · have := ur W w
    obtain ⟨f, f0, h1, h2⟩ := jp (pl W)
    refine ⟨f, lw f0 h1, fun e => ?_⟩
    rw [ev_eq_zero_iff_valuation_lt_one w.1 ((i4_mem (hpl _ w.1) _).2 (by omega)), i4_lt (hpl _ w.1)] at e
    exact e.elim f0 (by omega)
  · rw [← IntermediateField.coe_mul, ← mul_div_assoc]
    exact lw (div_ne_zero u0 hd) fun R => q u0 R ▸ w2 R
  obtain ⟨ω, rfl⟩ : ∃ z : M, z.1 = ω := ⟨⟨ω, (hL _).1 l.1⟩, rfl⟩
  have w0 : ω ≠ 0 := by
    rintro rfl
    obtain ⟨b, hb⟩ := A.mp.ne
    obtain ⟨V, v⟩ := (((ev_holds₂ p X p2).2 _ ht).2.1 b).1
    obtain ⟨f, f0, h1, -⟩ := jp (pl V)
    simpa [f0] using mx V v.1 (fun o => o.2.2 ((show X.ev V A.t = b from v.2.2).symm ▸ hb)) f (lw f0 h1)
  let T := (FunctionFieldAdelesRiemannRoch.dv (Qb p) ω).support.filter fun R => ∃ W ∈ X.PP A.t A.Bᶜ, X.ev W ω = 0 ∧ pl W = R
  have c := deg_mono (D := dw (Qb p) (ω * dx (Qb p) M τ)) (E := D + ∑ R ∈ T, Finsupp.single R 1) fun R => by
    obtain ⟨W, e⟩ := (CurveSurfaceGroup.inertia_image_finite_pGroup_holds p (Qb p) M X.Ω X.ζ R X.ep).1
    have v := (pl_iff_exists_place_comap_eq₂ (L := M) W).2 ⟨R, e⟩
    obtain rfl : pl W = R := Subtype.ext ((hpl _ v).symm.trans e)
    simp only [form_divisor_apply_eq_formOrder, ordw_mul_eq_ord_add_ordw _ w0 hd, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases w : W ∈ X.PP A.t A.Bᶜ
    · have := ur W w
      by_cases o : ord (pl W) ω ≤ 0
      · split_ifs <;> omega
      have e := (ev_eq_zero_iff_valuation_lt_one v (l.2.1 ⟨W, w⟩)).2 ((i4_lt (hpl _ v) ω).2 (.inr (by omega)))
      obtain ⟨u, u0, u1, -, u2⟩ := i4_fin (hpl _ v) ht' v (hτ ▸ w.2.1)
      have := (i4_le (hpl _ v) u1 w0).1 (by rw [u0, hτ, (z W w e).2.1])
      rw [if_pos (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 (show ord (pl W) ω ≠ 0 by omega), W, w, e, rfl⟩)]
      omega
    obtain ⟨f, f0, h1, h2⟩ := jp (pl W)
    have := (i4_le (hpl _ v) f0 w0).1 (mx W v w f (lw f0 h1))
    split_ifs <;> omega
  rw [deg_form_divisor_eq_two_genus_sub_two (mul_ne_zero w0 hd), deg_add, dD, deg_sum_single_one_eq_card T fun R => R] at c
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := T) (by rw [Fintype.card_fin, Fintype.card_coe]; omega)
  choose W w1 w2 w3 using fun i => (Finset.mem_filter.1 (f i).2).2
  refine ⟨W, fun i => ⟨w1 i, w2 i⟩, fun i j e => f.injective (Subtype.ext ?_)⟩
  rw [← w3, ← w3, cj (w1 i).1 (w1 j).1]
  exact (z _ (w1 i) (w2 i)).2.2 _ ⟨(w1 j).1, (w1 j).2.1, e.symm⟩ (w2 j)
def oneCuspCurve (A : CurveWithCusps X) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) : CurveWithCusps X := ⟨A.J, {W | ∃ s ∈ A.J, s • V = W}, A.lv, by
  rintro _ ⟨s, m, rfl⟩
  exact ⟨Pl_smul_valuationSubring v s, fun u a => ⟨_, mul_mem a m, mul_smul _ _ _⟩⟩, {V}, Set.finite_singleton V, by
  rintro _ ⟨s, m, rfl⟩
  exact ⟨_, inv_mem m, inv_smul_smul s V⟩⟩
theorem exists_ncard_homs_zmod_two_eq_two_pow {A A₁ : CurveWithCusps X} (p2 : p ≠ 2) (gn : IsFunctionFieldOfGenus (Qb p) M g) (j : A.J = X.PointwiseFixingSubgroup M) {S} (hS : IsCuspSet M A S) (ne : S.Nonempty) (le : A.IsCoveringWithSameCusps A₁) :
    ∃ c, c + 2 * A₁.J.relIndex A.J = A₁.J.relIndex A.J * (2 * g + S.card) + 1 ∧ {l : X.Au → ZMod (2 ^ 1) | A₁.IsHomExtendedByZero (pure 0) l}.ncard = 2 ^ c := by
  have := isAlgebraic_of_gn gn
  obtain ⟨n, hn⟩ : ∃ n, 2 * g + S.card = n + 1 := Nat.exists_eq_succ_of_ne_zero (by have := ne.card_pos; omega)
  obtain ⟨c, a, b⟩ := exists_ncard_zmod_hom_level_eq_pow j hS (fun B le => ((CurvesOverTowers.levelsRanksParameters_holds p X p2 A).2.1 B le).2.2.2.2) gn ne hn le
  exact ⟨c, by rw [hn]; linarith, b _ (by simp)⟩
theorem exists_isCuspSet_oneCuspCurve_singleton {A : CurveWithCusps X} (gn : IsFunctionFieldOfGenus (Qb p) M g) (j : A.J = X.PointwiseFixingSubgroup M) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) : ∃ b, IsCuspSet M (oneCuspCurve A v) {b} := by
  have := isAlgebraic_of_gn gn
  obtain ⟨b, e⟩ := (pl_iff_exists_place_comap_eq₂ (L := M) V).1 v
  exact ⟨b, fun d U u => Finset.mem_singleton.trans (Subtype.ext_iff.trans (by rw [← u, ← e, comap_eq_comap_iff_exists_smul_eq, ← j]; rfl))⟩
theorem rank_add_two_le_two_mul_genus_add_card {A : CurveWithCusps X} (p2 : p ≠ 2) (hy : A.IsHyperbolic₂) {r c : ℕ} (ev : A.RankCuspCondition r c) (gn : IsFunctionFieldOfGenus (Qb p) M g) (j : A.J = X.PointwiseFixingSubgroup M) {S} (hS : IsCuspSet M A S) : r + 2 ≤ 2 * g + S.card := by
  obtain ⟨H, o, -, ⟨e, he⟩, a, ma, b, mb, n⟩ := hy 3 Nat.prime_three
  obtain ⟨A₁, le, rfl⟩ := (CurvesOverTowers.levelsRanksParameters_holds p X p2 A).1 H o
  have d3 : 3 ≤ A₁.J.relIndex A.J := he ▸ Nat.le_self_pow (fun z => n (Subgroup.relIndex_eq_one.1 (by rw [he, z, pow_zero]) (mul_mem (mul_mem (mul_mem ma mb) (inv_mem ma)) (inv_mem mb)))) 3
  have ct := ev 2 Nat.prime_two 1 A₁ le
  have := isAlgebraic_of_gn gn
  by_contra! l
  rcases S.eq_empty_or_nonempty with rfl | ne
  swap
  · obtain ⟨c', a, b⟩ := exists_ncard_homs_zmod_two_eq_two_pow p2 gn j hS ne le
    have := Nat.pow_right_injective le_rfl (ct.symm.trans b)
    nlinarith
  have c0 V : V ∉ A.C := fun m => ((pl_iff_exists_place_comap_eq₂ (L := M) V).1 (A.st V m).1).elim fun b e => by simpa using (hS b V e).2 m
  obtain ⟨t, -, ht⟩ := exists_mem_transcendental_of_gn gn
  obtain ⟨V, v, -⟩ := (((ev_holds₂ p X p2).2 t ht).2.1 0).1
  obtain ⟨M₁, g₁, gn₁, j₁⟩ := exists_intermediateField_genus_group_eq_fixing A₁
  have := isAlgebraic_of_gn gn₁
  obtain ⟨B, le', eB⟩ := (CurvesOverTowers.levelsRanksParameters_holds p X p2 (oneCuspCurve A v)).1 _ ⟨o.1, o.2.1, fun W w _ => o.2.2 W w (c0 W)⟩
  obtain ⟨b₀, s₀⟩ := exists_isCuspSet_oneCuspCurve_singleton gn j v
  obtain ⟨b₁, s₁⟩ := exists_isCuspSet_oneCuspCurve_singleton gn₁ j₁ v
  obtain ⟨S₁, s₂⟩ := exists_isCuspSet (eB.trans j₁)
  choose f hf using fun q : A.J ⧸ A₁.J.subgroupOf A.J => (pl_iff_exists_place_comap_eq₂ (L := M₁) _).1 (Pl_smul_valuationSubring v (q.out.1)⁻¹)
  have fm q : f q ∈ S₁ := (s₂ _ _ (hf q)).2 (le'.2 ▸ ⟨_, inv_mem q.out.2, rfl⟩)
  have cd : A₁.J.relIndex A.J ≤ S₁.card := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun q => (⟨f q, fm q⟩ : S₁)) fun q q' e => ?_
    obtain ⟨s, m, e⟩ := (comap_eq_comap_iff_exists_smul_eq _ _).1 ((hf q').trans ((congrArg (·.1.1) e).symm.trans (hf q).symm))
    rw [← j₁] at m
    rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq, Subgroup.mem_subgroupOf, ← mul_mem_cancel_right m]
    exact o.2.2 _ (Pl_smul_valuationSubring v (q.out.1)⁻¹) (c0 _) _ (mul_mem (q.out⁻¹ * q'.out).2 (o.1 m)) (by rw [mul_smul, e]; simp [mul_smul])
  obtain ⟨c1, a1, b1⟩ := exists_ncard_homs_zmod_two_eq_two_pow p2 gn (A := oneCuspCurve A v) j s₀ (by simp) le'
  obtain ⟨c2, a2, b2⟩ := exists_ncard_homs_zmod_two_eq_two_pow p2 gn₁ (eB.trans j₁) s₂ ⟨_, fm (1 : A.J)⟩ (curveWithCusps_le_refl B)
  obtain ⟨c3, a3, b3⟩ := exists_ncard_homs_zmod_two_eq_two_pow p2 gn₁ (A := oneCuspCurve A₁ v) j₁ s₁ (by simp) (curveWithCusps_le_refl _)
  obtain rfl := Nat.pow_right_injective le_rfl (b1.symm.trans b2)
  have := Set.ncard_le_ncard (s := {l : X.Au → ZMod (2 ^ 1) | A₁.IsHomExtendedByZero (pure 0) l}) (t := {l | (oneCuspCurve A₁ v).IsHomExtendedByZero (pure 0) l}) (fun l h => ⟨h.1, h.2.1, fun W w => (h.2.2 W w).imp fun K a => ⟨⟨a.1.1, a.1.2.1, fun U u _ => a.1.2.2 U u (le.2 ▸ c0 U)⟩, a.2⟩⟩)
    (Set.finite_of_ncard_ne_zero (b3.trans_ne (by positivity)))
  rw [ct, b3, Nat.pow_le_pow_iff_right one_lt_two] at this
  rw [Subgroup.relIndex_self] at a2 a3
  rw [eB] at a1
  change _ + 2 * A₁.J.relIndex A.J = A₁.J.relIndex A.J * _ + 1 at a1
  simp only [Finset.card_singleton, Finset.card_empty] at *
  nlinarith
end ProPGrothendieck.CurvesOverTowers
