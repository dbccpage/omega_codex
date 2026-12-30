import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.DifferenceSizes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainTheorems.Main

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PadicInt
open scoped Topology Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} {A U : CurveWithCusps X} {A' U' : CurveWithCusps X'} {R : Subgroup (X.Au × X'.Au)} {n : ℕ}
theorem fst_mem_iff_snd_mem_of_closedGraph (w : A.IsClosedIsomorphismGraph A' n R) {s s'} (m : (s, s') ∈ R) : s ∈ A.J ↔ s' ∈ A'.J :=
  ⟨fun a => ((w.1.nm _ m).2 (res_eq_one_iff_fixes_Cs.2 ((go_geo A).1 a))).2, fun a => ((w.2.1.nm _ (mem_map_prodComm_iff.2 m)).2 (res_eq_one_iff_fixes_Cs.2 ((go_geo A').1 a))).2⟩
theorem exists_closedGraph_succ_refinement (lv : LevelsRanksParameters) (sb : ClosedGraphTransport) (p2 : p ≠ 2) (w : A.IsClosedIsomorphismGraph A' n R) (l : A.IsCoveringWithSameCusps U) : ∃ A₁' R₁, A'.IsCoveringWithSameCusps A₁' ∧ U.IsClosedIsomorphismGraph A₁' (n + 1) R₁ ∧ R₁ ≤ R ∧ (HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → (s, s') ∈ R₁) ∧ ∀ g ∈ R, g.1 ∈ U.J ∨ g.2 ∈ A₁'.J → g ∈ R₁ := by
  obtain ⟨A₁', R₁, a, b, c, z⟩ := (sb p X p2 A X' A' n R w).2.2.2.1 U l
  refine ⟨A₁', R₁, a, b, c, z, fun ⟨s, s'⟩ m o => o.elim (fun o => ?_) fun o => ?_⟩
  · obtain ⟨u, d⟩ := b.1.su s o
    simpa using mul_mem (mem_map_prodComm_iff.1 ((b.2.1.k (s' * u⁻¹)).2 (((lv p X' p2 A').2.1 _ a).1.ge ((w.2.1.k _).1 (mem_map_prodComm_iff.2 (by simpa using mul_mem m (inv_mem (c d)))))))) d
  · obtain ⟨u, d⟩ := b.2.1.su s' o
    rw [mem_map_prodComm_iff] at d
    simpa using mul_mem ((b.1.k (s * u⁻¹)).2 (((lv p X p2 A).2.1 _ l).1.ge ((w.1.k _).1 (by simpa using mul_mem m (inv_mem (c d)))))) d
theorem Kil_fst_of_Kil_snd_of_mem (sb : ClosedGraphTransport) (p2 : p ≠ 2) {R₁} (w : U.IsClosedIsomorphismGraph U' n R₁) (b : ∀ g ∈ R, g.1 ∈ U.J ∨ g.2 ∈ U'.J → g ∈ R₁) (le : R₁ ≤ R) {q M k : ℕ} {o g : X.Au × X'.Au} {u : Fin k → X.Au × X'.Au} (o1 : o ∈ R) (g1 : g ∈ R) (u1 : ∀ j, u j ∈ R)
    (K : KillsFaithfulPart U' q M o.2 g.2 fun j => (u j).2) : KillsFaithfulPart U q M o.1 g.1 fun j => (u j).1 := fun h ⟨⟨a, i, c⟩, d⟩ => by
  classical
  let T : Submodule ℤ ((X.Au → RatModInt₂) × (X'.Au → RatModInt₂)) :=
    { carrier := {x | (∀ g ∈ R, x.1 g.1 = x.2 g.2) ∧ (∀ s, (∀ s', (s, s') ∉ R) → x.1 s = 0) ∧ ∀ s', (∀ s, (s, s') ∉ R) → x.2 s' = 0}
      add_mem' := fun x y => ⟨fun g m => by simp [x.1 g m, y.1 g m], fun s m => by simp [x.2.1 s m, y.2.1 s m], fun s m => by simp [x.2.2 s m, y.2.2 s m]⟩
      zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      smul_mem' := fun r _ x => ⟨fun g m => by simp [x.1 g m], fun s m => by simp [x.2.1 s m], fun s m => by simp [x.2.2 s m]⟩ }
  have z : ∀ x ∈ T, x.1 = 0 ↔ x.2 = 0 := fun x m => ⟨fun e => funext fun s' => by_contra fun v => v (m.2.2 s' fun s r => v ((m.1 _ r).symm.trans (congrFun e s))),
    fun e => funext fun s => by_contra fun v => v (m.2.1 s fun s' r => v ((m.1 _ r).trans (congrFun e s')))⟩
  have st : ∀ g ∈ R, ∀ x ∈ T, (cj RatModInt₂ g.1 x.1, cj RatModInt₂ g.2 x.2) ∈ T := fun g r x m => ⟨fun s v => m.1 _ (mul_mem (mul_mem (inv_mem r) v) r),
    fun s v => m.2.1 _ fun s' y => v (g.2 * s' * g.2⁻¹) (by convert mul_mem (mul_mem r y) (inv_mem r) using 1; ext1 <;> simp [mul_assoc]),
    fun s' v => m.2.2 _ fun s y => v (g.1 * s * g.1⁻¹) (by convert mul_mem (mul_mem r y) (inv_mem r) using 1; ext1 <;> simp [mul_assoc])⟩
  obtain ⟨h', ⟨a', m⟩, -⟩ := (sb p X p2 U X' U' n R₁ w).2.2.1 RatModInt₂ _ h a fun s v => (a.2.2 {0} rfl).elim fun H y => y.2 s (Subgroup.mem_sInf.1 v H y.1)
  have t : (h, h') ∈ T := ⟨fun s v => if y : s.1 ∈ U.J then m s (b s v (.inl y)) y else (a.2.1 _ y).trans (a'.2.1 _ fun x => y ((fst_mem_iff_snd_mem_of_closedGraph w (b s v (.inr x))).2 x)).symm,
    fun s v => a.2.1 _ fun y => (w.1.su s y).elim fun s' x => v s' (le x), fun s' v => a'.2.1 _ fun y => (w.2.1.su s' y).elim fun s x => v s (le (mem_map_prodComm_iff.1 x))⟩
  obtain ⟨x, y⟩ := aeval_and_list_prod_sub_mem_submodule T (cj RatModInt₂ o.1, cj RatModInt₂ o.2) (cj RatModInt₂ g.1, cj RatModInt₂ g.2) (fun j => (cj RatModInt₂ (u j).1, cj RatModInt₂ (u j).2)) (by
    rintro _ (rfl | rfl | ⟨j, rfl⟩)
    exacts [st _ o1, st _ g1, st _ (u1 j)]) (cyclotomic M ℤ) _ t
  exact (z _ y).2 (K h' ⟨⟨a', i, (z _ (T.nsmul_mem t (q ^ i))).1 c⟩, (z _ x).1 d⟩)
theorem largePair_key (sb : ClosedGraphTransport) (mu : SmallTowerFirstLemma) (ml : FiniteKernelProperty) (p2 : p ≠ 2) (w : A.IsClosedIsomorphismGraph A' n R) {η e e' k c} {f : X.Au → ℤ_[2]} {f' : X'.Au → ℤ_[2]} {d : Fin k → SheetWithZero 2 X} {d' : Fin k → SheetWithZero 2 X'} (eu : A.RankCuspCondition k c) (me : MatchAlongGraph A R e e') (mf : MatchAlongGraph A R f f') (se : e.Surjective)
    (he : A.IsPadicClass p e) (hf : A.IsPadicClass 2 f) (he' : A'.IsPadicClass p e') (hf' : A'.IsPadicClass 2 f') {g} (gR : g ∈ R) (i1 : IsInertiaFixingClasses A e f g.1) (i2 : IsInertiaFixingClasses A' e' f' g.2) (pv : paV A η e f d g.1) (pv' : paV A' η e' f' d' g.2)
    {i} {α : ℤ_[p] × ℤ_[2]} {β : Fin k → ℤ_[p] × ℤ_[2]} (hα : HasValuesAtZero A η e f (d i) g.1 α.1 α.2) (hβ : ∀ j, HasValuesAtZero A' η e' f' (d' j) g.2 (β j).1 (β j).2) (κ : ℕ) : ∃ j, (p : ℤ_[p]) ^ κ ∣ α.1 - (β j).1 := by
  obtain ⟨m, ⟨a, a'⟩, km⟩ := (((pv 0).and (pv' 0)).and (eventually_ge_atTop κ)).exists
  obtain ⟨γ, hγ⟩ := exists_ringHom_prod_zmod_chineseRemainder (l := 2) p2.symm 0 (m + 1) (2 ^ 0 * p ^ m * p) (by rw [pow_succ, mul_assoc])
  have M0 : 2 ^ 0 * p ^ m * p ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ hp.out.ne_zero)) hp.out.ne_zero
  have : NeZero (2 ^ 0 * p ^ m * p) := ⟨M0⟩
  obtain ⟨v, v1, v2⟩ := a (fun s => γ (e s, f s)) fun s _ t => by rw [← hγ, ← map_intCast γ t]; rfl
  obtain ⟨v', v1', v2'⟩ := a' (fun s => γ (e' s, f' s)) fun s _ t => by rw [← hγ, ← map_intCast γ t]; rfl
  have x := Hm_pair_congruence_class he hf γ hγ
  have x' := Hm_pair_congruence_class he' hf' γ hγ
  have mt : ∀ s ∈ R, s.1 ∈ A.J → γ (e s.1, f s.1) = γ (e' s.2, f' s.2) := fun s a b => by rw [me s a b, mf s a b]
  have su : ∀ t, ∃ s ∈ R, s.1 ∈ A.J ∧ s.2 ∈ A'.J ∧ γ (e s.1, f s.1) = t ∧ γ (e' s.2, f' s.2) = t := fun t => by
    obtain ⟨z, rfl⟩ := ZMod.natCast_zmod_surjective t
    obtain ⟨s, a, b⟩ : ∃ s ∈ A.J, e s = z := by
      obtain ⟨s, b⟩ := se z
      by_cases a : s ∈ A.J
      exacts [⟨s, a, b⟩, ⟨1, one_mem _, (Hz_apply_eq_zero_of_mem_K he (one_mem _)).trans ((he.2.1 s a).symm.trans b)⟩]
    replace b : γ (e s, f s) = z := ((hγ _ _ z z).2 ⟨by simp [b], by simp⟩).trans (map_natCast γ z)
    obtain ⟨s', r⟩ := w.1.su s a
    exact ⟨_, r, a, (fst_mem_iff_snd_mem_of_closedGraph w r).1 a, b, (mt _ r a).symm.trans b⟩
  obtain ⟨K, k1, k2⟩ := x.2.2 {0} rfl
  have x1 : γ (e 1, f 1) = 0 := k2 1 (one_mem _)
  let K₀ : Subgroup X.Au :=
    { carrier := {s | s ∈ A.J ∧ γ (e s, f s) = 0}
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, (x.1 _ a.1 _ b.1).trans (by simp only [a.2, b.2, add_zero])⟩
      one_mem' := ⟨one_mem _, x1⟩
      inv_mem' := fun a => ⟨inv_mem a.1, by simpa only [a.2, add_zero, inv_mul_cancel, x1] using (x.1 _ (inv_mem a.1) _ a.1).symm⟩ }
  obtain ⟨U, u1, u2⟩ := (levelsRanksParameters_holds p X p2 A).1 K₀ (l1_up k1 (fun s a => ⟨k1.1 a, k2 s a⟩) fun s a => a.1)
  replace u2 : ∀ s, s ∈ U.J ↔ s ∈ A.J ∧ γ (e s, f s) = 0 := fun s => u2 ▸ Iff.rfl
  obtain ⟨U', R₁, u1', w₁, l₁, -, b⟩ := exists_closedGraph_succ_refinement levelsRanksParameters_holds sb p2 w u1
  have u2' : ∀ s, s ∈ U'.J ↔ s ∈ A'.J ∧ γ (e' s, f' s) = 0 := fun s' => by
    refine .trans (and_iff_right_of_imp fun a => u1'.1.1 a).symm (and_congr_right fun a => ?_)
    obtain ⟨s, r⟩ := w.2.1.su s' a
    rw [mem_map_prodComm_iff] at r
    have a0 := (fst_mem_iff_snd_mem_of_closedGraph w r).2 a
    rw [← mt _ r a0]
    exact ⟨fun y => ((u2 s).1 ((fst_mem_iff_snd_mem_of_closedGraph w₁ (b _ r (.inr y))).2 y)).2, fun y => (fst_mem_iff_snd_mem_of_closedGraph w₁ (b _ r (.inl ((u2 s).2 ⟨a0, y⟩)))).1 ((u2 s).2 ⟨a0, y⟩)⟩
  obtain ⟨q, q1, q2⟩ := Nat.exists_infinite_primes (2 ^ 0 * p ^ m * p + 1)
  have q3 : ¬ q ∣ 2 ^ 0 * p ^ m * p := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero M0) q1
  obtain ⟨o, o1, o2, o3, o4, o5⟩ := su 1
  choose u y1 y2 y3 y4 y5 using fun j => su (γ (β j))
  obtain ⟨t, -, t2, -, t4, -⟩ := su (γ α)
  have K' := mu p X' p2 A' U' q _ _ o.2 k v' q2 q3 x' u1' u2' o3 o5 v1' c ((sb p X p2 A X' A' n R w).2.1 k c eu) g.2 (fun j => (u j).2)
    ⟨i2.1, i2.2.1, funext fun s => congrArg γ (Prod.ext (congrFun i2.2.2.2.1 s) (congrFun i2.2.2.2.2 s))⟩
    fun j => ⟨y3 j, v2' j _ _ (hβ j) _ (y3 j) ((hγ _ _ _ _).1 (y5 j)).1 ((hγ _ _ _ _).1 (y5 j)).2⟩
  obtain ⟨j, r⟩ := ml p X p2 A U q _ _ o.1 k v q2 q3 x u1 u2 o2 o4 v1 g.1 i k (fun j => (u j).1) t.1 t2
    ⟨i1.1, i1.2.1, funext fun s => congrArg γ (Prod.ext (congrFun i1.2.2.2.1 s) (congrFun i1.2.2.2.2 s))⟩
    (v2 i _ _ hα _ t2 ((hγ _ _ _ _).1 t4).1 ((hγ _ _ _ _).1 t4).2) y2 (Kil_fst_of_Kil_snd_of_mem sb p2 w₁ b l₁ o1 gR y1 K')
  have := (hγ _ _ _ _).1 (t4.symm.trans (r.trans (y4 j)))
  exact ⟨j, (pow_dvd_pow _ (km.trans m.le_succ)).trans this.1⟩
theorem hasValuesAtZero_snd_eq_zero_of_class_eq_zero {η e g x y} {d : SheetWithZero 2 X} (z : d.cl = 0) (h : HasValuesAtZero A η e 0 d g x y) : y = 0 := by
  obtain ⟨_, -, _, _, _, -, -, -, -, -, h⟩ := h
  simpa [z] using h
theorem closedGraphMatchedValues_of_closedGraphTransport (sv : ClosedGraphTransport) (uu : SmallTowerFirstLemma) (ul : FiniteKernelProperty) : ClosedGraphMatchedValues := by
  intro p hp X p2 A X' A' n R w e e' k c d d' eu zf zf' me se η N le zs iw i
  have lp := p2.symm
  have z : IsNonconjugateZeroFamily A η e 0 d := ⟨zs, fun i => ⟨(zf i).1.1 η zs, (zf i).2⟩⟩
  have z' : IsNonconjugateZeroFamily A' η e' 0 d' := ⟨zs, fun i => ⟨(zf' i).1.1 η zs, (zf' i).2⟩⟩
  have r1 : ∀ g ∈ N, ∃ s', (MonoidHom.fst X.Au X'.Au g, s') ∈ R := fun g m => ⟨g.2, le m⟩
  have r2 : ∀ g ∈ N, ∃ s, (MonoidHom.snd X.Au X'.Au g, s) ∈ R.map MulEquiv.prodComm.toMonoidHom := fun g m => ⟨g.1, (mem_map_prodComm_iff (s := g.1) (s' := g.2)).2 (le m)⟩
  have s1 := eventually_exists_hasValuesAtZero (N := N) (MonoidHom.fst X.Au X'.Au) henselSimpleZeros_holds vertexValues_holds vertexAtZero_holds p2 lp z (fun g m => (iw g m).1) (eventually_finiteIndexSubgroupFilter_of_near _ p2 w.1 r1)
  have s2 := eventually_exists_hasValuesAtZero (N := N) (MonoidHom.snd X.Au X'.Au) henselSimpleZeros_holds vertexValues_holds vertexAtZero_holds p2 lp z' (fun g m => (iw g m).2) (eventually_finiteIndexSubgroupFilter_of_near _ p2 w.2.1 r2)
  simp only [MonoidHom.coe_fst, MonoidHom.coe_snd] at s1 s2
  obtain ⟨H, hH, ix, h⟩ := s1.and s2
  simp only [Set.mem_ofPred_eq] at h
  obtain ⟨α, hα⟩ := exists_monoidHom_hasValuesAtZero (N := H) (MonoidHom.fst X.Au X'.Au) vertexValues_holds p2 lp z.1 (z.2 i).1 (fun g m => (iw g (hH m)).1) fun g m => (h g m).1.1 i
  choose β hβ using fun j => exists_monoidHom_hasValuesAtZero (N := H) (MonoidHom.snd X.Au X'.Au) vertexValues_holds p2 lp z.1 (z'.2 j).1 (fun g m => (iw g (hH m)).2) fun g m => (h g m).2.1 j
  simp only [MonoidHom.coe_fst, MonoidHom.coe_snd] at hα hβ
  have cv : ∀ g, ∃ j, g ∈ α.eqLocus (β j) := fun g =>
    (exists_eq_of_forall_pow_dvd_sub fun κ => (largePair_key sv uu ul p2 w eu me (fun _ _ _ => rfl) se (z.2 i).1.2.2.1.2.2.1 (z.2 i).1.2.2.2.1.2.1 (z'.2 i).1.2.2.1.2.2.1 (z'.2 i).1.2.2.2.1.2.1 (le (hH g.2)) (iw _ (hH g.2)).1 (iw _ (hH g.2)).2
      (h _ g.2).1.2 (h _ g.2).2.2 (α := (α g).toAdd) (β := fun j => (β j g).toAdd) (hα g) (fun j => hβ j g) κ).imp fun j o => ⟨o, by rw [hasValuesAtZero_snd_eq_zero_of_class_eq_zero (zf i).1.2.2.1 (hα g), hasValuesAtZero_snd_eq_zero_of_class_eq_zero (zf' j).1.2.2.1 (hβ j g), sub_self]; exact dvd_zero _⟩).imp fun j o => Multiplicative.toAdd.injective o
  obtain ⟨j, o⟩ := exists_eventually_mem_of_finite_cover _ cv
  obtain ⟨N₁, a, b, t⟩ := eventually_finiteIndexSubgroupFilter_of_le hH ix o
  refine ⟨j, N₁, a, b, fun g m => ?_⟩
  obtain ⟨u, r⟩ := t g m
  refine ⟨_, _, hα ⟨g, u⟩, ?_⟩
  rw [show α ⟨g, u⟩ = β j ⟨g, u⟩ from r]
  exact hβ j ⟨g, u⟩
end ProPGrothendieck.CurvesOverTowers
