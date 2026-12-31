import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.FiniteIndex.Values

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PadicInt
open scoped Topology Pointwise
theorem finiteIndexClass_key (lv : LevelsRanksParameters) (sb : TransportAlongGraphCoverings) (mu : InertiaFixingCharacterAction) (ml : InertiaActionOnFaithfulPart) {p l : ℕ} [hp : Fact p.Prime] [hl : Fact l.Prime] {X X' : ClosedCurveField p} {A : CurveWithCusps X} {A' : CurveWithCusps X'} {R : Subgroup (X.Au × X'.Au)} {n : ℕ} (p2 : p ≠ 2) (w : A.IsClosedIsomorphismGraph₂ A' n R)
    {η e e' f f' k} {d : Fin k → SheetWithZero l X} {d' : Fin k → SheetWithZero l X'} (lp : l ≠ p) (c : A.C.Nonempty) (c' : A'.C.Nonempty) (eu : A.HasEulerRank k) (me : MatchAlongGraph A R e e') (mf : MatchAlongGraph A R f f') (se : e.Surjective) (sf : f.Surjective)
    (he : A.IsPadicClass p e) (hf : A.IsPadicClass l f) (he' : A'.IsPadicClass p e') (hf' : A'.IsPadicClass l f') {g} (gR : g ∈ R) (i1 : IsInertiaFixingClasses A e f g.1) (i2 : IsInertiaFixingClasses A' e' f' g.2) (pv : paV A η e f d g.1) (pv' : paV A' η e' f' d' g.2)
    {i} {α : ℤ_[p] × ℤ_[l]} {β : Fin k → ℤ_[p] × ℤ_[l]} (hα : HasValuesAtZero A η e f (d i) g.1 α.1 α.2) (hβ : ∀ j, HasValuesAtZero A' η e' f' (d' j) g.2 (β j).1 (β j).2) (κ : ℕ) :
    ∃ j, (p : ℤ_[p]) ^ κ ∣ α.1 - (β j).1 ∧ (l : ℤ_[l]) ^ κ ∣ α.2 - (β j).2 := by
  obtain ⟨m, ⟨a, a'⟩, km⟩ := (((pv κ).and (pv' κ)).and (eventually_ge_atTop κ)).exists
  obtain ⟨γ, hγ⟩ := exists_ringHom_prod_zmod_chineseRemainder lp κ (m + 1) (l ^ κ * p ^ m * p) (by rw [pow_succ, mul_assoc])
  have M0 : l ^ κ * p ^ m * p ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hl.out.ne_zero) (pow_ne_zero _ hp.out.ne_zero)) hp.out.ne_zero
  have : NeZero (l ^ κ * p ^ m * p) := ⟨M0⟩
  obtain ⟨v, v1, v2⟩ := a (fun s => γ (e s, f s)) fun s _ t => by rw [← hγ, ← map_intCast γ t]; rfl
  obtain ⟨v', v1', v2'⟩ := a' (fun s => γ (e' s, f' s)) fun s _ t => by rw [← hγ, ← map_intCast γ t]; rfl
  have x := Hm_pair_congruence_class he hf γ hγ
  have x' := Hm_pair_congruence_class he' hf' γ hγ
  have mt : ∀ s ∈ R, s.1 ∈ A.J → γ (e s.1, f s.1) = γ (e' s.2, f' s.2) := fun s a b => by rw [me s a b, mf s a b]
  have su : ∀ t, ∃ s ∈ R, s.1 ∈ A.J ∧ s.2 ∈ A'.J ∧ γ (e s.1, f s.1) = t ∧ γ (e' s.2, f' s.2) = t := fun t => by
    obtain ⟨s, a, b⟩ := exists_mem_J_pair_class_eq he hf se sf γ x t
    obtain ⟨s', r⟩ := w.1.su s a
    exact ⟨_, r, a, (mem_geometric_iff_of_mem_graph w r).1 a, b, (mt _ r a).symm.trans b⟩
  obtain ⟨K, k1, k2⟩ := x.2.2 {0} rfl
  have x1 : γ (e 1, f 1) = 0 := k2 1 (one_mem _)
  let K₀ : Subgroup X.Au :=
    { carrier := {s | s ∈ A.J ∧ γ (e s, f s) = 0}
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, (x.1 _ a.1 _ b.1).trans (by simp only [a.2, b.2, add_zero])⟩
      one_mem' := ⟨one_mem _, x1⟩
      inv_mem' := fun a => ⟨inv_mem a.1, by simpa only [a.2, add_zero, inv_mul_cancel, x1] using (x.1 _ (inv_mem a.1) _ a.1).symm⟩ }
  obtain ⟨U, u1, u2⟩ := (lv p X p2 A).1 K₀ (l1_up k1 (fun s a => ⟨k1.1 a, k2 s a⟩) fun s a => a.1)
  replace u2 : ∀ s, s ∈ U.J ↔ s ∈ A.J ∧ γ (e s, f s) = 0 := fun s => u2 ▸ Iff.rfl
  obtain ⟨U', R₁, u1', w₁, l₁, -, b⟩ := exists_Pw_succ_of_Le_left lv sb p2 w u1
  have u2' : ∀ s, s ∈ U'.J ↔ s ∈ A'.J ∧ γ (e' s, f' s) = 0 := fun s' => by
    refine .trans (and_iff_right_of_imp fun a => u1'.1.1 a).symm (and_congr_right fun a => ?_)
    obtain ⟨s, r⟩ := w.2.1.su s' a
    rw [mem_map_prodComm_iff] at r
    have a0 := (mem_geometric_iff_of_mem_graph w r).2 a
    rw [← mt _ r a0]
    exact ⟨fun y => ((u2 s).1 ((mem_geometric_iff_of_mem_graph w₁ (b _ r (.inr y))).2 y)).2, fun y => (mem_geometric_iff_of_mem_graph w₁ (b _ r (.inl ((u2 s).2 ⟨a0, y⟩)))).1 ((u2 s).2 ⟨a0, y⟩)⟩
  obtain ⟨q, q1, q2⟩ := Nat.exists_infinite_primes (l ^ κ * p ^ m * p + 1)
  have q3 : ¬ q ∣ l ^ κ * p ^ m * p := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero M0) q1
  obtain ⟨o, o1, o2, o3, o4, o5⟩ := su 1
  choose u y1 y2 y3 y4 y5 using fun j => su (γ (β j))
  obtain ⟨t, -, t2, -, t4, -⟩ := su (γ α)
  have K' := mu p X' p2 A' U' q _ _ o.2 k v' c' q2 q3 x' u1' u2' o3 o5 v1' (((sb p X p2 A X' A' n R w).1 k).1 eu) g.2 (fun j => (u j).2)
    ⟨i2.1, i2.2.1, funext fun s => congrArg γ (Prod.ext (congrFun i2.2.2.2.1 s) (congrFun i2.2.2.2.2 s))⟩
    fun j => ⟨y3 j, v2' j _ _ (hβ j) _ (y3 j) ((hγ _ _ _ _).1 (y5 j)).1 ((hγ _ _ _ _).1 (y5 j)).2⟩
  obtain ⟨j, r⟩ := ml p X p2 A U q _ _ o.1 k v c q2 q3 x u1 u2 o2 o4 v1 g.1 i k (fun j => (u j).1) t.1 t2
    ⟨i1.1, i1.2.1, funext fun s => congrArg γ (Prod.ext (congrFun i1.2.2.2.1 s) (congrFun i1.2.2.2.2 s))⟩
    (v2 i _ _ hα _ t2 ((hγ _ _ _ _).1 t4).1 ((hγ _ _ _ _).1 t4).2) y2 (Kil_transport sb p2 w₁ b l₁ o1 gR y1 K')
  have := (hγ _ _ _ _).1 (t4.symm.trans (r.trans (y4 j)))
  exact ⟨j, (pow_dvd_pow _ (km.trans m.le_succ)).trans this.1, this.2⟩
theorem exists_eq_of_forall_pow_dvd_sub {p l k : ℕ} [Fact p.Prime] [Fact l.Prime] {α : ℤ_[p] × ℤ_[l]} {β : Fin k → ℤ_[p] × ℤ_[l]} (h : ∀ κ, ∃ j, (p : ℤ_[p]) ^ κ ∣ α.1 - (β j).1 ∧ (l : ℤ_[l]) ^ κ ∣ α.2 - (β j).2) : ∃ j, α = β j := by
  by_contra o
  obtain ⟨κ, a⟩ := (eventually_all.2 fun j => show ∀ᶠ κ in atTop, ¬ ((p : ℤ_[p]) ^ κ ∣ α.1 - (β j).1 ∧ (l : ℤ_[l]) ^ κ ∣ α.2 - (β j).2) from by
    by_cases r : α.1 = (β j).1
    · exact (eventually_not_pow_dvd_of_ne_zero₄ (sub_ne_zero.2 fun s => o ⟨j, Prod.ext r s⟩)).mono fun _ a b => a b.2
    · exact (eventually_not_pow_dvd_of_ne_zero₄ (sub_ne_zero.2 r)).mono fun _ a b => a b.1).exists
  exact (h κ).elim a
theorem zerosHavePartners_of_vertexAtZero (h0 : LevelsRanksParameters ∧ EulerRankExistsUnique ∧ SheetFunctionsSeriesZerosUnits ∧ SheetWeierstrassFactorization ∧ KummerExponentsExist ∧ KummerClosedFieldProperty ∧ WildInertiaAndTameGroup ∧ HenselSimpleZeros) (_l1 : L1) (_l2 : L2) (sb : TransportAlongGraphCoverings) (vh : VH) (vx : VertexAtZero) (mu : InertiaFixingCharacterAction) (ml : InertiaActionOnFaithfulPart) : ZerosHavePartners := by
  intro p hp X p2 A X' A' n R w l hl η e e' f f' k d d' N lp c c' eu z z' me mf se sf le iw i
  obtain ⟨lv, -, -, -, -, -, -, hn⟩ := h0
  have r1 : ∀ g ∈ N, ∃ s', (MonoidHom.fst X.Au X'.Au g, s') ∈ R := fun g m => ⟨g.2, le m⟩
  have r2 : ∀ g ∈ N, ∃ s, (MonoidHom.snd X.Au X'.Au g, s) ∈ R.map MulEquiv.prodComm.toMonoidHom := fun g m => ⟨g.1, (mem_map_prodComm_iff (s := g.1) (s' := g.2)).2 (le m)⟩
  have s1 := eventually_exists_hasValuesAtZero (N := N) (MonoidHom.fst X.Au X'.Au) hn vh vx p2 lp z (fun g m => (iw g m).1) (eventually_finiteIndexSubgroupFilter_of_near _ p2 w.1 r1)
  have s2 := eventually_exists_hasValuesAtZero (N := N) (MonoidHom.snd X.Au X'.Au) hn vh vx p2 lp z' (fun g m => (iw g m).2) (eventually_finiteIndexSubgroupFilter_of_near _ p2 w.2.1 r2)
  simp only [MonoidHom.coe_fst, MonoidHom.coe_snd] at s1 s2
  obtain ⟨H, hH, ix, h⟩ := s1.and s2
  simp only [Set.mem_ofPred_eq] at h
  obtain ⟨α, hα⟩ := exists_monoidHom_hasValuesAtZero (N := H) (MonoidHom.fst X.Au X'.Au) vh p2 lp z.1 (z.2 i).1 (fun g m => (iw g (hH m)).1) fun g m => (h g m).1.1 i
  choose β hβ using fun j => exists_monoidHom_hasValuesAtZero (N := H) (MonoidHom.snd X.Au X'.Au) vh p2 lp z.1 (z'.2 j).1 (fun g m => (iw g (hH m)).2) fun g m => (h g m).2.1 j
  simp only [MonoidHom.coe_fst, MonoidHom.coe_snd] at hα hβ
  have cv : ∀ g, ∃ j, g ∈ α.eqLocus (β j) := fun g =>
    (exists_eq_of_forall_pow_dvd_sub (finiteIndexClass_key lv sb mu ml p2 w lp c c' eu me mf se sf (z.2 i).1.2.2.1.2.2.1 (z.2 i).1.2.2.2.1.2.1 (z'.2 i).1.2.2.1.2.2.1 (z'.2 i).1.2.2.2.1.2.1 (le (hH g.2)) (iw _ (hH g.2)).1 (iw _ (hH g.2)).2
      (h _ g.2).1.2 (h _ g.2).2.2 (α := (α g).toAdd) (β := fun j => (β j g).toAdd) (hα g) fun j => hβ j g)).imp fun j o => Multiplicative.toAdd.injective o
  obtain ⟨j, o⟩ := exists_eventually_mem_of_finite_cover _ cv
  obtain ⟨N₁, a, b, t⟩ := eventually_finiteIndexSubgroupFilter_of_le hH ix o
  refine ⟨j, N₁, a, b, fun g m => ?_⟩
  obtain ⟨u, r⟩ := t g m
  refine ⟨_, _, hα ⟨g, u⟩, ?_⟩
  rw [show α ⟨g, u⟩ = β j ⟨g, u⟩ from r]
  exact hβ j ⟨g, u⟩
end ProPGrothendieck.CurvesOverTowers
