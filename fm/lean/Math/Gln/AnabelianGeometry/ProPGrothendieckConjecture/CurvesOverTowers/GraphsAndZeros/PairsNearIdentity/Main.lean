import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.PairsNearIdentity.IsolatedZeros
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.LevelZeros.Main

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace Topology
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} {A : CurveWithCusps X} {A' : CurveWithCusps X'} {n : ℕ} {R : Subgroup (X.Au × X'.Au)}
theorem cj_fst_eq_of_cj_snd_eq (P : A.Hh A' n R) {b b'} (h : A.IsPadicClass p b) (m : MatchAlongGraph A R b b') {g} (u : g ∈ R) (f : cj ℤ_[p] g.2 b' = b') : cj ℤ_[p] g.1 b = b := funext fun s => by
  have i := (normalizes_inv (P.nm g u).1).1 s
  by_cases j : s ∈ A.J
  · obtain ⟨s', q⟩ := P.su.1 s j
    exact (m _ (mul_mem (mul_mem (inv_mem u) q) u) (i.2 j)).trans ((congrFun f s').trans (m _ q j).symm)
  · exact (h.2.1 _ fun x => j (i.1 x)).trans (h.2.1 s j).symm
theorem exists_group_of_inertia_pairs_near_one (hp : p ≠ 2) (P : A.Hh A' n R) {O : Set (padicAbsGaloisGroup p)} (o : O ∈ 𝓝 1) : ∃ N ≤ R, ∃ B, Birational₂.IsSubnormalUpToFiniteIndex (n + 1) B ∧ B.relIndex (R.map (X'.res.comp (MonoidHom.snd _ _))) ≠ 0 ∧ ContainsCommutatorsInKernel (N.map (X'.res.comp (MonoidHom.snd _ _))) B ∧
    (N.subgroupOf R).Normal ∧ ∀ g ∈ N, X.res g.1 ∈ O ∧ X'.res g.2 ∈ O ∧ X.res g.1 ∈ padicInertiaSubgroup p ∧ X'.res g.2 ∈ padicInertiaSubgroup p ∧ (∀ m, X.res g.1 (X.ζ m) = X.ζ m) ∧ InertiaElementCondition A' g.2 := by
  obtain ⟨-, k, U, π, cπ, nr⟩ := smallTowerSecondLemma_holds p X' hp A'
  obtain ⟨t, ht, -⟩ := exists_transcendental_group_le_fixing_insert A'
  obtain ⟨Y, y, -⟩ := PP_singleton_nonempty ht 0
  obtain ⟨O', l, o', h1⟩ := mem_nhds_iff.1 (inter_mem o (eventually_exists_geometric_mul_stabilizer (A := A') (Q := R.map (MonoidHom.snd _ _)) (P.nr.2.imp fun S a => ⟨a.1, fun s m ⟨_, ⟨g, u, e⟩, q⟩ => (a.2 s m ⟨g, u, (congrArg _ e).trans q⟩).elim fun x v => ⟨_, v, rfl⟩⟩)
    (by rintro _ ⟨g, u, rfl⟩; exact (P.nm g u).2.2.2) y nr))
  obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o' h1
  have li := ((powersFillOpenSubgroup_holds p hp).2.2 U k π cπ).1
  have := V.2
  have := (powersFillOpenSubgroup_holds p hp).1.1
  let M := ((V.1.1 ⊓ padicInertiaSubgroup p).comap X.res ⊓ X.χ.ker).prod ((V.1.1 ⊓ padicInertiaSubgroup p ⊓ (π.ker.map U.toSubgroup.subtype).normalCore).comap X'.res)
  let Γ := R.map (X.res.prodMap X'.res)
  have e : R.map (X'.res.comp (MonoidHom.snd _ _)) = Γ.map (MonoidHom.snd _ _) := by rw [Subgroup.map_map]; rfl
  have i : ((Γ ⊓ V.1.1.prod V.1.1).map (MonoidHom.snd _ _)).relIndex (R.map (X'.res.comp (MonoidHom.snd _ _))) ≠ 0 := e ▸ relIndex_map_ne_zero _ (by
    rw [Subgroup.inf_relIndex_left]
    have := Subgroup.quotient_finite_of_isOpen _ (V.1.prod V.1).isOpen
    exact fun q => Subgroup.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero (H := (V.1.prod V.1).toSubgroup) q))
  refine ⟨R ⊓ M, inf_le_left, _, ⟨((P.cl.inter (V.1.prod V.1).isClosed).isCompact.image continuous_snd).isClosed, _, e ▸ Subgroup.map_mono inf_le_left, .inl i, P.sn.2.1⟩, i, ⟨_, li, ?_⟩, Subgroup.inf_subgroupOf_left M R ▸ inferInstance, fun g ⟨u, ⟨⟨a1, a2⟩, a3⟩, ⟨a4, a5⟩, a6⟩ => ?_⟩
  · rintro _ ⟨_, ⟨⟨x, u, rfl⟩, a⟩, rfl⟩ _ ⟨_, ⟨⟨z, w, rfl⟩, b⟩, rfl⟩ m
    have c {σ τ} (a : σ ∈ V.1.1) (b : τ ∈ V.1.1) : σ * τ * σ⁻¹ * τ⁻¹ ∈ V.1.1 ⊓ padicInertiaSubgroup p := Subgroup.mem_inf.2 ⟨mul_mem (mul_mem (mul_mem a b) (inv_mem a)) (inv_mem b), commutator_mem_padicInertiaSubgroup σ τ⟩
    exact ⟨x * z * x⁻¹ * z⁻¹, ⟨R.mul_mem (R.mul_mem (R.mul_mem u w) (R.inv_mem u)) (R.inv_mem w), ⟨Subgroup.mem_comap.2 (by simp only [Prod.fst_mul, Prod.fst_inv, map_mul, map_inv]; exact c a.1 b.1), by simp⟩,
      Subgroup.mem_comap.2 (by simp only [Prod.snd_mul, Prod.snd_inv, map_mul, map_inv]; exact Subgroup.mem_inf.2 ⟨c a.2 b.2, m⟩)⟩, by simp only [map_mul, map_inv]; rfl⟩
  · obtain ⟨j, k, s, ⟨h, q⟩, -, e⟩ := (l (v a4)).2 g.2 ⟨g, u, rfl⟩ rfl
    obtain ⟨z, z1, z2⟩ := Subgroup.normalCore_le _ a6
    exact ⟨(l (v a1)).1, (l (v a4)).1, a2, a5, fun m => X.c.injective ((c_res_eq_apply_c _ _).trans (chi_eq_one_iff_fixes_zeta.1 a3 m)), e ▸ r2_mul k (q.1 ((congrArg π (Subtype.ext (z2.trans (by rw [e, map_mul, res_eq_one_of_mem_J k, one_mul])).symm)).trans z1))⟩
theorem auxiliary_statement_of_inputs (sh : GraphClassPullbackUnique) (lm : SimpleZerosLiftsValues) (vn : ValuesAndVerticesAtZero) (pg : GraphInertiaZeroProperty) : GraphZeroSubnormalSubgroup := by
  intro p _ X hp A X' A' n R P e e' k k' d μ d' ⟨he, mt, sj, k0, zm, zf', ev, fx⟩ j
  have tr b (h : A'.IsPadicClass p b) := (sh p X hp A X' A' n R P).1 _ _ b h (t3_k h)
  obtain ⟨⟨m, E', -, sp⟩, -⟩ := smallTowerSecondLemma_holds p X' hp A'
  have hE' t : A'.IsPadicClass p (E' t) := (sp _).2 (Submodule.subset_span ⟨t, rfl⟩)
  choose E hE mE using fun t => (tr _ (hE' t)).exists
  choose Φ hΦ using fun i t => exists_isFormSeriesOnSheet_of_isPointOnSheet (zm i).1.1 (hE t)
  choose Φ' hΦ' using fun j t => exists_Lz_of_Zo (zf' j).1 (hE' t)
  have z' := ((lm p X' hp A').1 _ _).2 (zf' j).1
  obtain ⟨L, nz, sz⟩ := Lz_and_norm_le_and_Sz_of_Zo hp (zf' j).1
  obtain ⟨N, NR, B, sn, ix, cm, -, key⟩ := exists_group_of_inertia_pairs_near_one hp P ((eventually_all.2 fun i => eventually_isInertiaFixingClasses hp vn (Q := R.map (MonoidHom.fst _ _)) (P.nr.1.imp fun S a => ⟨a.1, fun s m ⟨_, ⟨g, u, e⟩, q⟩ => (a.2 s m ⟨g, u, (congrArg _ e).trans q⟩).elim fun x v => ⟨_, v, rfl⟩⟩)
    (by rintro _ ⟨g, u, rfl⟩ q; exact ((P.nm g u).2.2.1 q).1) (zero_family_single zm i) (hΦ i)).and (eventually_isInertiaFixingClasses hp vn (Q := R.map (MonoidHom.snd _ _)) (P.nr.2.imp fun S a => ⟨a.1, fun s m ⟨_, ⟨g, u, e⟩, q⟩ => (a.2 s m ⟨g, u, (congrArg _ e).trans q⟩).elim fun x v => ⟨_, v, rfl⟩⟩)
    (by rintro _ ⟨g, u, rfl⟩; exact (P.nm g u).2.2.2) z' (hΦ' j)))
  have iw {b b'} (h : A.IsPadicClass p b) (h' : A'.IsPadicClass p b') (q : MatchAlongGraph A R b b') g (u : g ∈ N) : IsInertiaFixingClasses A b (l := 2) 0 g.1 ∧ IsInertiaFixingClasses A' b' (l := 2) 0 g.2 := by
    obtain ⟨-, -, a, a', c, c'⟩ := key g u
    exact ⟨⟨(P.nm g (NR u)).1, a, c, cj_fst_eq_of_cj_snd_eq P h q (NR u) (c'.2 _ h'), rfl⟩, (P.nm g (NR u)).2.1, a', c'.1, c'.2 _ h', rfl⟩
  choose G w hw bs using fun (s : N) i => (key s.1 s.2).1.1 i _ ⟨_, NR s.2, rfl⟩ rfl (iw he L.2.2.1 mt _ s.2).1 fun t => (iw (hE t) (hE' t) (mE t) _ s.2).1.2.2.2.1
  choose G' w' hw' bs' using fun s : N => (key s.1 s.2).2.1.2 _ ⟨_, NR s.2, rfl⟩ rfl (iw he L.2.2.1 mt _ s.2).2 fun t => (iw (hE t) (hE' t) (mE t) _ s.2).2.2.2.2.1
  choose ψ z Ψ r α β b1 b2 b3 using fun i => nearIdentity_side hp lm (zero_family_single zm i) (hΦ i) fun o t => (fx i).2 o A A' _ _ _ ⟨curveWithCusps_le_self A, curveWithCusps_le_self A', fun g u a => iff_of_true a ((P.nm g u).2.2.1 (res_eq_one_of_mem_J a)).2⟩ (hE' t) (mE t) (zm i).1.1 ⟨1, one_mem _, 0, by simp, by simp, by simp⟩
  obtain ⟨η, zη⟩ := (kummerExponentsExist_holds p hp 2).1
  obtain ⟨i, hi⟩ := criticalValueLemma_holds p hp X'.ζ X.ζ N (fun s => (X'.res s.1.2, X.res s.1.1)) m k (d' j).φ (d' j).z (Φ' j) _ ψ z Ψ r (fun s i => e' (w' s) - e (w s i) + α i (X.res s.1.1)) (fun s i t => E' t (w' s) - E t (w s i) + β i (X.res s.1.1) t) X'.ep X.ep
    ⟨L.1, fun t => (hΦ' j t).1, nz, sz⟩ b1 (fun δ d0 => by
    filter_upwards [eventually_all.2 fun i => b3 i δ d0, eventually_all.2 fun j => Vl_perturbed_sheet hp (zf' j).1 (hΦ' j) d0,
      eventually_all.2 fun t => (show ∀ᶠ a : Fin m → ℤ_[p] in 𝓝 0, ‖a t‖ ≤ (p : ℝ)⁻¹ from ((continuous_apply t).norm.tendsto 0).eventually_le_const (by simpa using NeZero.pos p))] with a Ha Ha' sa
    choose y y₁ y1 y2 y0 y3 y4 using Ha
    choose y' y1' y2' y3' y4' using Ha'
    have hz : A.IsPadicClass p (e + ∑ t, a t • E t) := by simpa using class_add_smul he (integralClass_sum_smul hE a) 1
    have hz' : A'.IsPadicClass p (e' + ∑ t, a t • E' t) := (Lz_and_norm_le_and_Sz_of_Zo hp (y3' j)).1.2.2.1
    have mta : MatchAlongGraph A R (e + ∑ t, a t • E t) (e' + ∑ t, a t • E' t) := fun g hg j => by simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, mt g hg j, mE _ g hg j]
    obtain ⟨i, N₁, -, r1, v1⟩ := pg p X hp A X' A' n R P _ _ k k' (fun i => sheetWithSeriesAndZero (d i) _ (y₁ i)) μ (fun j => sheetWithSeriesAndZero (d' j) _ (y' j)) ⟨hz, mta, surjective_add_sum_smul_of_norm_le hp sj he hz sa, k0, fun i => ⟨(y3 i 0).1, (zm i).2⟩, fun j => ⟨y3' j, (zf' j).2⟩, ev,
      fun i => ⟨(fx i).1, fun o A₁ A₁' b b' d₁ l h q pn ⟨s, u, x, c1, c2, c3⟩ => (fx i).2 o A₁ A₁' b b' d₁ l h q pn ⟨s, u, x, c1, c2, c3.trans (y0 i o)⟩⟩⟩ η N NR zη (iw hz hz' mta) j
    refine ⟨i, y' j, y i, y1' j, y1 i, y2' j, y2 i, fun s => ?_⟩
    obtain ⟨u, ku, vu⟩ := y4 i s.1.1 (G s i)
    obtain ⟨u', ku', vu'⟩ := y4' j s.1.2 (G' s)
    refine ⟨u', u, ku', ku, ?_⟩
    obtain ⟨K, K0, -, mK⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero r1 s.2
    obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero K0.ne'
    obtain ⟨x₀, a1, a2⟩ := v1 _ mK.1
    have := mul_left_cancel₀ (Nat.cast_add_one_ne_zero K) ((isolatedZero_of_Zm_of_Iw hp vn zη (y3 i) (fun n => (iw hz hz' mta _ (pow_mem s.2 n)).1) (vu _ (hw s i) (bs s i) η zη) K a1).symm.trans
      (isolatedZero_of_Zm_of_Iw hp vn zη (((lm p X' hp A').1 _ _).2 (y3' j)) (fun n => (iw hz hz' mta _ (pow_mem s.2 n)).2) (vu' _ (hw' s) (bs' s) η zη) K a2))
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linear_combination this)
  refine ⟨i, N, NR, B, sn, ix, cm, fun g hg n b b' φ φ' H => ?_⟩
  choose a ha using fun t => (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).1 ((sp _).1 (H t).2.2.2.2.1)
  have e2 : φ' = fun t => ∑ s, zC p (a t s) • Φ' j s := funext fun t => formSeries_sum_smul_eq hp (zf' j).1 (hΦ' j) (a t) (ha t ▸ (H t).2.2)
  have := hi ⟨g, hg⟩ n a
  rw [b2, ← e2, if_ctx_congr Iff.rfl (fun o => congrArg (rs _ _) (funext fun t => (formSeries_sum_smul_eq hp (isSimpleZeroOffCusps_of_order_eq_one lm hp zm o) (hΦ i) (a t) (((tr _ (H t).2.2.2.2.1).unique ⟨(H t).2.1.2.2.1, (H t).1⟩
    ⟨integralClass_sum_smul hE (a t), fun g u j => by rw [← ha t]; simp only [Finset.sum_apply, Pi.smul_apply, mE _ g u j]⟩) ▸ (H t).2.1)).symm)) fun _ => rfl] at this
  exact this.mono fun _ => Exists.imp fun _ => And.symm
end ProPGrothendieck.CurvesOverTowers
