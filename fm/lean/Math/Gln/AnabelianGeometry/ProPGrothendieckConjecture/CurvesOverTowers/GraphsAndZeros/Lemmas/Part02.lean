import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.PairsNearIdentity.IsolatedZeros

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res NormedSpace Topology Polynomial
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} {A U : CurveWithCusps X} {A' U' : CurveWithCusps X'} {e : X.Au → ℤ_[p]} {d : SheetWithZero 2 X} {μ n : ℕ} {Q : Subgroup X.Au} {R : Subgroup (X.Au × X'.Au)}
def pgC (p : ℕ) [Fact p.Prime] (m : ℕ) : ℤ_[p] →+* ZMod (p ^ m * p) := PadicInt.toZModPow (m + 1)
theorem eq_iff_prime_pow_succ_dvd_sub {m : ℕ} {a b : ℤ_[p]} : pgC p m a = pgC p m b ↔ (p : ℤ_[p]) ^ (m + 1) ∣ a - b := by
  rw [← sub_eq_zero, ← map_sub, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]; rfl
theorem Hm_pgC_comp_of_Hz (h : A.IsPadicClass p e) (m : ℕ) : A.IsHomExtendedByZero (pure 0) (pgC p m ∘ e) := ⟨fun s a g c => (congrArg _ (h.1 s a g c)).trans (map_add _ _ _), fun s a => (congrArg _ (h.2.1 s a)).trans (map_zero _),
  fun _ w => (l1_op h (m + 1)).imp fun _ o => ⟨o.1, fun s j => Set.mem_of_eq_of_mem (o.2 s j) w⟩⟩
theorem exists_nhds_isInertiaFixingClasses (hp : p ≠ 2) (vn : ValuesAndVerticesAtZero) (nr : HyperbolicCurves.HoldsNearIdentity₃ X fun s => X.res s ∈ Q.map X.res → s ∈ Q) (nm : ∀ g ∈ Q, X.res g = 1 → g ∈ A.J) (h : HasZerosOfExactOrders A e ![d] ![μ]) (l : μ + 1 < p) (sj : e.Surjective) {η} (zη : IsCompatibleRootsOfUnity₃ 2 η) :
    ∃ O ∈ 𝓝 (1 : padicAbsGaloisGroup p), (∀ s ∈ Q, X.res s ∈ O → IsInertiaFixingClasses A e (l := 2) 0 s → ∃ x, HasValuesAtZero A η e (l := 2) 0 d s x 0) ∧ ∀ᶠ m in atTop, ∃ v, IsArtinSchreierVertexOfOrder A (μ + 1) v (pgC p m ∘ e) ∧ v.P ⊆ d.P ∧
      ∀ g ∈ Q, X.res g ∈ O → IsInertiaFixingClasses A e (l := 2) 0 g → ∀ x, HasValuesAtZero A η e (l := 2) 0 d g x 0 → ∀ u ∈ A.J, e u = x → v.ShiftsReductionBy (u⁻¹ * g) 0 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (dv d.φ d.z μ) μ.succ_pos
  have w0 := ne_zero_pow μ.succ_ne_zero (hw.trans_ne (dv_eq_zero_and_ne_zero_of_Zm hp h).2)
  obtain ⟨V, hV⟩ := (vn p X hp A η e d μ zη h).2 w l hw
  obtain ⟨⟨-, -, -, cl, -, -, n, z0⟩, L, -⟩ : IsPointOnSheet A d ∧ IsFormSeriesOnSheet A e d d.φ ∧ _ := (h 0).1
  refine ⟨_, (eventually_isInertiaFixingClasses hp vn nr nm h (E := ![]) (Φ := ![]) (by simp)).and (Eventually.and V.mem_nhds_one ((((continuous_padicAbsGalois_orbit w).sub continuous_const).norm.tendsto' 1 0 (norm_eq_zero.2 (sub_eq_zero.2 (instMulSemiringActionAbsGaloisPadicComplex.one_smul w)))).eventually_lt_const (norm_pos_iff.2 w0))), fun s m o iw => ?_,
    hV.mono fun m a => (a _ _ rfl sj fun s _ t => by rw [← eq_iff_prime_pow_succ_dvd_sub, map_intCast]; rfl).imp fun v c => ⟨c.1, c.2.1, fun g k o iw x y u j q => c.2.2 g x iw o.2.1 ?_ y u j (by simp [q])⟩⟩
  · obtain ⟨G, u, j, bs⟩ := o.1 s m rfl iw (by simp)
    have N := norm_ser_le_inv_of_bound L.1 n
    obtain ⟨a, k⟩ := k1_ex hp X.ep G.2.1 z0 G.2.2.2.2
    obtain ⟨a', k'⟩ := k1_ex hp X.ep G.2.1 (exp_unit ex_holds₂ hp norm_one.le N).ne_zero ((act_exp ex_holds₂ hp norm_one.le norm_padicAbsGalois_smul _ N).trans (congrArg exp ((l2_act _ L.1 n).trans (by rw [G.2.2.2.2, funext G.2.2.1]))))
    obtain ⟨a'', k''⟩ := k1_ex hp zη (fun n => inertia_fixes_root_of_unity_of_not_dvd G.1 (prime_not_dvd_prime_pow_of_ne hp.symm n) (zη n).1.pow_eq_one) z0 G.2.2.2.2
    exact ⟨_, u, j, a, a', a'', bs, k, k', k'', rfl, by simp [cl]⟩
  · obtain ⟨G, -⟩ := o.1 g k rfl iw (by simp)
    have s : ‖X.res g • w - w‖ < ‖w‖ := o.2.2
    generalize X.res g = σ at G s
    have f : (σ • w / w) ^ (μ + 1) = 1 := by
      rw [div_pow, ← padicComplex_galois_smul_pow, hw, show σ • dv d.φ d.z μ = dv d.φ d.z μ from (Function.LeftInverse.map_tsum _ (galoisExtendCompletion_continuous σ) (galoisExtendCompletion_continuous σ⁻¹) fun x => (padicGalois_mul_smul σ⁻¹ σ x).symm.trans (by rw [inv_mul_cancel]; exact instMulSemiringActionAbsGaloisPadicComplex.one_smul x)).trans
        (tsum_congr fun k => by rw [map_mul, map_mul, map_pow, map_natCast, show galoisExtendCompletion σ d.z = d.z from G.2.2.2.2, show galoisExtendCompletion σ (d.φ _) = d.φ _ from G.2.2.1 _]), div_self (dv_eq_zero_and_ne_zero_of_Zm hp h).2]
    rw [← div_lt_one (norm_pos_iff.2 w0), ← norm_div, sub_div, div_self w0] at s
    refine eq_of_div_eq_one (sub_eq_zero.1 ((mul_eq_zero.1 ((geom_sum_mul _ _).trans (sub_eq_zero.2 f))).resolve_left fun z => ?_))
    have := (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.range (μ + 1)) (norm_nonneg _) fun i _ => norm_pow_sub_pow_le_of_norm_le_one (show ‖σ • w / w‖ ≤ 1 by rw [norm_div, norm_padicAbsGalois_smul, div_self (norm_ne_zero_iff.2 w0)]) norm_one.le i).trans_lt s
    rw [Finset.sum_sub_distrib, z, zero_sub, norm_neg, one_geom_sum, ← map_natCast (algebraMap (Qb p) ℂ_[p]), norm_algebraMap', sl_n1 (Nat.not_dvd_of_pos_of_lt μ.succ_pos l)] at this
    exact this.false
theorem Kil_snd_of_Kil_fst (sh : GraphClassPullbackUnique) (hp : p ≠ 2) (P : A.Hh A' n R) {R₁} (lv : IsPulledBackLevel A A' R U U') (w : U.Hh U' (n + 1) R₁) (b : ∀ g ∈ R, g.1 ∈ U.J → g ∈ R₁) {q M k : ℕ} {o g : X.Au × X'.Au} {u : Fin k → X.Au × X'.Au} (o1 : o ∈ R) (g1 : g ∈ R) (u1 : ∀ j, u j ∈ R)
    (K : KillsFaithfulPart U q M o.1 g.1 fun j => (u j).1) : KillsFaithfulPart U' q M o.2 g.2 fun j => (u j).2 := fun h' ⟨⟨a', i, c⟩, d⟩ => by
  classical
  let T : Submodule ℤ ((X.Au → RatModInt₂) × (X'.Au → RatModInt₂)) :=
    { carrier := {x | MatchAlongGraph A R x.1 x.2 ∧ (∀ s ∉ A.J, x.1 s = 0) ∧ ∀ s ∉ A'.J, x.2 s = 0}
      add_mem' := fun x y => ⟨fun g m j => by simp [x.1 g m j, y.1 g m j], fun s m => by simp [x.2.1 s m, y.2.1 s m], fun s m => by simp [x.2.2 s m, y.2.2 s m]⟩
      zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      smul_mem' := fun r _ x => ⟨fun g m j => by simp [x.1 g m j], fun s m => by simp [x.2.1 s m], fun s m => by simp [x.2.2 s m]⟩ }
  have z : ∀ x ∈ T, x.1 = 0 ↔ x.2 = 0 := fun x m => ⟨fun e => funext fun s' => (em _).elim (fun j => (P.su.2 s' j).elim fun s r => (m.1 _ r.2 r.1).symm.trans (congrFun e s)) (m.2.2 s'),
    fun e => funext fun s => (em _).elim (fun j => (P.su.1 s j).elim fun s' r => (m.1 _ r j).trans (congrFun e s')) (m.2.1 s)⟩
  have st : ∀ g ∈ R, ∀ x ∈ T, (cj RatModInt₂ g.1 x.1, cj RatModInt₂ g.2 x.2) ∈ T := fun g r x m => ⟨fun s v j => m.1 _ (mul_mem (mul_mem (inv_mem r) v) r) (((normalizes_inv (P.nm g r).1).1 _).2 j),
    fun s v => m.2.1 _ fun y => v (((normalizes_inv (P.nm g r).1).1 _).1 y), fun s v => m.2.2 _ fun y => v (((normalizes_inv (P.nm g r).2.1).1 _).1 y)⟩
  obtain ⟨h, ⟨a, m⟩, -⟩ := (sh p X hp U X' U' _ R₁ w).1 RatModInt₂ _ h' a' fun s v => (a'.2.2 {0} rfl).elim fun H y => y.2 s (Subgroup.mem_sInf.1 v H y.1)
  have t : (h, h') ∈ T := ⟨fun s v j => if y : s.1 ∈ U.J then m s (b s v y) y else (a.2.1 _ y).trans (a'.2.1 _ fun x => y ((lv.2.2 s v j).2 x)).symm, fun s v => a.2.1 _ fun y => v (lv.1.1.1 y), fun s v => a'.2.1 _ fun y => v (lv.2.1.1.1 y)⟩
  obtain ⟨x, y⟩ := aeval_and_list_prod_sub_mem_submodule T (cj RatModInt₂ o.1, cj RatModInt₂ o.2) (cj RatModInt₂ g.1, cj RatModInt₂ g.2) (fun j => (cj RatModInt₂ (u j).1, cj RatModInt₂ (u j).2)) (by
    rintro _ (rfl | rfl | ⟨j, rfl⟩)
    exacts [st _ o1, st _ g1, st _ (u1 j)]) (cyclotomic M ℤ) _ t
  exact (z _ y).1 (K h ⟨⟨a, i, (z _ (T.nsmul_mem t (q ^ i))).2 c⟩, (z _ x).2 d⟩)
theorem graphInertiaZeroProperty_of (sh : GraphClassPullbackUnique) (lm : SimpleZerosLiftsValues) (vn : ValuesAndVerticesAtZero) (un : UpperHalfVerticesAnyOrder) : GraphInertiaZeroProperty := by
  intro p hp X p2 A X' A' n R P e e' k k' d μ d' ⟨he, mt, sj, _, zm, zf', ⟨c, ev⟩, fx⟩ η N le zη iw j
  have z' := ((lm p X' p2 A').1 _ _).2 (zf' j).1
  have he' := (Lz_and_norm_le_and_Sz_of_Zo p2 (zf' j).1).1.2.2.1
  have su x : ∃ s ∈ R, s.1 ∈ A.J ∧ s.2 ∈ A'.J ∧ e s.1 = x ∧ e' s.2 = x := by
    obtain ⟨s, a, b⟩ : ∃ s ∈ A.J, e s = x := (sj x).elim fun s b => (em _).elim (fun a => ⟨s, a, b⟩) fun a => ⟨1, one_mem _, (map_one_eq_zero_of_hom he).trans ((he.2.1 s a).symm.trans b)⟩
    obtain ⟨s', r⟩ := P.su.1 s a
    exact ⟨_, r, a, ((P.nm _ r).2.2.1 (res_eq_one_of_mem_J a)).2, b, (mt _ r a).symm.trans b⟩
  choose O o1 o2 o3 using fun i => exists_nhds_isInertiaFixingClasses p2 vn (Q := R.map (MonoidHom.fst _ _)) (P.nr.1.imp fun S a => ⟨a.1, fun s m ⟨_, ⟨g, u, e⟩, q⟩ => (a.2 s m ⟨g, u, (congrArg _ e).trans q⟩).elim fun x v => ⟨_, v, rfl⟩⟩)
    (by rintro _ ⟨g, u, rfl⟩ q; exact ((P.nm g u).2.2.1 q).1) (zero_family_single zm i) (fx i).1 sj zη
  obtain ⟨O', o1', o2', o3'⟩ := exists_nhds_isInertiaFixingClasses p2 vn (Q := R.map (MonoidHom.snd _ _)) (P.nr.2.imp fun S a => ⟨a.1, fun s m ⟨_, ⟨g, u, e⟩, q⟩ => (a.2 s m ⟨g, u, (congrArg _ e).trans q⟩).elim fun x v => ⟨_, v, rfl⟩⟩)
    (by rintro _ ⟨g, u, rfl⟩; exact (P.nm g u).2.2.2) z' (hp.out.two_le.lt_of_ne' p2) (fun x => (su x).elim fun s a => ⟨s.2, a.2.2.2.2⟩) zη
  obtain ⟨W, l, w, h1⟩ := mem_nhds_iff.1 (inter_mem (iInter_mem.2 o1) o1')
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one w h1
  let H := N ⊓ (V.1.1.comap (X.res.comp (MonoidHom.fst _ _)) ⊓ V.1.1.comap (X'.res.comp (MonoidHom.snd _ _)))
  have ix : H.relIndex N ≠ 0 := by
    rw [Subgroup.inf_relIndex_left]; exact Subgroup.relIndex_inf_ne_zero (by rw [Subgroup.relIndex_comap]; exact openSubgroup_relIndex_ne_zero _ _) (by rw [Subgroup.relIndex_comap]; exact openSubgroup_relIndex_ne_zero _ _)
  have m1 (g : H) i : X.res g.1.1 ∈ O i := Set.mem_iInter.1 (l (hV g.2.2.1)).1 i
  choose β hβ using fun i (g : H) => o2 i g.1.1 ⟨_, le g.2.1, rfl⟩ (m1 g i) (iw _ g.2.1).1
  choose α hα using fun g : H => o2' g.1.2 ⟨_, le g.2.1, rfl⟩ (l (hV g.2.2.2)).2 (iw _ g.2.1).2
  have V1 i := (vn p X p2 A η e _ _ zη (zero_family_single zm i)).1.2
  have V2 := (vn p X' p2 A' η e' _ _ zη z').1.2
  let a : H →* Multiplicative ℤ_[p] := .mk' α fun g g' => (V2 _ _ _ _ (iw _ (g * g').2.1).2 (iw _ (g * g').2.1).2 (hα _) (V2 _ _ _ _ (iw _ g.2.1).2 (iw _ g'.2.1).2 (hα g) (hα g')).1).2 rfl
  let b i : H →* Multiplicative ℤ_[p] := .mk' (β i) fun g g' => (V1 i _ _ _ _ (iw _ (g * g').2.1).1 (iw _ (g * g').2.1).1 (hβ i _) (V1 i _ _ _ _ (iw _ g.2.1).1 (iw _ g'.2.1).1 (hβ i g) (hβ i g')).1).2 rfl
  obtain ⟨q, q1, q2, un⟩ := un p p2
  obtain ⟨i, o⟩ := exists_eventually_mem_of_finite_cover (fun i => a.eqLocus (b i)) fun g => (frequently_exists.1 (((eventually_all.2 o3).and o3').mono fun m ⟨A1, v', v1', _, v3'⟩ => show ∃ i, (p : ℤ_[p]) ^ (m + 1) ∣ α g - β i g by
      choose v v1 v2 v3 using A1
      have x := Hm_pgC_comp_of_Hz he m
      have x' := Hm_pgC_comp_of_Hz he' m
      obtain ⟨K, k1, k2⟩ := x'.2.2 {0} rfl
      obtain ⟨U', u1, u2⟩ := (levelsRanksParameters_holds p X' p2 A').1 ⟨⟨⟨{s ∈ A'.J | (pgC p m ∘ e') s = 0}, fun a c => ⟨mul_mem a.1 c.1, by rw [x'.1 _ a.1 _ c.1, a.2, c.2, add_zero]⟩⟩, one_mem _, map_one_eq_zero_of_hom x'⟩, fun a => ⟨inv_mem a.1, by rw [vertexHom_map_inv x' a.1, a.2, neg_zero]⟩⟩
        (l1_up k1 (fun s a => ⟨k1.1 a, k2 s a⟩) fun s a => a.1)
      replace u2 s : s ∈ U'.J ↔ s ∈ A'.J ∧ (pgC p m ∘ e') s = 0 := u2 ▸ Iff.rfl
      obtain ⟨U, R₁, lv, w₁, -, r1, -⟩ := (sh p X p2 A X' A' n R P).2 U' u1
      obtain ⟨o, o1, o2, o3, o4, o5⟩ := su 1
      choose u y1 y2 y3 y4 y5 using fun i => su (β i g)
      obtain ⟨t, -, -, t3, -, t5⟩ := su (α g)
      obtain ⟨i1, i2⟩ := iw _ g.2.1
      obtain ⟨i, r⟩ := finiteKernelProperty_of u3_of p X' p2 A' U' q _ _ o.2 1 (fun _ => v') q1 (fun h => q2 ((Nat.prime_dvd_prime_iff_eq q1 hp.out).1 (q1.dvd_of_dvd_pow (n := m + 1) h))) x' u1 u2 o3 ((congrArg _ o5).trans (map_one _)) (fun _ => ⟨v1', fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩)
        g.1.2 0 k (fun i => (u i).2) t.2 t3 ⟨i2.1, i2.2.1, congrArg (pgC p m ∘ ·) i2.2.2.2.1⟩ (v3' _ ⟨_, le g.2.1, rfl⟩ (l (hV g.2.2.2)).2 i2 _ (hα g) _ t3 t5) y3 (Kil_snd_of_Kil_fst sh p2 P lv w₁ r1 o1 (le g.2.1) y1
          (un X A U _ m _ o.1 k v μ c P.hy.2.2 rfl x lv.1 (fun s => (and_iff_right_of_imp fun a => lv.1.1.1 a).symm.trans (and_congr_right fun a => (P.su.1 s a).elim fun s' r => by
            rw [lv.2.2 _ r a, u2, and_iff_right ((P.nm _ r).2.2.1 (res_eq_one_of_mem_J a)).2, Function.comp, Function.comp, mt _ r a])) o2 ((congrArg _ o4).trans (map_one _))
            (fun i => ⟨(zm i).1.2.2.1, (fx i).1, v1 i, fun i' s a W b c => (zm i).2 i' s a W (v2 i b) (v2 i' c)⟩) ev g.1.1 _ ⟨i1.1, i1.2.1, congrArg (pgC p m ∘ ·) i1.2.2.2.1⟩
            fun i => ⟨y2 i, v3 i _ ⟨_, le g.2.1, rfl⟩ (m1 g i) i1 _ (hβ i g) _ (y2 i) (y4 i)⟩))
      exact ⟨i, eq_iff_prime_pow_succ_dvd_sub.1 (t5 ▸ y5 i ▸ r)⟩).frequently).imp fun i f => show α g = β i g from sub_eq_zero.1 (PadicInt.ext_of_toZModPow.1 fun m => (f.and_eventually (eventually_ge_atTop m)).exists.elim fun m' h =>
        ((PadicInt.ker_toZModPow m).ge (Ideal.mem_span_singleton.2 ((pow_dvd_pow _ (h.2.trans m'.le_succ)).trans h.1))).trans (map_zero _).symm : α g - β i g = 0)
  obtain ⟨N₁, a1, a2, t⟩ := eventually_finiteIndexSubgroupFilter_of_le inf_le_left ix o
  exact ⟨i, N₁, a1, a2, fun g m => (t g m).elim fun u r => ⟨_, hβ i ⟨g, u⟩, (show α ⟨g, u⟩ = β i ⟨g, u⟩ from r) ▸ hα ⟨g, u⟩⟩⟩
end ProPGrothendieck.CurvesOverTowers
