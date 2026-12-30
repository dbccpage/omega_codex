import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.LogarithmOfProduct

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.D
open Module Filter AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.VirtuallySolubleAction Multiplicative Finset
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical Matrix
variable {p : ℕ} [hp : Fact p.Prime] {h k : ℕ} {ev : Pt p h} {e : Pt p h → ℂ_[p]}
variable {G : Type} [Group G] [TopologicalSpace G] {W : GermWeightData p G} {g : G →* (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] Fin h → ℤ_[p]} {σ : G →* RingAut (padicIntMvPowerSeries p h)} {D : CharacterVariety.DerivationFamily p h} {Y : Type} {δ : Y → padicIntMvPowerSeries p h} {B : Submodule ℤ_[p] (Fin h → ℤ_[p])}
theorem IsWeightOneDiscAction.cm (a : IsWeightOneDiscAction W g σ) (d : CharacterVariety.IsInvariantDerivation D) (e f) (l : List _) : l.foldr (D ·) (σ e f) = σ e ((l.map (· ∘ₗ (g e).toLinearMap)).foldr (D ·) f) := by
  have c := ((a 0).2.2 e).1
  have s (r : ℤ_[p]) f : σ e (r • f) = r • σ e f := PadicInt.denseRange_natCast.induction_on r (by
    simp only [MvPowerSeries.smul_eq_C_mul]; exact isClosed_eq (c.comp (MvPowerSeries.WithPiTopology.continuous_C.mul continuous_const)) (MvPowerSeries.WithPiTopology.continuous_C.mul continuous_const)) fun n => by simp [Nat.cast_smul_eq_nsmul]
  let S : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] padicIntMvPowerSeries p h := ⟨σ e, s⟩
  have k x f : D x (σ e f) = σ e (D (x ∘ₗ (g e).toLinearMap) f) := (eq_top_of_isClosed_of_groupElement_mem (LinearMap.eqLocus ((D x).toLinearMap ∘ₗ S) (S ∘ₗ (D (x ∘ₗ (g e).toLinearMap)).toLinearMap)) (isClosed_eq ((d _).1.comp c) (c.comp (d _).1)) fun b =>
    show D x (σ e _) = σ e (D _ _) by rw [((a b).2.2 e).2, (d _).2, (d _).2, s, ((a b).2.2 e).2]; rfl).ge (Submodule.mem_top (x := f))
  exact l.rec rfl fun x l i => by rw [List.foldr_cons, i, k]; rfl
theorem HasOrderAlong.ld {i} (j : HasOrderAlong δ D B ev i) {l : List _} (o : ∀ x ∈ l, B ≤ LinearMap.ker x) (q : l.length ≤ i) (u y) : ev (l.foldr (D ·) (u * δ y)) = ev u * ev (l.foldr (D ·) (δ y)) := ev_foldr_mul_of_shorter_eq_zero u fun l' a b => j l' y (fun x m => o x (a m)) (b.trans_le q)
theorem HasOrderAlong.ex {i} (j : HasOrderAlong δ D B ev i) (n : ¬ HasOrderAlong δ D B ev (i + 1)) : ∃ (l : List _) (y : _), (∀ x ∈ l, B ≤ LinearMap.ker x) ∧ l.length = i ∧ ev (l.foldr (D ·) (δ y)) ≠ 0 := by
  obtain ⟨l, y, a, b, c⟩ := by simpa only [HasOrderAlong, not_forall] using n
  exact ⟨l, y, a, by_contra fun o => c (j l y a (by omega)), c⟩
theorem exists_exact_order_of_not_hasOrderAlong {d} (n : ¬ HasOrderAlong δ D B ev d) : ∃ i < d, HasOrderAlong δ D B ev i ∧ ¬ HasOrderAlong δ D B ev (i + 1) := by
  induction' d with d i
  exacts [(n fun _ _ _ => nofun).elim, (em _).elim (⟨d, d.lt_succ_self, ·, n⟩) fun o => (i o).imp fun _ => .imp_left Nat.lt_succ_of_lt]
theorem lt_holds : MultiplierAtPoint := fun p _ h G _ _ _ W g σ D a d Y _ A δ c B ev i w m s st t lw j n => by
  obtain ⟨l, y, o, rfl, z⟩ := j.ex n
  have ce := t.choose_spec.1
  have : IsTorsionFree ℤ_[p] ((Fin h → ℤ_[p]) ⧸ B) := .of_smul_eq_zero fun r x q => or_iff_not_imp_left.2 fun r0 => by
    obtain ⟨x, rfl⟩ := B.mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero B).2 (mem_of_smul_mem_of_saturated s r0 ((Submodule.Quotient.mk_eq_zero B).1 q))
  let b := Free.chooseBasis ℤ_[p] ((Fin h → ℤ_[p]) ⧸ B)
  choose v hv using fun m => B.mkQ_surjective (b m)
  have ex (x : Dual ℤ_[p] _) (q : B ≤ LinearMap.ker x) : x = ∑ m, x (v m) • b.coord m ∘ₗ B.mkQ := LinearMap.ext fun u => by
    simpa [← hv, mul_comm] using congrArg (B.liftQ x q) (b.sum_repr (B.mkQ u)).symm
  have K (l₂ : List _) : ∀ l₁ : List _, (∀ x ∈ l₁ ++ l₂, B ≤ LinearMap.ker x) → (l₁ ++ l₂).length = l.length → (fun e => ∑ z, ev (A e y z * (l₁ ++ l₂.map (· ∘ₗ (g e).toLinearMap)).foldr (D ·) (δ z))) ∈ W.C (l₂.length + w) := by
    induction' l₂ with x l₂ i <;> intro l₁ q r
    · simpa using lw B _ y q (r ▸ j)
    rw [List.length_cons, Nat.cast_succ, add_comm _ (1 : ℤ), add_assoc]
    convert GermWeightData.sum fun m => GermWeightData.mul (GermWeightData.sum fun k => GermWeightData.sm (zC p (x (Pi.single k 1))) ((a (v m)).2.1 k)) (i (l₁ ++ [b.coord m ∘ₗ B.mkQ]) (by
      simp only [List.forall_mem_append, List.forall_mem_cons] at q ⊢; exact ⟨⟨q.1, B.ker_mkQ.ge.trans (LinearMap.ker_le_ker_comp ..), by simp⟩, q.2.2⟩) (by simpa using r)) using 2 with e
    simp only [mul_sum, List.map_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
    refine (sum_congr rfl fun z _ => ?_).trans sum_comm
    generalize List.foldr _ (δ z) _ = f
    let T : Dual ℤ_[p] (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] padicIntMvPowerSeries p h := LinearMap.mulLeft _ (A e y z) ∘ₗ jtL (D := D) l₁ ∘ₗ ⟨⟨fun x => D x f, by simp⟩, by simp⟩
    refine (congrArg (ev <| T ·) (ex (x ∘ₗ (g e).toLinearMap) fun u k => q x (by simp) (st e u k))).trans ?_
    simp only [map_sum, map_smul, continuous_eval_smul ce, ← map_mul (zC p)]
    exact sum_congr rfl fun m _ => congrArg₂ _ ((congrArg _ (DFunLike.congr_fun (dual_eq_sum_smul_proj x) _)).trans (by simp)) rfl
  refine GermWeightData.cg (add_comm w _ ▸ GermWeightData.sm (ev (l.foldr (D ·) (δ y)))⁻¹ (K l [] o rfl)) ((a.nr t).mono fun e q => (inv_mul_eq_iff_eq_mul₀ z).2 ?_)
  have cm l' z : ev (List.foldr (D ·) (σ e (δ z)) l') = _ := (congrArg ev (a.cm d e _ l')).trans (DFunLike.congr_fun q _)
  have j' : HasOrderAlong (σ e ∘ δ) D B ev l.length := fun l' z u r => (cm l' z).trans (j _ z (List.forall_mem_map.2 fun x k b' o => u x k (st e b' o)) (by simpa))
  rw [mul_comm, Function.comp, ← j.ld o le_rfl, show c e * δ y = _ from (congrFun (m.2 e).1 y).symm]
  exact .symm ((congrArg ev (map_sum (jtL (D := D) l) ..)).trans ((map_sum ..).trans (sum_congr rfl fun z _ => (j'.ld o le_rfl ..).trans ((congrArg _ (cm l z)).trans (map_mul ..).symm))))
omit [TopologicalSpace G] in
theorem IsLineMultiplier.un [Fintype Y] {A c} (m : IsLineMultiplier σ A δ c) (e) : IsUnit (c e) := .of_mul_eq_one _ (((m.2 e).2 e⁻¹).symm.trans (by simp [m.1]))
theorem IsLineMultiplier.uq [Fintype Y] {A c} (m : IsLineMultiplier σ A δ c) (a : IsWeightOneDiscAction W g σ) (l : IsPointOfLevel ev 0) {v w} : ev ∘ c ∈ W.C v → ev ∘ c ∈ W.C w → v = w :=
  W.uq ⟨⟨ev ∘ c, by simp [m.1]⟩, fun e e' => (congrArg ev ((m.2 e).2 e')).trans ((map_mul ..).trans (congrArg _ (DFunLike.congr_fun ((level_zero_iff_constantCoeff.1 (a.lv l e)).trans (level_zero_iff_constantCoeff.1 l).symm) _)))⟩
theorem cc_holds : AbstractCountingTheorem := fun p hp h G _ _ _ W g σ D a d Y _ A δ c w k j _ m pv hj H => by
  have lt := fun B ev i w => lt_holds p h G W g σ D a d Y A δ c B ev i w m
  obtain ⟨z1, z2⟩ := boundedOrderPrimitiveZeros_holds p h Y δ D d
  obtain ⟨b, z1⟩ := z1 fun o => not_isUnit_zero (pv 0 (by simp [o]))
  choose! o o1 o2 o3 using fun ev t => exists_exact_order_of_not_hasOrderAlong (z1 ev t)
  have le ev (t : Tq ev) : j ev ≤ o ev := by_contra fun n => o3 ev t fun l y u r => (H ev t).2 l y u (by omega)
  have wt ev (t : Tq ev) : ev ∘ c ∈ W.C (w + (o ev - j ev : ℕ)) := by convert lt ⊥ ev _ _ saturated_bot₂ (by simp) t (H ev t).1 (o2 ev t) (o3 ev t) using 2; have := le ev t; omega
  have eq ev (t : Tq ev) : o ev = j ev := by_contra fun ne => by
    obtain ⟨lg, s, la, l0, L, q⟩ := W.ok.2.2
    obtain ⟨r, u⟩ := (padicDiscLemma_holds p h _ lg (m.un s) L).sm
    obtain ⟨F, f1, -, f2⟩ := flatsOfSet_holds p h {ev | ev ∘ δ = 0}
    choose C hC using (proTwoSectionsEllipticCurve_holds₅ p h).2
    have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.1.one_lt
    obtain ⟨n, x, l⟩ := ((((tendsto_pow_atTop_atTop_of_one_lt p1).const_mul_atTop (norm_pos_iff.2 l0)).eventually_gt_atTop ((|r| + ‖la‖) * (b * ∑ w ∈ F, C w : ℕ))).and (eventually_ge_atTop t.choose)).exists
    obtain ⟨S, s1, s2, -⟩ := exists_level_points_card_norm_sum_le p h n
    have pr (T : Finset (Pt p h)) : T ⊆ S → (fun e => ∏ v ∈ T, v (c e)) ∈ W.C (#T * w + (∑ v ∈ T, (o v - j v) : ℕ)) := T.induction_on (fun _ => by simpa [Pi.one_def] using W.ok.1) fun v T n' i r => by
      convert GermWeightData.mul (wt v ⟨n, (s1 v).1 (r (mem_insert_self ..))⟩) (i ((subset_insert ..).trans r)) using 2 <;> simp [n']; ring
    replace q := q _ ⟨⟨fun e => ∏ v ∈ S, v (c e), by simp [m.1]⟩, fun e e' => by
      simp only [(m.2 e).2, map_mul, prod_mul_distrib]
      exact congrArg _ (prod_nbij' (·.comp (σ e)) (·.comp (σ e⁻¹)) (fun v r => (s1 _).2 (a.lv ((s1 _).1 r) _)) (fun v r => (s1 _).2 (a.lv ((s1 _).1 r) _)) (fun v _ => by ext; simp) (fun v _ => by ext; simp) fun _ _ => rfl)⟩ (pr S subset_rfl)
    generalize hN : ∑ v ∈ S, (o v - j v) = N at q
    have N0 : N ≠ 0 := fun z => ne (by have := sum_eq_zero_iff.1 (hN.trans z) ev ((s1 _).2 (level_mono_of_le t.choose_spec l)); have := le ev t; omega)
    have N1 : N * (p ^ n * p ^ n) ≤ (b * ∑ w ∈ F, C w) * p ^ (h * n) := by
      have : N ≤ ∑ w ∈ F, #(S.filter (IsTorsionPointOnFlat w.2 w.1)) * b := by
        rw [← hN, ← sum_mul, ← sum_filter_ne_zero]
        exact (sum_le_card_nsmul _ _ b fun v r => (Nat.sub_le ..).trans (o1 v ⟨n, (s1 _).1 (mem_filter.1 r).1⟩).le).trans (Nat.mul_le_mul_right _ ((card_le_card fun v r => have t : Tq v := ⟨n, (s1 _).1 (mem_filter.1 r).1⟩
          mem_biUnion.2 ((f1 v (funext fun y => o2 v t [] y (by simp) (by have := (mem_filter.1 r).2; simp; omega)) t).imp fun _ => .imp_right fun y => mem_filter.2 ⟨(mem_filter.1 r).1, y⟩)).trans card_biUnion_le))
      refine (Nat.mul_le_mul_right _ this).trans ?_
      rw [mul_assoc, sum_mul, sum_mul, mul_sum]
      refine sum_le_sum fun w r => ((mul_right_comm ..).trans (mul_comm ..)).trans_le (Nat.mul_le_mul_left _ (.trans (Nat.mul_le_mul (by simp [← s1, ← Set.ncard_coe_finset]) ?_) (hC w n)))
      rw [← pow_add, ← two_mul]; exact Nat.pow_le_pow_right hp.1.pos (Nat.mul_le_mul_right n ((z2 w (f2 w r).1).2 pv))
    replace u := u n 0 S s1
    simp only [groupElement_zero, map_one, mul_one, one_mul, ← (lg_prod_of_norm_eq_one L S _ fun v r => norm_eval_eq_one_of_isUnit ((s1 v).1 r).1 (m.un s)).1] at u
    have N2 : ‖(N : ℂ_[p])‖ * ‖la‖ * p ^ (h * n) ≤ (|r| + ‖la‖) * p ^ n := by
      have y : ‖(#S * w * la : ℂ_[p])‖ * p ^ (h * n) ≤ ‖la‖ := by
        rw [s2, mul_assoc, norm_mul, mul_right_comm, Nat.cast_pow, norm_pow, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_prime₄, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one ..)
      rw [← norm_mul, show N * la = lg (∏ v ∈ S, v (c s)) - #S * w * la by rw [show lg (∏ v ∈ S, v (c s)) = _ from q]; push_cast; ring, add_mul]
      exact (mul_le_mul_of_nonneg_right (norm_sub_le ..) (by positivity)).trans ((add_mul ..).trans_le (add_le_add (u.trans (by gcongr; exact le_abs_self _)) (y.trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ p1.le)))))
    refine x.not_ge (le_of_mul_le_mul_right ?_ (show (0 : ℝ) < p ^ n * p ^ (h * n) by positivity))
    linear_combination mul_le_mul N2 (show (N : ℝ) * (p ^ n * p ^ n) ≤ (b * ∑ w ∈ F, C w : ℕ) * p ^ (h * n) by exact_mod_cast N1) (by positivity) (by positivity) + (‖la‖ * p ^ n * (p ^ n * p ^ (h * n))) * one_le_norm_natCast_mul₂ (p := p) N0
  replace wt ev (t : Tq ev) : ev ∘ c ∈ W.C w := by simpa [eq ev t] using wt ev t
  refine fun ev t => ⟨wt ev t, eq ev t ▸ o3 ev t, fun l B n s st => ?_⟩
  obtain ⟨x, n⟩ := not_forall.1 (mt Submodule.eq_top_iff'.2 n)
  obtain ⟨v, f, r⟩ := ((jet_statement_holds p h).2 D B ev d s t).1 {x} (by simpa)
  obtain ⟨u, y, -, u0, z⟩ := (o2 v f.1).ex (o3 v f.1)
  rw [eq v f.1, hj, if_neg fun l => r x (by simp) (by simpa using l.2 x), List.length_eq_zero_iff] at u0
  obtain ⟨u, u1, u2⟩ := (exists_flat_nonvanishing d s t f (u0 ▸ z :)).1
  obtain ⟨i, -, i1, i2⟩ := exists_exact_order_of_not_hasOrderAlong (δ := δ) fun q => u2 (q u y u1 u.length.lt_succ_self)
  have := m.uq a l (lt B ev i _ s st t (H ev t).1 i1 i2) (wt ev t)
  rwa [show k = i by rw [hj, if_pos l] at this; omega]
end ProPGrothendieck.MonodromyTensorLemmas.D
