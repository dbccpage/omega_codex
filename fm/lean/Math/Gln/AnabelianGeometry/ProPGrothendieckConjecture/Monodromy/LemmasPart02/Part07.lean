import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Part05

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.D
open Module Filter AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.VirtuallySolubleAction Multiplicative Finset
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical Matrix
variable {p : ℕ} [hp : Fact p.Prime] {h k : ℕ} {ev : Pt p h} {e : Pt p h → ℂ_[p]}
theorem exists_finsupp_norm_le_sum_eq {I T : Type} (s : Finset I) (y : I → T) (z : I → ℂ_[p]) {r : ℝ} (o : 0 ≤ r) (b : ∀ i, ‖z i‖ ≤ r) : ∃ a : T →₀ ℂ_[p], (∀ t, ‖a t‖ ≤ r) ∧ ∀ φ : T → ℂ_[p], (a.sum fun t c => c * φ t) = ∑ i ∈ s, z i * φ (y i) :=
  ⟨∑ i ∈ s, .single (y i) (z i), fun t => by rw [Finsupp.finsetSum_apply]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg o fun i _ => by rw [Finsupp.single_apply]; split_ifs <;> simp [*],
    fun φ => (map_sum (Finsupp.linearCombination ℂ_[p] φ) _ s).trans (by simp)⟩
theorem one_le_norm_natCast_mul₂ {N : ℕ} (o : N ≠ 0) : 1 ≤ ‖(N : ℂ_[p])‖ * N := by
  obtain ⟨v, m, n, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd o p hp.1.ne_one
  rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Nat.cast_mul, Nat.cast_mul, norm_mul, Padic.norm_natCast_eq_one_iff.2 (hp.1.coprime_iff_not_dvd.2 n), mul_one, Nat.cast_pow, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow,
    inv_mul_cancel_left₀ (by simp [hp.1.ne_zero])]
  exact Nat.one_le_cast.2 (Nat.pos_of_ne_zero (right_ne_zero_of_mul o))
theorem point_ext_groupLike {v : Pt p h} (c : Continuous ev) (c' : Continuous v) (q : ∀ a, ev (th p a) = v (th p a)) : ev = v := IR.continuous_eval_mvPowerSeries_ext c c' fun i => by simpa [groupElement_single_eq_one_add_X] using q (Pi.single i 1)
theorem level_zero_iff_constantCoeff : IsPointOfLevel ev 0 ↔ ev = (zC p).comp MvPowerSeries.constantCoeff := have c := (AddMonoidHomClass.isometry_of_norm _ (SenTheoryCharts.norm_zC₂ (p := p))).continuous.comp (MvPowerSeries.WithPiTopology.continuous_constantCoeff (σ := Fin h) ℤ_[p])
  ⟨fun l => IR.continuous_eval_mvPowerSeries_ext l.1 c fun i => by simpa [groupElement_single_eq_one_add_X] using l.2 (Pi.single i 1), fun q => q ▸ lv_of_one_add_X_pow_eq_one c (by simp)⟩
theorem exists_level_points_on_flat {n} (l : IsPointOfLevel ev n) (B : Submodule ℤ_[p] (Fin h → ℤ_[p])) {N} (q : N = B.toAddSubgroup ⊔ primePowMultiples p _ n) : N.index ≠ 0 ∧ (∀ v, IsPointOfLevel v n → IsTorsionPointOnFlat ev B v → ∀ a ∈ N, v (th p a) = ev (th p a)) ∧ ∃ S : Finset (Pt p h), (∀ v, v ∈ S ↔ IsPointOfLevel v n ∧ IsTorsionPointOnFlat ev B v) ∧ #S = N.index ∧
    ∀ y, ∑ v ∈ S, v (th p y) = ev (th p y) * if y ∈ N then (N.index : ℂ_[p]) else 0 := by
  have i : N.index ≠ 0 := ne_zero_of_dvd_ne_zero ((index_primePowMultiples n).trans_ne (pow_ne_zero _ hp.1.ne_zero)) (AddSubgroup.index_dvd_of_le (le_sup_right.trans q.ge))
  have a v (m : IsPointOfLevel v n) (f : IsTorsionPointOnFlat ev B v) : ∀ a ∈ N, v (th p a) = ev (th p a) := fun x o => by
    obtain ⟨b, r, _, ⟨y, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 (q.le o)
    rw [LinearMap.lsmul_apply, groupElement_add, map_mul, map_mul, ev_th_prime_pow_smul, ev_th_prime_pow_smul, l.2, m.2, f.2 b r]
  obtain ⟨F, e⟩ : ∃ F : Pt p h → Multiplicative _ →* ℂ_[p], ∀ v a, F v (ofAdd a) = v (th p a) := ⟨(·.toMonoidHom.comp (ktH p h)), fun _ _ => rfl⟩
  obtain ⟨S, s1, s2, s3⟩ := exists_character_sum_eq_index N.toSubgroup i (F ev)
  replace s1 ψ : ψ ∈ S ↔ ∀ a ∈ N, ψ (ofAdd a) = ev (th p a) := by simp only [s1, ← e]; rfl
  have b : Set.BijOn F {v | IsPointOfLevel v n ∧ IsTorsionPointOnFlat ev B v} S := ⟨fun v m => (s1 _).2 fun x o => (e ..).trans (a v m.1 m.2 x o), fun v m v' m' r => point_ext_groupLike m.1.1 m'.1.1 fun a => by rw [← e, r, e], fun ψ m => by
    obtain ⟨v, ⟨u, w⟩, -⟩ := existsUnique_point_of_character (n := n) ψ (MonoidHom.ext (ofAdd.surjective.forall.2 fun y => by
      rw [MonoidHom.pow_apply, ← map_pow, ← ofAdd_nsmul, (s1 _).1 m _ (q.ge (AddSubgroup.mem_sup_right ⟨y, by simp [← Nat.cast_smul_eq_nsmul ℤ_[p]]⟩)), groupElement_nsmul, map_pow, l.2]; rfl))
    exact ⟨v, ⟨u, ⟨n, u⟩, fun b o => (w b).trans ((s1 _).1 m _ (q.ge (AddSubgroup.mem_sup_left o)))⟩, MonoidHom.ext (ofAdd.surjective.forall.2 fun y => (e ..).trans (w y))⟩⟩
  have f := S.finite_toSet.of_injOn b.1 b.2.1
  rw [← f.coe_toFinset] at b
  exact ⟨i, a, f.toFinset, by simp, (card_nbij _ b.1 b.2.1 b.2.2).trans s2, fun y => (sum_nbij _ b.1 b.2.1 b.2.2 fun v _ => (e v y).symm).trans ((s3 (ofAdd y)).trans (by rw [e]; rfl))⟩
variable (p h) in
theorem exists_level_points_card_norm_sum_le (n) : ∃ S : Finset (Pt p h), (∀ v, v ∈ S ↔ IsPointOfLevel v n) ∧ #S = p ^ (h * n) ∧ ∀ y, ‖∑ v ∈ S, v (th p y)‖ * p ^ (h * n) ≤ 1 := by
  have l := level_mono_of_le ((level_zero_iff_constantCoeff (p := p) (h := h)).2 rfl) n.zero_le
  obtain ⟨-, -, S, a, b, c⟩ := exists_level_points_on_flat l ⊥ (bot_sup_eq _).symm
  rw [index_primePowMultiples, finrank_fin_fun, mul_comm] at b c
  refine ⟨S, fun v => (a v).trans (and_iff_left_of_imp fun m => ⟨⟨n, m⟩, by simp +contextual [groupElement_zero]⟩), b, fun y => ?_⟩
  rw [c, norm_mul, mul_assoc]
  exact mul_le_one₀ (norm_le_one_of_continuous_ringHom l.1 _) (by positivity) (by split_ifs <;> simp [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_prime₄, hp.1.ne_zero])
theorem nonneg_of_finsupp_norm_le {c : ℝ} {T : Type} [Zero T] {a : T →₀ ℂ_[p]} (b : ∀ y, ‖a y‖ ≤ c) : 0 ≤ c := (norm_nonneg _).trans (b 0)
theorem IsOfOrderOnPoints.sm (o : IsOfOrderOnPoints k e) : ∃ c : ℝ, ∀ n y (S : Finset (Pt p h)), (∀ v, v ∈ S ↔ IsPointOfLevel v n) → ‖∑ v ∈ S, e v * v (th p y)‖ * p ^ (h * n) ≤ c * p ^ (k * n) := o.imp fun c o n y S s => by
  obtain ⟨a, b, q⟩ := o n
  obtain ⟨T, t, -, u⟩ := exists_level_points_card_norm_sum_le p h n
  obtain rfl : S = T := Finset.ext fun v => (s v).trans (t v).symm
  rw [sum_congr rfl fun v m => by rw [q v ((s v).1 m), Finsupp.sum, sum_mul], sum_comm, ← le_div_iff₀ (by have := hp.1.pos; positivity)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg (nonneg_of_finsupp_norm_le b) (by positivity)) fun z _ => (le_div_iff₀ (by have := hp.1.pos; positivity)).2 ?_
  simp only [mul_assoc, ← map_mul, ← groupElement_add, ← mul_sum, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (u _)).trans (b z)
theorem IsOfOrderOnPoints.mul {k' e'} (o : IsOfOrderOnPoints k e) (o' : IsOfOrderOnPoints k' e') : IsOfOrderOnPoints (k + k') (e * e') := o.elim fun c o => o'.elim fun c' o' => ⟨c * c', fun n => by
  obtain ⟨a, b, q⟩ := o n
  obtain ⟨a', b', q'⟩ := o' n
  rw [add_mul, pow_add, mul_mul_mul_comm]
  exact (exists_finsupp_norm_le_sum_eq (a.support ×ˢ a'.support) (fun z => z.1 + z.2) (fun z => a z.1 * a' z.2) (mul_nonneg (nonneg_of_finsupp_norm_le b) (nonneg_of_finsupp_norm_le b')) fun z => (norm_mul ..).trans_le (mul_le_mul (b _) (b' _) (norm_nonneg _) (nonneg_of_finsupp_norm_le b))).imp fun s r => ⟨r.1, fun v l => by
    simp only [r.2, Pi.mul_apply, q v l, q' v l, sum_product, groupElement_add, map_mul, mul_mul_mul_comm (a _) (a' _), ← sum_mul_sum]; rfl⟩⟩
theorem vanishingOrderOperations_holds : VanishingOrderOperations := fun p hp h k e => ⟨.imp fun c o n => by
    obtain ⟨F, b, q⟩ := o n
    choose a r using fun f => (existsUnique_coeffs_eval_eq_finsum (p := p) (h := h) n f).exists
    exact (exists_finsupp_norm_le_sum_eq (F.support ×ˢ univ) (fun z i => ((z.2 i).val : ℤ_[p])) (fun z => F z.1 * zC p (a z.1 z.2)) (nonneg_of_finsupp_norm_le b) fun z => (norm_mul ..).trans_le ((mul_le_of_le_one_right (norm_nonneg _) ((SenTheoryCharts.norm_zC₂ _).trans_le (PadicInt.norm_le_one _))).trans (b _))).imp fun s t => ⟨t.1, fun v l => by
      rw [t.2, q v l, sum_product]; exact sum_congr rfl fun f _ => by beta_reduce; rw [r f v l, finsum_eq_sum_of_fintype, mul_sum]; simp only [mul_assoc]⟩, fun o => ⟨fun k' e' o' => ⟨o.mul o', fun le => o.elim fun c o => o'.elim fun c' o' => ⟨c + |c'|, fun n => by
    obtain ⟨a, b, q⟩ := o n
    obtain ⟨a', b', q'⟩ := o' n
    exact ⟨a + a', fun y => (norm_add_le ..).trans ((add_le_add (b y) ((b' y).trans (by gcongr; exacts [le_abs_self _, Nat.one_le_cast.2 hp.1.pos]))).trans_eq (add_mul ..).symm), fun v l => by
      rw [Finsupp.sum_add_index' (by simp) fun _ _ _ => add_mul .., ← q v l, ← q' v l]; rfl⟩⟩⟩, o.sm.imp fun c o n => (exists_level_points_card_norm_sum_le p h n).elim fun S s => by
    simpa [groupElement_zero, ← s.1, finsum_mem_finset_eq_sum] using o n 0 S s.1, fun h' L π c q => o.imp fun c' o n => (o n).elim fun a b => (exists_finsupp_norm_le_sum_eq a.support L a (nonneg_of_finsupp_norm_le b.1) b.1).imp fun s t => ⟨t.1, fun v l => by
      beta_reduce; rw [t.2, b.2 _ ⟨l.1.comp c, fun y => by simpa [q] using l.2 _⟩]; simp [q, Finsupp.sum]⟩⟩⟩
theorem genusWeight_f (o : IsOfOrderOnPoints k e) (b c) : IsOfOrderOnPoints k fun v => e v * (v (th p b) - c) := o.mul (k' := 0) ⟨max 1 ‖c‖, fun n => (exists_finsupp_norm_le_sum_eq univ ![b, 0] ![1, -c] (by positivity) (by simp)).imp fun s t => ⟨t.1, fun v _ => by simp [t.2, groupElement_zero, sub_eq_add_neg]⟩⟩
theorem exists_index_mul_pow_le (B : Submodule ℤ_[p] (Fin h → ℤ_[p])) : ∃ c, ∀ n, (B.toAddSubgroup ⊔ primePowMultiples p _ n).index * p ^ (finrank ℤ_[p] B * n) ≤ c * p ^ (h * n) := by
  obtain ⟨m, o⟩ := eventually_atTop.1 (index_mul_pow_eq_relIndex_mul_pow_key (p := p) (L := B))
  refine ⟨_ + ∑ n ∈ range m, (B.toAddSubgroup ⊔ primePowMultiples p _ n).index * p ^ (finrank ℤ_[p] B * n), fun n => (le_or_gt m n).elim (fun l => ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.1.pos ((mul_comm ..).trans_le (Nat.mul_le_mul_left _ (Submodule.finrank_mono le_saturatedHull))))).trans_eq (o n l)).trans
    (Nat.mul_le_mul le_self_add (by simp [mul_comm]))) fun l => .trans (.trans ?_ le_add_self) (Nat.le_mul_of_pos_right _ (pow_pos hp.1.pos _))⟩
  exact single_le_sum (f := fun n => (B.toAddSubgroup ⊔ primePowMultiples p _ n).index * p ^ (finrank ℤ_[p] B * n)) (fun _ _ => Nat.zero_le _) (mem_range.2 l)
theorem proTwoSectionsEllipticCurve_holds₅ : PointsOfFlatLemma := fun p _ h => ⟨fun n => (exists_level_points_card_norm_sum_le p h n).elim fun S s => by simp [← s.1, s.2.1], fun w => (exists_index_mul_pow_le w.1).imp fun c o n => {ev | IsPointOfLevel ev n ∧ IsTorsionPointOnFlat w.2 w.1 ev}.eq_empty_or_nonempty.elim (fun z => by rw [z]; simp) fun ⟨v, l, f⟩ => by
  obtain ⟨-, -, S, a, b, -⟩ := exists_level_points_on_flat l w.1 rfl
  exact .trans (Nat.mul_le_mul_right _ ((Set.ncard_le_ncard (t := S) fun u m => (a u).2 ⟨m.1, m.2.1, fun b r => (m.2.2 b r).trans (f.2 b r).symm⟩).trans_eq (by simpa))) (o n)⟩
theorem eq_zero_of_support_in_flat_of_lt_finrank (o : IsOfOrderOnPoints k e) {B} (s : ∀ v, Tq v → e v ≠ 0 → IsTorsionPointOnFlat ev B v) (t : Tq ev) (r : k < finrank ℤ_[p] B) : e ev = 0 := by_contra fun z => by
  obtain ⟨c, o⟩ := o.sm
  obtain ⟨d, u⟩ := exists_index_mul_pow_le B
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.1.one_lt
  obtain ⟨n, a, l⟩ := ((((tendsto_pow_atTop_atTop_of_one_lt p1).const_mul_atTop (norm_pos_iff.2 z)).eventually_gt_atTop (c * d)).and (eventually_ge_atTop t.choose)).exists
  replace l := level_mono_of_le t.choose_spec l
  obtain ⟨S, s1, -⟩ := exists_level_points_card_norm_sum_le p h n
  replace u := u n
  generalize q : B.toAddSubgroup ⊔ primePowMultiples p _ n = N at u
  obtain ⟨i, j, -⟩ := exists_level_points_on_flat l B q.symm
  have := N.toSubgroup.fintypeOfIndexNeZero i
  have g : N.index * e ev = ∑ x : _ ⧸ N.toSubgroup, ev (th p (-x.out.toAdd)) * ∑ v ∈ S, e v * v (th p x.out.toAdd) := by
    have iv a : ev (th p (-a)) * ev (th p a) = 1 := by rw [← map_mul, ← groupElement_add, neg_add_cancel, groupElement_zero, map_one]
    simp only [mul_sum, mul_left_comm _ (e _)]
    rw [sum_comm, sum_eq_single_of_mem ev ((s1 _).2 l) fun v m n' => (em (e v = 0)).elim (by simp +contextual) fun y => ?_]
    · simp [iv, ← Nat.card_eq_fintype_card]; exact .inl rfl
    let f := QuotientGroup.lift N.toSubgroup ((ev.toMonoidHom.comp ((ktH p h).comp invMonoidHom)) * v.toMonoidHom.comp (ktH p h)) fun x o => (congrArg _ (j v ((s1 v).1 m) (s v ⟨n, (s1 v).1 m⟩ y) x o)).trans (iv x)
    rw [← mul_sum]
    exact mul_eq_zero_of_right _ ((sum_congr rfl fun x _ => congrArg f x.out_eq).trans (sum_hom_units_eq_zero f fun w => n' (point_ext_groupLike ((s1 v).1 m).1 l.1 fun a => mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (iv a)) ((DFunLike.congr_fun w (QuotientGroup.mk (ofAdd a))).trans (iv a).symm))))
  have c0 := (mul_nonneg (norm_nonneg _) (by positivity)).trans (o n 0 S s1)
  have b : ‖(N.index : ℂ_[p])‖ * ‖e ev‖ * p ^ (h * n) ≤ c * p ^ (k * n) := by
    rw [← norm_mul, g, ← le_div_iff₀ (by positivity)]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x _ => (norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_continuous_ringHom l.1 _)).trans ((le_div_iff₀ (by positivity)).2 (o n _ S s1)))
  have u' : (N.index : ℝ) * (p ^ (k * n) * p ^ n) ≤ d * p ^ (h * n) := by exact_mod_cast (Nat.mul_le_mul_left _ ((pow_add ..).symm.trans_le (Nat.pow_le_pow_right hp.1.pos ((Nat.succ_mul ..).symm.trans_le (Nat.mul_le_mul_right n r))))).trans u
  refine a.not_ge (le_of_mul_le_mul_right ?_ (show (0 : ℝ) < p ^ (k * n) * p ^ (h * n) by positivity))
  linear_combination mul_le_mul b u' (by positivity) c0 + (‖e ev‖ * p ^ n * (p ^ (k * n) * p ^ (h * n))) * one_le_norm_natCast_mul₂ (p := p) i
theorem or_holds : VanishingOrderProperty := fun p _ h k e S ev o s t r => by
  have A (S : Finset (FlatType₂ p h)) : ∀ e, IsOfOrderOnPoints k e → (∀ v, Tq v → e v ≠ 0 → ∃ w ∈ S, IsTorsionPointOnFlat w.2 w.1 v) → (∀ w ∈ S, k < finrank ℤ_[p] w.1) → ∀ v, Tq v → e v = 0 := S.induction_on (by simp +contextual) fun w S _ i e o s r v t => by_contra fun z => by
    have q u (t : Tq u) (z : e u ≠ 0) b (m : b ∈ w.1) : u (th p b) = w.2 (th p b) := sub_eq_zero.1 ((mul_eq_zero.1 (i _ (genusWeight_f o b _) (fun v t z => (s v t (left_ne_zero_of_mul z)).elim fun x y => ⟨x, mem_of_mem_insert_of_ne y.1 fun q =>
      right_ne_zero_of_mul z (sub_eq_zero.2 ((q ▸ y.2.2) b m)), y.2⟩) (fun x y => r x (mem_insert_of_mem y)) u t)).resolve_left z)
    exact z (eq_zero_of_support_in_flat_of_lt_finrank o (fun u a b => ⟨a, fun c m => (q u a b c m).trans (q v t z c m).symm⟩) t (r w (mem_insert_self ..)))
  have B (T : Finset (FlatType₂ p h)) : ∀ e, IsOfOrderOnPoints k e → (∀ v, Tq v → e v ≠ 0 → ∃ w ∈ S, (w ∈ T ∨ IsTorsionPointOnFlat w.2 w.1 ev) ∧ IsTorsionPointOnFlat w.2 w.1 v) → e ev = 0 := T.induction_on (fun e o s => A (S.filter fun w => IsTorsionPointOnFlat w.2 w.1 ev) e o (by simpa [and_assoc] using s) (by simpa using r) ev t) fun w T _ i e o s =>
    (em (IsTorsionPointOnFlat w.2 w.1 ev)).elim (fun f => i e o fun v a b => (s v a b).imp fun x y => ⟨y.1, y.2.1.elim (fun m => (mem_insert.1 m).elim (fun q => .inr (q ▸ f)) .inl) .inr, y.2.2⟩) fun f => by_contra fun z => f ⟨t, fun b m => sub_eq_zero.1
      ((mul_eq_zero.1 (i _ (genusWeight_f o b _) fun v a c => (s v a (left_ne_zero_of_mul c)).imp fun x y => ⟨y.1, y.2.1.imp_left (mem_of_mem_insert_of_ne · fun q => right_ne_zero_of_mul c (sub_eq_zero.2 ((q ▸ y.2.2.2) b m))), y.2.2⟩)).resolve_left z)⟩
  exact B S e o fun v a b => (s v a b).imp fun x y => ⟨y.1, .inl y.1, y.2⟩
theorem padicDiscLemma_holds : PadicDiscLemma := fun p hp h u lg U H => by
  obtain ⟨φ, cφ, e⟩ := exists_continuous_algHom_th (p := p) (h := h) (p • .id)
  replace e : ∀ a, φ (th p a) = th p a ^ p := fun a => (e a).trans (groupElement_nsmul a p)
  obtain ⟨v, hv⟩ := (U.map φ).exists_right_inv
  obtain ⟨w, hw⟩ := exists_log_eval_eq_prime_mul_eval H ((U.pow p).mul (.of_mul_eq_one_right _ hv)) (by rw [← hv, ← sub_mul]; exact (lo_fr cφ e u).mul_right v)
  replace hw (ev : Pt p h) (k : Continuous ev) : p * lg (ev u) = p * ev w + lg (ev (φ u)) := by
    rw [← hw ev k, ← H.1 _ _ (norm_eval_eq_one_of_isUnit k ((U.pow p).mul (.of_mul_eq_one_right _ hv))) (norm_eval_eq_one_of_isUnit k (U.map φ)), ← map_mul, mul_assoc, mul_comm v, hv, mul_one, map_pow, MeasureValuedCocycles.padicLog_pow_of_norm_eq_one₂ H (norm_eval_eq_one_of_isUnit k U)]
  obtain ⟨κ, q⟩ : ∃ κ, ∀ n : ℕ, ∃ f, ∀ ev, IsPointOfLevel ev n → p ^ n * lg (ev u) = ev f + κ := ⟨lg ((zC p).comp MvPowerSeries.constantCoeff u), Nat.rec ⟨0, fun ev l => by rw [level_zero_iff_constantCoeff.1 l, pow_zero, one_mul, map_zero, zero_add]⟩ fun n ⟨f, i⟩ => ⟨p ^ (n + 1) * w + φ f, fun ev l => by
    rw [pow_succ, mul_assoc, hw ev l.1, mul_add, show _ * lg (ev (φ u)) = ev (φ f) + _ from i (ev.comp φ.toRingHom) ⟨l.1.comp cφ, fun a => by simpa [e, ← pow_mul, ← pow_succ'] using l.2 a⟩]; simp [pow_succ, mul_assoc, add_assoc]⟩⟩
  exact (vanishingOrderOperations_holds p h 1 _).1 ⟨max 1 ‖κ‖, fun n => (q n).elim fun f i => (exists_finsupp_norm_le_sum_eq univ ![f, 1] (fun j => ![1, κ] j * ((p : ℂ_[p]) ^ n)⁻¹) (by positivity) (by simp [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_prime₄, hp.1.pos])).imp fun s t => ⟨t.1, fun v l => by
    simp [t.2, mul_comm κ, ← mul_add, ← i v l, hp.1.ne_zero]⟩⟩
end ProPGrothendieck.MonodromyTensorLemmas.D
