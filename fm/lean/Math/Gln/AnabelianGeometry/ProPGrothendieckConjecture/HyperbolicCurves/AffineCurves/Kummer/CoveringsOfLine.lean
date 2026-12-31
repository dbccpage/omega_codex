import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.NonconstantUnit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodMaps.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t w x y r : X.Ω} {M : IntermediateField (Qb p) X.Ω}
def isUnitOffCusps (t x : X.Ω) : Prop := ∀ V, isPlaceOffPunctures t V → V.valuation x = 1
theorem maxProPUnramifiedKernel_fixes_iterated_root [Algebra.IsAlgebraic M X.Ω] (m : t ∈ M) (my : y ∈ M) (o1 : isUnitOffCusps t y) {a : Qb p} {k j : ℕ} (o2 : isUnitOffCusps t (y - X.c a ^ p ^ k)) (e : w ^ p ^ k = y) (f : r ^ p ^ j = w - X.c a)
    {n : Ge M} (o : n ∈ MaxProPUnramifiedKernel M (puncturePlaces M t) p) : n.1 r = r := by
  obtain ⟨U, a', b⟩ := exists_subgroup_fixing_root m (U := ⊤) (y := w) (k := k) ⟨inferInstance, isOpen_univ, ⟨0, by simp⟩, fun _ _ _ _ => trivial⟩ (fun u _ => u.1.commutes ⟨w ^ p ^ k, e ▸ my⟩) (e ▸ o1)
  obtain ⟨U, a', b⟩ := exists_subgroup_fixing_root m a' (k := j) (y := r) (fun u hu => by rw [f, map_sub, geometric_fixes_const, b u hu]) fun V v => by
    have v2 := o2 V v
    have w1 : w ∈ V := (V.valuation_le_one_iff _).1 ((pow_eq_one_iff_left (NeZero.ne (p ^ k))).1 (by rw [← map_pow, e, o1 V v])).le
    have c1 : X.c a ∈ V := v.1.2 _ (isAlgebraic_algebraMap a)
    rw [← e, ← geom_sum₂_mul, mul_comm, map_mul] at v2
    rw [f]
    exact eq_one_of_one_le_mul_left ((V.valuation_le_one_iff _).2 (sub_mem w1 c1)) ((V.valuation_le_one_iff _).2 (sum_mem fun _ _ => mul_mem (pow_mem w1 _) (pow_mem c1 _))) v2.ge
  exact b n ((mem_maxProPUnramifiedKernel_iff_forall_covering m).1 o U a')
theorem isAlgebraic_pow_div_of_commutes_on_roots (g : X.Au) {N : ℕ} (hg : ∀ c k, c ^ p ^ k = 1 → g (X.c c) = X.c (c ^ N)) (m : x ∈ (Qb p)⟮y⟯)
    (H : ∀ (u : Ge (Qb p)⟮y⟯) k r, r ^ p ^ k = x → u.1 (g r) = g (u.1 r)) : IsAlgebraic (Qb p) (x ^ N / g x) := isAlgebraic_of_forall_exists_fixed_root (y := y) fun u k => by
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (NeZero.pos (p ^ k))
  obtain ⟨c, c1, c2⟩ := exists_rootOfUnity_mul_of_map_pow_eq u (u.1.commutes ⟨r ^ p ^ k, m⟩)
  have c0 : X.c c ≠ 0 := (map_ne_zero _).2 fun z => by simp [z, NeZero.ne p] at c1
  refine ⟨r ^ N / g r, by rw [div_pow, map_pow, pow_right_comm], ?_⟩
  rw [map_div₀, map_pow, H u k r rfl, c2, map_mul, hg c k c1, map_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ c0)]
theorem eq_mul_of_isAlgebraic_linear_quotient (h : Transcendental (Qb p) w) {a b z : Qb p} (z0 : z ≠ 0) (o : IsAlgebraic (Qb p) ((w - X.c a) ^ 1 / (X.c z * w - X.c b))) : b = z * a := by
  have k : ∀ c d, X.c c * w = X.c d → c = 0 := fun c d e => by_contra fun n => h (isAlgebraic_Qb_iff_mem_Cs.2 ⟨d / c, by
    rw [map_div₀, ← e, mul_div_cancel_left₀ _ ((map_ne_zero _).2 n)]⟩)
  obtain ⟨d, e⟩ := isAlgebraic_Qb_iff_mem_Cs.1 o
  rw [pow_one, eq_div_iff fun n => z0 (k z b (sub_eq_zero.1 n))] at e
  have e' : X.c (d * z - 1) * w = X.c (d * b - a) := by simp only [map_sub, map_mul, map_one]; linear_combination e
  have f := k _ _ e'
  rw [f, map_zero, zero_mul, eq_comm, map_eq_zero] at e'
  linear_combination z * e' - b * f
theorem exists_commutator_notMem_nu_of_units (h : Transcendental (Qb p) y) (m : t ∈ (Qb p)⟮y⟯) (o1 : isUnitOffCusps t y) (o2 : isUnitOffCusps t (y - 1)) : ∃ u v : Ge (Qb p)⟮y⟯, (v * u)⁻¹ * (u * v) ∉ MaxProPUnramifiedKernel _ (puncturePlaces _ t) p := by
  have := isAlgebraic_adjoin_transcendental h
  obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (NeZero.pos p)
  obtain ⟨u, v, r, r1, r2⟩ := exists_not_commute_on_root_sub_one (x := x) fun o => h (o.pow p)
  exact ⟨u, v, fun o => r2 ((v * u).1.symm_apply_eq.1 (maxProPUnramifiedKernel_fixes_iterated_root m (mem_adjoin_simple_self _ _) o1 (a := 1) (k := 1) (j := 1) (w := x) (by simpa using o2) (by simp) (by simpa using r1) o))⟩
def mnT (y : X.Ω) : X.Ω := ∏ a ∈ Finset.range (p + 1), (y - a) * (-y - a)
theorem map_mnT_eq_of_eq_or_eq_neg (g : X.Au) (h : g y = y ∨ g y = -y) : g (mnT y) = mnT y := by
  rcases h with h | h <;> simp [mnT, h, mul_comm]
theorem mnT_mem {S : Type} [SetLike S X.Ω] [SubringClass S X.Ω] {L : S} (m : y ∈ L) : mnT y ∈ L :=
  prod_mem fun a _ => mul_mem (sub_mem m (natCast_mem _ a)) (sub_mem (neg_mem m) (natCast_mem _ a))
theorem isUnitOffCusps_mnT_sub_natCast (h : Transcendental (Qb p) y) {a : ℕ} (ha : a ≤ p) : isUnitOffCusps (mnT y) (y - a) := fun V v => by
  have z : ∀ {y : X.Ω}, Transcendental (Qb p) y → ∀ a : ℕ, y - a ≠ 0 := fun h a => by simpa using (transcendental_sub_const_and_ne_zero (transcendental_sub_const_and_ne_zero h a).1 0).2
  have t1 := (valuation_eq_one_iff_mem_and_inv_mem₁₁ (V := V) (Finset.prod_ne_zero_iff.2 fun a _ => mul_ne_zero (z h a) (z (fun o => h (by simpa using o.neg)) a) : mnT y ≠ 0)).2 ⟨v.2 _ (.inl rfl), v.2 _ (.inr (.inl rfl))⟩
  rw [map_prod] at t1
  have n1 : ∀ a : ℕ, V.valuation a ≤ 1 := fun a => (V.valuation_le_one_iff _).2 (natCast_mem _ a)
  have m : y ∈ V := (V.valuation_le_one_iff _).1 (not_lt.1 fun l => l.ne' (by
    rw [Finset.prod_congr rfl (g := fun _ => V.valuation y ^ 2) fun a _ => by
      rw [map_mul, V.valuation.map_sub_eq_of_lt_left ((n1 a).trans_lt l), V.valuation.map_sub_eq_of_lt_left (by rw [V.valuation.map_neg]; exact (n1 a).trans_lt l), V.valuation.map_neg, sq],
      Finset.prod_const, ← pow_mul] at t1
    exact (pow_eq_one_iff_left (by simp)).1 t1))
  have l : ∀ {y}, y ∈ V → ∀ a : ℕ, V.valuation (y - a) ≤ 1 := fun m a => (V.valuation_le_one_iff _).2 (sub_mem m (natCast_mem _ a))
  have := (Finset.prod_eq_one_iff_of_le_one' fun a _ => by rw [map_mul]; exact mul_le_one' (l m a) (l (neg_mem m) a)).1 t1 a (Finset.mem_range.2 (by omega))
  rw [map_mul] at this
  exact eq_one_of_one_le_mul_left (l m a) (l (neg_mem m) a) this.ge
theorem aut_mem_adjoin_of_fixes_square (g : X.PointwiseFixingSubgroup {y ^ 2, t}) (x : X.Ω) (m : x ∈ (Qb p)⟮y⟯) : g.1 x ∈ (Qb p)⟮y⟯ :=
  adjoin_induction (Qb p) (p := fun x _ => g.1 x ∈ (Qb p)⟮y⟯) (by
    rintro y rfl
    have s := mem_adjoin_simple_self (Qb p) y
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((map_pow _ _ _).symm.trans (mem_Fx_iff_forall_apply_eq.1 g.2 _ (.inl rfl))) with e | e <;> rw [e]
    exacts [s, neg_mem s]) (fun c => c_res_eq_apply_c g.1 c ▸ _root_.algebraMap_mem _ _)
    (fun _ _ _ _ a b => by simpa using add_mem a b) (fun _ _ a => by simpa using inv_mem a) (fun _ _ _ _ a b => by simpa using mul_mem a b) m
theorem action_on_proP_group_of_line_covering {Q : Type} [Group Q] [TopologicalSpace Q] [T2Space Q] {h : Ge (Qb p)⟮y⟯ →* Q} (G : IsProPCurveGroup p (puncturePlaces _ t) h) (m : t ∈ (Qb p)⟮y⟯) : ∃ κ : X.PointwiseFixingSubgroup {y ^ 2, t} →* MulAut Q, ∀ g, Continuous (κ g) ∧
    (∀ u v, (∀ x, v.1 (g.1 x) = g.1 (u.1 x)) → h v = κ g (h u)) ∧ (κ g ∈ MulAut.conj.range → ∃ a : Ge (Qb p)⟮y⟯, ∀ (u : Ge (Qb p)⟮y⟯) r, (∀ n ∈ MaxProPUnramifiedKernel (Qb p)⟮y⟯ (puncturePlaces _ t) p, n.1 r = r) →
      u.1 (a.1 (g.1 r)) = a.1 (g.1 (u.1 r))) := by
  have := G.1.2.2.2.1
  choose Γ c e using fun g : X.PointwiseFixingSubgroup {y ^ 2, t} => exists_continuous_galoisGroup_hom_of_mapsTo g.1⁻¹ (aut_mem_adjoin_of_fixes_square g⁻¹)
  choose φ c' e' using fun g : X.PointwiseFixingSubgroup {y ^ 2, t} => exists_lift_of_maxProPUnramifiedKernel_le_ker G (h.comp (Γ g)) (G.2.1.comp (c g)) fun n o => G.2.2.2.ge (map_mem_maxProPUnramifiedKernel_puncturePlaces m m _ (mem_Fx_iff_forall_apply_eq.1 g⁻¹.2 _ (.inr rfl)) _ (c g) (e g) o)
  replace e : ∀ g u x, (Γ g u).1 (g.1 x) = g.1 (u.1 x) := fun g u x => (g.1.symm_apply_eq.1 ((e g u _).symm.trans (congrArg u.1 (g.1.symm_apply_apply x))))
  have k : ∀ g u v, (∀ x, v.1 (g.1 x) = g.1 (u.1 x)) → h v = φ g (h u) := fun g u v o =>
    (congrArg h (Subtype.ext (AlgEquiv.ext (g.1.surjective.forall.2 fun x => (o x).trans (e g u x).symm)))).trans (e' g u).symm
  let Φ : X.PointwiseFixingSubgroup {y ^ 2, t} →* Monoid.End Q :=
    { toFun := φ
      map_one' := MonoidHom.ext (G.2.2.1.forall.2 fun u => (k 1 u u fun _ => rfl).symm)
      map_mul' := fun a b => MonoidHom.ext (G.2.2.1.forall.2 fun u => (k (a * b) u (Γ a (Γ b u)) fun x => (e a _ (b.1 x)).trans (congrArg a.1 (e b u x))).symm.trans ((e' a _).symm.trans (congrArg (φ a) (e' b u).symm))) }
  have i : ∀ a b, a * b = 1 → ∀ q, φ a (φ b q) = q := fun a b o q => (DFunLike.congr_fun ((Φ.map_mul a b).symm.trans ((congrArg Φ o).trans Φ.map_one)) q :)
  refine ⟨.mk' (fun g => { φ g with invFun := φ g⁻¹, left_inv := i _ _ (inv_mul_cancel g), right_inv := i _ _ (mul_inv_cancel g) })
    fun a b => MulEquiv.ext fun q => (DFunLike.congr_fun (Φ.map_mul a b) q :), fun g => ⟨c' g, k g, fun ⟨q, o⟩ => ?_⟩⟩
  obtain ⟨a, rfl⟩ := G.2.2.1 q
  refine ⟨a⁻¹, fun u r f => ?_⟩
  have o1 : h (Γ g⁻¹ (a * u * a⁻¹)) = h u := (e' _ _).symm.trans ((congrArg (φ g⁻¹) (by simpa using DFunLike.congr_fun o (h u))).trans (i _ _ (inv_mul_cancel g) _))
  have o2 := u.1.symm_apply_eq.1 (f (u⁻¹ * Γ g⁻¹ (a * u * a⁻¹)) (G.2.2.2.le (by rw [MonoidHom.mem_ker, map_mul, o1, map_inv, inv_mul_cancel])))
  have o3 := e g⁻¹ (a * u * a⁻¹) (g.1 r)
  exact a.1.eq_symm_apply.2 (g.1.symm_apply_eq.1 (o3.symm.trans ((congrArg _ (g.1.symm_apply_apply r)).trans o2)))
end ProPGrothendieck.HyperbolicCurves
