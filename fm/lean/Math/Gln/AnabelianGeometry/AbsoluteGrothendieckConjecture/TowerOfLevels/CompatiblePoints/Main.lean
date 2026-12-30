import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.CompatiblePoints.InvisibleClassSum

namespace AbsoluteGrothendieck.LevelTower.Tt
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.LevelTower.Cl AbsoluteGrothendieck.LevelTower.Vt

theorem tt_konig (α : ℕ → Type) [∀ n, Finite (α n)] [∀ n, Nonempty (α n)] (π : ∀ n, α (n + 1) → α n) :
    ∃ f : ∀ n, α n, ∀ n, π n (f (n + 1)) = f n := by
  classical
  letI : ∀ n, TopologicalSpace (α n) := fun _ => ⊥
  haveI : ∀ n, DiscreteTopology (α n) := fun _ => ⟨rfl⟩
  let C : ℕ → Set (∀ n, α n) := fun n => {f | ∀ i < n, π i (f (i + 1)) = f i}
  have hne : ∀ n (a : α n), ∃ f ∈ C n, f n = a := by
    intro n
    induction n with
    | zero => exact fun a => ⟨Function.update (fun _ => Classical.arbitrary _) 0 a, fun i h => absurd h (by omega),
        Function.update_self ..⟩
    | succ n ih =>
      intro a
      obtain ⟨f, h1, h2⟩ := ih (π n a)
      refine ⟨Function.update f (n + 1) a, fun i hi => ?_, Function.update_self ..⟩
      rw [Function.update_of_ne (show i ≠ n + 1 by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · rw [Function.update_of_ne (show i + 1 ≠ n + 1 by omega)]
        exact h1 i h
      · rw [Function.update_self, h2]
  have hcl : ∀ n, IsClosed (C n) := fun n => by
    simp only [C, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply _)) (continuous_apply _)
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n f h i hi => h i (by omega)) (fun n => let ⟨f, h, _⟩ := hne n (Classical.arbitrary _); ⟨f, h⟩)
    (hcl 0).isCompact hcl
  exact ⟨f, fun n => Set.mem_iInter.1 hf (n + 1) n (by omega)⟩

variable {X : Ctx p} {A : Arith X} (Φ : Fam A)

open Classical in
theorem tt_sum_par (hB0 : AncestorLimitsBaseLevel p) (l : ℕ) : ∃ Q : ℕ, Q ≠ 0 ∧ ∀ x : Φ.I l,
    ∑ x' ∈ Finset.univ.filter (fun x' => Φ.par l x' = x), Φ.m (l + 1) x' = Q * Φ.m l x := by
  haveI : NeZero (p ^ Φ.k l) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨Fintype.card (Fin (Φ.M l).h → ZMod (p ^ Φ.k l)), Fintype.card_ne_zero, fun x => ?_⟩
  rw [← Finset.sum_fiberwise (g := fun x' i => PadicInt.toZModPow (Φ.k l) (Φ.clu l x' i)), ← smul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← ((hB0 X A Φ).1 l x).2.2.2.2.2 fun i => ((r i).val : ℤ_[p]), Finset.filter_filter]
  refine Finset.sum_congr (Finset.filter_congr fun x' _ => and_congr_right fun _ => ?_) fun _ _ => rfl
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast,
    ZMod.natCast_zmod_val, sub_eq_zero]

def tt_T (a : Φ.J 0) (y0 : Φ.J 0 → Φ.C 0) : ∀ l, Set (Φ.J l → Φ.C 0)
  | 0 => {y0}
  | l + 1 => {y | y ∈ Φ.LimitsOfVisiblePoints a (l + 1) ∧ (fun j => y ((Φ.s l).ι j)) ∈ tt_T a y0 l}

theorem compatiblePoints_subset_limitPoints {a : Φ.J 0} {y0 : Φ.J 0 → Φ.C 0} (h0 : y0 ∈ Φ.LimitsOfVisiblePoints a 0) : ∀ l, tt_T Φ a y0 l ⊆ Φ.LimitsOfVisiblePoints a l
  | 0 => fun _ h => h ▸ h0
  | _ + 1 => fun _ h => h.1

theorem tt_T_zero {a : Φ.J 0} {y0 : Φ.J 0 → Φ.C 0} : ∀ l, ∀ y ∈ tt_T Φ a y0 l, (fun j => y (Φ.ι0 l j)) = y0
  | 0 => fun _ h => h
  | l + 1 => fun _ h => tt_T_zero l _ h.2

open Classical in
theorem tt_sum (hI : In p) (hB0 : AncestorLimitsBaseLevel p) (hyy : LimitPointProperties p) (hG : G0 X) {a : Φ.J 0} {y0 : Φ.J 0 → Φ.C 0}
    (h0 : y0 ∈ Φ.LimitsOfVisiblePoints a 0) (l : ℕ) : ∃ N : ℕ, N ≠ 0 ∧ ∀ b,
      ∑ x ∈ Finset.univ.filter (fun x => ∃ y ∈ tt_T Φ a y0 l, Φ.PointTendsToClass l x y), (Φ.m l x : Φ.C 0) * Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero l x) a b =
      N * ∑ x ∈ Finset.univ.filter (fun x => Φ.PointTendsToClass 0 x y0), (Φ.m 0 x : Φ.C 0) * Φ.EtaCoordinatesAtLevelZero x a b := by
  induction l with
  | zero => exact ⟨1, one_ne_zero, fun b => by simp [tt_T, Fam.ancestorZero]⟩
  | succ l ih =>
    obtain ⟨N, hN, ih⟩ := ih
    obtain ⟨Q, hQ, hq⟩ := tt_sum_par Φ hB0 l
    refine ⟨Q * N, mul_ne_zero hQ hN, fun b => ?_⟩
    have hT := compatiblePoints_subset_limitPoints Φ h0
    have hg : ∀ x', (∃ y ∈ tt_T Φ a y0 l, Φ.PointTendsToClass l (Φ.par l x') y) → tt_g Φ a (l + 1) x' := fun x' ⟨y, h1, h2⟩ =>
      cl_Eaa Φ hI l _ a y h2 (hT l h1).1
    have z := tt_inv Φ hI a (l + 1) (fun x' => (∃ y ∈ tt_T Φ a y0 l, Φ.PointTendsToClass l (Φ.par l x') y) ∧
      ¬ ∃ y' ∈ Φ.LimitsOfVisiblePoints a (l + 1), Φ.PointTendsToClass (l + 1) x' y')
      (fun x' h => ⟨hg x' h.1, fun hv => h.2 ((hyy X A hG Φ a (l + 1)).1 x' hv (hg x' h.1))⟩)
      (fun x x' ⟨⟨y, h1, h2⟩, h3⟩ g hn => ⟨⟨y, h1, (tt_par Φ hI hB0 g (hT l h1).1).2 fun j =>
        ((tt_par Φ hI hB0 (hg x ⟨y, h1, h2⟩) (hT l h1).1).1 h2 j).congr' (hn.mono fun t ht => (congrFun ht _).symm)⟩,
        fun ⟨y', h4, h5⟩ => h3 ⟨y', h4, (tt_at Φ hI (hg x ⟨y, h1, h2⟩) h4.1).2 fun j =>
          ((tt_at Φ hI g h4.1).1 h5 j).congr' (hn.mono fun t ht => congrFun ht _)⟩⟩) b
    have e1 : Finset.univ.filter (fun x' => ∃ y ∈ tt_T Φ a y0 (l + 1), Φ.PointTendsToClass (l + 1) x' y) =
        (Finset.univ.filter fun x' => ∃ y ∈ tt_T Φ a y0 l, Φ.PointTendsToClass l (Φ.par l x') y).filter
          fun x' => ∃ y' ∈ Φ.LimitsOfVisiblePoints a (l + 1), Φ.PointTendsToClass (l + 1) x' y' := by
      rw [Finset.filter_filter]
      refine Finset.filter_congr fun x' _ => ⟨fun ⟨y, h1, h2⟩ => ⟨⟨_, h1.2, cl_atpar Φ l x' y h2⟩, y, h1.1, h2⟩,
        fun ⟨⟨y, h1, h2⟩, y', h3, h4⟩ => ⟨y', ⟨h3, ?_⟩, h4⟩⟩
      rwa [cl_atuniq Φ hI l _ a y h2 (hT l h1).1 _ (cl_atpar Φ l x' y' h4) h3.1]
    have e2 := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun x' => ∃ y ∈ tt_T Φ a y0 l, Φ.PointTendsToClass l (Φ.par l x') y)
      (fun x' => ∃ y' ∈ Φ.LimitsOfVisiblePoints a (l + 1), Φ.PointTendsToClass (l + 1) x' y')
      fun x' => (Φ.m (l + 1) x' : Φ.C 0) * Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero (l + 1) x') a b
    have z' : ∑ x ∈ (Finset.univ.filter fun x' => ∃ y ∈ tt_T Φ a y0 l, Φ.PointTendsToClass l (Φ.par l x') y).filter
        (fun x' => ¬ ∃ y' ∈ Φ.LimitsOfVisiblePoints a (l + 1), Φ.PointTendsToClass (l + 1) x' y'),
        (Φ.m (l + 1) x : Φ.C 0) * Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero (l + 1) x) a b = 0 :=
      (Finset.sum_congr (Finset.ext fun x => by simp only [Finset.mem_filter, and_assoc]) fun _ _ => rfl).trans z
    rw [z', add_zero] at e2
    rw [e1, e2, Nat.cast_mul, mul_assoc, ← ih, Finset.mul_sum,
      ← Finset.sum_fiberwise_of_maps_to (g := Φ.par l)
        (t := Finset.univ.filter fun x => ∃ y ∈ tt_T Φ a y0 l, Φ.PointTendsToClass l x y) fun x hx => by simpa using hx]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← mul_assoc, ← Nat.cast_mul, ← hq, Nat.cast_sum, Finset.sum_mul, Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun x' _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩) fun x' hx' => ?_
    · rw [h]
      exact (Finset.mem_filter.1 hx).2
    · rw [← (Finset.mem_filter.1 hx').2]
      rfl

open Classical in
theorem tt_TT (hI : In p) (hB0 : AncestorLimitsBaseLevel p) (hyy : LimitPointProperties p) : VisibleClassSumOnChains p := by
  intro X A hG Φ a y0 h0 Good hgood
  have hT := compatiblePoints_subset_limitPoints Φ h0
  obtain ⟨m, hm⟩ : ∃ m, ∀ y ∈ tt_T Φ a y0 m, ∀ x, Φ.PointTendsToClass m x y → Good (Φ.ancestorZero m x) := by
    by_contra hc
    push Not at hc
    let α : ℕ → Type := fun m => {y // y ∈ tt_T Φ a y0 m ∧ ∃ x, Φ.PointTendsToClass m x y ∧ ¬ Good (Φ.ancestorZero m x)}
    haveI : ∀ m, Nonempty (α m) := fun m => let ⟨y, h1, h2⟩ := hc m; ⟨⟨y, h1, h2⟩⟩
    haveI : ∀ m, Finite (α m) := fun m => Finite.of_injective (fun y : α m => y.2.2.choose) fun y y' h =>
      Subtype.ext (cl_atuniq Φ hI m _ a _ y'.2.2.choose_spec.1 (hT m y'.2.1).1 _
        ((show y.2.2.choose = y'.2.2.choose from h) ▸ y.2.2.choose_spec.1) (hT m y.2.1).1)
    obtain ⟨f, hf⟩ := tt_konig α fun m y => ⟨fun j => y.1 ((Φ.s m).ι j), y.2.1.2,
      let ⟨x, h1, h2⟩ := y.2.2; ⟨_, cl_atpar Φ m x _ h1, h2⟩⟩
    obtain ⟨m, hm⟩ := hgood (fun l => (f l).1)
      (fun l => ⟨hT l (f l).2.1, fun j => congrFun (congrArg Subtype.val (hf l)) j⟩) (f 0).2.1
    obtain ⟨x, h1, h2⟩ := (f m).2.2
    exact h2 (hm m le_rfl x h1)
  obtain ⟨N, hN, hs⟩ := tt_sum Φ hI hB0 hyy hG h0 m
  have hat : ∀ x, (∃ y ∈ tt_T Φ a y0 m, Φ.PointTendsToClass m x y) → Φ.PointTendsToClass 0 (Φ.ancestorZero m x) y0 := fun x ⟨y, h1, h2⟩ =>
    tt_T_zero Φ m y h1 ▸ ancestorZero_at_restricted_point Φ m x a y h2 (hT m h1).1
  refine ⟨N, fun u => ∑ x ∈ (Finset.univ.filter fun x => ∃ y ∈ tt_T Φ a y0 m, Φ.PointTendsToClass m x y).filter
    fun x => Φ.ancestorZero m x = u, Φ.m m x, hN, fun u hu => ?_, fun j b => ?_⟩
  · obtain ⟨x, hx, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hx
    have h2 := (Finset.mem_filter.1 h1).2
    exact ⟨hat x h2, let ⟨y, h3, h4⟩ := h2; hm y h3 x h4⟩
  · have e : ∀ u, Φ.PointTendsToClass 0 u y0 → Φ.EtaCoordinatesAtLevelZero u j b = Φ.EtaCoordinatesAtLevelZero u a b * y0 j := fun u hu => ancestorZero_eta_coord_eq_mul Φ 0 u a y0 hu h0.1 j b
    rw [Finset.sum_congr rfl fun u hu => by rw [e u (Finset.mem_filter.1 hu).2, ← mul_assoc], ← Finset.sum_mul,
      ← mul_assoc, ← hs, Finset.sum_mul, ← Finset.sum_fiberwise (g := Φ.ancestorZero m)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hx
    rw [e _ (hat x (Finset.mem_filter.1 h1).2), mul_assoc]

end
end AbsoluteGrothendieck.LevelTower.Tt
