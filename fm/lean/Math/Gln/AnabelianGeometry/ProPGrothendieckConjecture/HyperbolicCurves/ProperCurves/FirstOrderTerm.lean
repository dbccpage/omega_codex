import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.CommutatorCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.CharacterLifting.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix
section
variable {R : Type} [CommRing R] {h : ℕ}
theorem sy_smul_kv_eq_zero (d : Ix h → R) (c : R) (i j) : sy (c • d) (kv i j d) = 0 := by
  have a : ∀ j, sy d (standardSymplecticMatrix₃ j) = d j := by rintro (j | j) <;> simp [sy, standardSymplecticMatrix₃, Pi.single_apply]
  have : sy (c • d) (kv i j d) = c * (d i * sy d (standardSymplecticMatrix₃ j) - d j * sy d (standardSymplecticMatrix₃ i)) := by
    simp only [sy, kv, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, a, a]; ring
theorem dotProduct_mul_comm_of_koszul_pairs [IsDomain R] (h2 : 2 ≤ h) (A B : Ix h → R) (H : ∀ α i j, A ⬝ᵥ α * B ⬝ᵥ kv i j α = B ⬝ᵥ α * A ⬝ᵥ kv i j α) (α β : Ix h → R) : A ⬝ᵥ α * B ⬝ᵥ β = B ⬝ᵥ α * A ⬝ᵥ β := by
  have a : ∀ k j, j ≠ k → A k * B ⬝ᵥ standardSymplecticMatrix₃ j = B k * A ⬝ᵥ standardSymplecticMatrix₃ j := fun k j n => by simpa [kv, n] using H (Pi.single k 1) k j
  have b : ∀ k m, A k * B ⬝ᵥ standardSymplecticMatrix₃ m.swap = B k * A ⬝ᵥ standardSymplecticMatrix₃ m.swap → A k * B m = B k * A m := by rintro k (m | m) <;> simp [standardSymplecticMatrix₃]
  have c : ∀ k j, A k * B ⬝ᵥ standardSymplecticMatrix₃ j = B k * A ⬝ᵥ standardSymplecticMatrix₃ j := fun k j => by
    by_cases e : j = k
    · subst e
      have : Nontrivial (Fin h) := Fin.nontrivial_iff_two_le.2 h2
      obtain ⟨m, n, n'⟩ : ∃ m : Ix h, m ≠ j ∧ m.swap ≠ j := by
        obtain j | j := j <;> obtain ⟨m, n⟩ := exists_ne j
        exacts [⟨.inl m, by simp [n]⟩, ⟨.inr m, by simp [n]⟩]
      have d := H (Pi.single j 1 + Pi.single m 1) j m
      simp only [kv, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne n, Pi.single_eq_of_ne n.symm, add_zero, zero_add, one_smul, dotProduct_add, dotProduct_sub, dotProduct_single, mul_one] at d
      refine sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
      have e := b j m (a j _ n')
      have f := a j m n
      have g := a m j n.symm
      generalize A ⬝ᵥ standardSymplecticMatrix₃ j = u, B ⬝ᵥ standardSymplecticMatrix₃ j = v, A ⬝ᵥ standardSymplecticMatrix₃ m = u', B ⬝ᵥ standardSymplecticMatrix₃ m = v' at d f g ⊢
      linear_combination (A j * v - B j * u) * (f - g - d) + (A m * v - B m * u) * f + (u * v' - v * u') * e
    · exact a k j e
  simp only [dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by linear_combination α k * β m * b k m (c _ _)
end
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (F : Y.IsSurfaceSystemOf O x)
include F
theorem norm_le_of_almost_additive_of_vanish_on_generators {d : Y.Q → ℂ_[p]} {η : ℝ} (c : ContinuousOn d O) (k : ∀ a ∈ O, ∀ b ∈ O, ‖d (a * b) - d a - d b‖ ≤ η) (h0 : ∀ i, d (x i) = 0) : ∀ u ∈ O, ‖d u‖ ≤ η := by
  obtain ⟨hO, z, hx, hz⟩ := F
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen hO).isCompact
  have A : ∀ a b : ℂ_[p], ‖a‖ ≤ η → ‖b‖ ≤ η → ‖a + b‖ ≤ η := fun a b s t => (IsUltrametricDist.norm_add_le_max a b).trans (max_le s t)
  have o : ‖d 1‖ ≤ η := by simpa using k 1 O.one_mem 1 O.one_mem
  let H : Subgroup O :=
    { carrier := {y | ‖d y‖ ≤ η}
      one_mem' := o
      mul_mem' := fun {a b} s t => by simpa using A _ _ (A _ _ (k a a.2 b b.2) t) s
      inv_mem' := fun {a} s => by
        have := A _ _ (A _ _ (k _ (O.inv_mem a.2) a a.2) s) ((norm_neg _).trans_le o)
        rw [inv_mul_cancel, show d 1 - d a⁻¹ - d a + d a + -d 1 = -d a⁻¹ by ring, norm_neg] at this
        exact this }
  refine fun u m => closure_minimal (t := (H : Set O)) ((Subgroup.closure_le H).2 ?_) (isClosed_le c.domRestrict.norm continuous_const) (dense_closure_of_isProPSurfaceGroup z (exists_index_eq_prime_pow_of_isOpen Y O hO) hz ⟨u, m⟩)
  rintro _ ⟨i, rfl⟩
  show ‖d (z i)‖ ≤ η
  rw [← hx, h0, norm_zero]
  exact (norm_nonneg _).trans o
theorem hom_mul_comm_of_commutator_first_order (e1 : ∀ d : Ix h → ℂ_[p], (∀ i, ‖d i - 1‖ < 1) → ∃ ψ : CharacterSpace₂ p O, ψ.1 ∘ x = d)
    (e3 : ∀ (ψ : _ → ℂ_[p]) w, NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 → sy (ψ ∘ x - 1) w = 0 → ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ c ∘ x = w ∧ ∀ u ∈ O, ‖c u‖ ≤ ‖w‖) {a b} (ha : a ∈ O) (hb : b ∈ O) {i j}
    (H : ∀ (ψ : CharacterSpace₂ p O) c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → c ∘ x = kv i j (ψ.1 ∘ x - 1) → c (a * b * a⁻¹ * b⁻¹) = 0) {l m : Y.Q → ℂ_[p]} (hl : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) (hm : NodalCurveWithGroup.IsCharacterCocyclePair O 1 m) (e : m ∘ x = kv i j (l ∘ x)) :
    l a * m b = l b * m a := by
  have C : IsClosed {y : (ℂ_[p] × ℂ_[p]) × ℂ_[p] × ℂ_[p] | y.1.1 * y.2.2 = y.1.2 * y.2.1} := isClosed_eq (by fun_prop) (by fun_prop)
  refine C.closure_subset (a := ((l a, l b), m a, m b)) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨K, k1, k2, k3⟩ : ∃ K : ℝ, 1 ≤ K ∧ ‖l ∘ x‖ ≤ K ∧ ‖m ∘ x‖ ≤ K := ⟨max 1 (max _ _), le_max_left _ _, le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
  obtain ⟨z, z0, z1⟩ := NormedField.exists_norm_lt ℂ_[p] (show 0 < min ε 1 / K / K by positivity)
  rw [lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity), lt_min_iff] at z1
  obtain ⟨ψ, hψ⟩ := e1 (z • l ∘ x + 1) fun i => by
    have := (norm_le_pi_norm (l ∘ x) i).trans k2
    rw [Pi.add_apply, Pi.one_apply, add_sub_cancel_right, Pi.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left this z0.le).trans_lt ((le_mul_of_one_le_right (by positivity) k1).trans_lt z1.2)
  rw [← sub_eq_iff_eq_add] at hψ
  have n0 := norm_pos_iff.1 z0
  obtain ⟨c, c1, c2, c3⟩ := e3 ψ.1 (l ∘ x) ψ.2.1 (by rw [hψ]; exact Finset.sum_eq_zero fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  obtain ⟨c', d1, d2, d3⟩ := e3 ψ.1 (m ∘ x) ψ.2.1 (by rw [hψ, e, sy_smul_kv_eq_zero])
  have sm : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 (z • c) := fun c s => ⟨s.1, s.2.1.const_smul z, s.2.2.1, fun u m v n => ⟨(s.2.2.2 u m v n).1, by
    simp only [Pi.smul_apply, smul_eq_mul, (s.2.2.2 u m v n).2]; ring⟩⟩
  have t : ∀ u ∈ O, ψ.1 u - 1 = z * c u := (((systemsCocyclesSecondHomology_holds p Y O).2 h x F).2.2.1 ψ.1 (ψ.1 - 1) ψ.1 (z • c) ⟨c1.1, c1.1.sub continuousOn_const, c1.2.2.1, fun u m v n =>
      ⟨(c1.2.2.2 u m v n).1, by simp only [Pi.sub_apply, Pi.one_apply, (c1.2.2.2 u m v n).1]; ring⟩⟩ (sm c c1) rfl).2 (hψ.trans (c2 ▸ rfl))
  have D : ∀ l' c', NodalCurveWithGroup.IsCharacterCocyclePair O 1 l' → NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c' → c' ∘ x = l' ∘ x → (∀ u ∈ O, ‖c' u‖ ≤ K) → ∀ u ∈ O, dist (l' u) (c' u) < ε := fun l' c' h s r k u m => by
    rw [dist_comm, dist_eq_norm]
    refine (norm_le_of_almost_additive_of_vanish_on_generators F (d := fun u => c' u - l' u) (s.2.1.sub h.2.1) (fun u m v n => ?_) (fun i => sub_eq_zero.2 (congrFun r i)) u m).trans_lt z1.1
    rw [(s.2.2.2 u m v n).2, (h.2.2.2 u m v n).2, show ∀ a b c d e : ℂ_[p], a + e * b - (c + (1 : Y.Q → ℂ_[p]) u * d) - (a - c) - (b - d) = (e - 1) * b from
      fun _ _ _ _ _ => by simp only [Pi.one_apply]; ring, t u m, norm_mul, norm_mul]
    have := (c3 u m).trans k2
    have := k v n
    gcongr
  have D1 := D l c hl c1 c2 fun u m => (c3 u m).trans k2
  have D2 := D m c' hm d1 d2 fun u m => (d3 u m).trans k3
  refine ⟨((c a, c b), c' a, c' b), ?_, max_lt (max_lt (D1 a ha) (D1 b hb)) (max_lt (D2 a ha) (D2 b hb))⟩
  have := H ψ _ (sm c' d1) (by
    rw [hψ, show (z • c') ∘ x = z • c' ∘ x from rfl, d2, e, kv, kv, smul_sub, smul_smul, smul_smul]; rfl)
  rw [Pi.smul_apply, (cocycle_commutator_eq d1 ha hb).2, t a ha, t b hb, smul_eq_mul] at this
  exact mul_left_cancel₀ (mul_ne_zero n0 n0) (by linear_combination this)
omit F in
theorem nonempty_cu_of_st {Q : Type} [Group Q] [TopologicalSpace Q] {g} (S : NodalCurveWithGroup p Q g) : Nonempty (Cu S.X Q) :=
  ⟨⟨S.t, S.B, S.X.PointwiseFixingSubgroup (insert S.t S.X.ConstantField₃), 1, ⟨S.tr, S.fin.1, Fx_le_Fx_of_subset (Set.subset_insert _ _), rfl, fun _ _ _ _ => (mul_one _).symm,
    fun _ _ => ⟨{S.t}, Set.finite_singleton _, fun _ m => ⟨m, fun i => i.elim0⟩⟩, fun _ _ _ m _ => ⟨m, rfl⟩⟩, Fx_le_Fx_of_subset (by simp), S.fin.2, fun _ _ _ _ => (mul_one _).symm,
    fun N => ⟨∅, Set.finite_empty, fun _ _ => N.one_mem⟩, fun _ _ _ _ _ => rfl⟩⟩
omit F in
theorem nonabelianSubgroupLayer_of_layer_properties (hB : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) (rj : ProPGrothendieck.HyperbolicCurves.KoszulCocycleRows) : ProPGrothendieck.HyperbolicCurves.NonabelianSubgroupLayer := by
  rintro p _ Y S D ⟨a, aD, b, bD, na⟩
  obtain ⟨U, l, m, ha, hb, hl, hm, d⟩ := (gr_holds p Y a b).2 na
  refine ⟨U, fun O le ch => ?_⟩
  obtain ⟨h, x, F⟩ := (systemsCocyclesSecondHomology_holds p Y O.toSubgroup).1 O.isOpen
  obtain ⟨-, s2, s3, s4⟩ := (systemsCocyclesSecondHomology_holds p Y O.toSubgroup).2 h x F
  obtain ⟨e1, -, e3⟩ := hB.1 p Y S _ h x F ch
  obtain ⟨A⟩ := nonempty_cu_of_st S
  have R : ∀ l : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair U.toSubgroup 1 l → NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l := fun l h => ⟨continuousOn_const, h.2.1.mono le, rfl, fun u m v n => h.2.2.2 _ (le m) _ (le n)⟩
  have ix : O.toSubgroup.index ≠ 0 := by
    obtain ⟨e, he⟩ := Y.pro O
    exact he.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨i, i0, -, hi⟩ := O.toSubgroup.exists_pow_mem_of_index_ne_zero ix a
  obtain ⟨j, j0, -, hj⟩ := O.toSubgroup.exists_pow_mem_of_index_ne_zero ix b
  have d' : l (a ^ i) * m (b ^ j) ≠ l (b ^ j) * m (a ^ i) := fun h => d (by
    simp only [additive_cocycle_pow hl ha, additive_cocycle_pow hl hb, additive_cocycle_pow hm ha, additive_cocycle_pow hm hb] at h
    exact mul_left_cancel₀ (a := (i : ℂ_[p]) * j) (by simp [i0.ne', j0.ne']) (by linear_combination h))
  have hu := mul_mem (mul_mem (mul_mem hi hj) (inv_mem hi)) (inv_mem hj)
  have k1 : ∀ (d : Ix h → ℂ_[p]) r s, sy d (kv r s d) = 0 := fun d r s => by simpa only [one_smul] using sy_smul_kv_eq_zero d 1 r s
  have kz : ∀ (ψ : CharacterSpace₂ p O.toSubgroup) r s, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ.1 (kc O.toSubgroup x r ψ.1 s) ∧ kc O.toSubgroup x r ψ.1 s ∘ x = kv r s (ψ.1 ∘ x - 1) := fun ψ r s =>
    Classical.epsilon_spec (p := fun c => NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ.1 c ∧ c ∘ x = kv r s (ψ.1 ∘ x - 1))
      (((e3 ψ.1 (kv r s (ψ.1 ∘ x - 1)) ψ.2.1).2 (k1 _ r s)).imp fun _ k => ⟨k.1, k.2.1⟩)
  obtain ⟨ψ, r, s, k⟩ : ∃ (ψ : CharacterSpace₂ p O.toSubgroup) (r s : _), kc O.toSubgroup x r ψ.1 s (a ^ i * b ^ j * (a ^ i)⁻¹ * (b ^ j)⁻¹) ≠ 0 := by
    by_contra! H
    obtain ⟨u, hu'⟩ := s4 _ hi
    obtain ⟨v, hv⟩ := s4 _ hj
    have ex : ∀ w : Ix h → ℂ_[p], ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l ∧ l ∘ x = w := fun w =>
      ((e3 1 w ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩).2 (by simp [sy])).imp fun _ k => ⟨k.1, k.2.1⟩
    apply d'
    rw [hu' l (R l hl), hu' m (R m hm), hv l (R l hl), hv m (R m hm)]
    refine dotProduct_mul_comm_of_koszul_pairs (let ⟨_, _, k⟩ := F.2; k.1) (fun i => zC p (u i)) (fun i => zC p (v i)) (fun α r s => ?_) (l ∘ x) (m ∘ x)
    obtain ⟨f, f1, rfl⟩ := ex α
    obtain ⟨g, g1, g2⟩ := ex (kv r s (f ∘ x))
    have := hom_mul_comm_of_commutator_first_order F (fun d => (e1 d).1) (fun ψ w z => (e3 ψ w z).2) hi hj (fun ψ c z e => ((s3 _ _ _ _ z (kz ψ r s).1 rfl).2 (e.trans (kz ψ r s).2.symm) hu).trans (H ψ r s)) f1 g1 g2
    rw [hu' f f1, hu' g g1, hv f f1, hv g g1] at this
    rw [← g2]
    exact this
  exact ⟨_, (rj p Y S _ h x F ch _ A r s).1 _ hu, fun z => k (congrFun z ψ), fun ζ _ n => ⟨_, _, mul_mem (mul_mem (mul_mem (pow_mem aD i) (pow_mem bD j)) (inv_mem (pow_mem aD i))) (inv_mem (pow_mem bD j)),
    (kz ζ r s).1, hu, (cocycle_commutator_eq ζ.2.1 hi hj).1, n⟩⟩
end ProPGrothendieck.HyperbolicCurves
