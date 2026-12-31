import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Weights.StrictIntertwiners
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.CharacterFamilies.ScalarMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.ZerosAtConjugatePlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q]
theorem coefficient_eq_zero_of_values_sum_eq_zero (hp : p ≠ 2) (A : Cu X Q) {n : ℕ} {G : Fin n → X.Ω} (li : LinearIndependent (Qb p) G) (hG : ∀ i (V : A.P), G i ∈ V.1) (a : Fin n → ℂ_[p])
    (h : ∀ V : A.P, ∑ i, a i * X.ev V (G i) = 0) (i) : a i = 0 := by
  obtain ⟨-, ne, fin⟩ := (ev_holds₂ p X hp).2 A.t A.mp.rc.1
  refine (Module.forall_dual_apply_eq_zero_iff (Qb p) _).1 fun l => Fintype.linearIndependent_iff.1 li (fun i => l (a i)) (by_contra fun z => ?_) i
  obtain ⟨y, y1, y2⟩ := ((fin _ z).and A.mp.rc.2.1.compl_mem_cofinite).exists
  obtain ⟨V, v⟩ := (ne y).1
  let W : A.P := ⟨V, PP_mono (Set.singleton_subset_iff.2 y2) v⟩
  refine ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (y1 V v)).2 ?_
  have := congrArg l (h W)
  rw [map_zero, map_sum] at this
  simp only [Algebra.smul_def]
  refine (place_ev_sum v.1 _ _ fun i _ => mul_mem (c_mem_valuationSubring v.1 _) (hG i W)).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this)
  rw [place_ev_c_mul v.1 _ (hG i W), PadicComplex.coe_eq, mul_comm (a i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
omit [Group Q] [TopologicalSpace Q] in
theorem linearMap_vecMul_apply {I J : Type} [Fintype I] (E : (J → ℂ_[p]) →ₗ[ℂ_[p]] Q → ℂ_[p]) (a : I → ℂ_[p]) (M : I → J → ℂ_[p]) (u) : E (a ᵥ* .of M) u = ∑ i, a i * E (M i) u := by
  rw [Matrix.vecMul_eq_sum, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => congrFun (E.map_smul _ _) u
theorem cocycle_pow_of_character_eq_one {O : Subgroup Q} {ψ c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {u : Q} (m : u ∈ O) (e : ψ u = 1) (n : ℕ) : c (u ^ n) = n * c u := by
  induction n with
  | zero => simp [dp_one z]
  | succ n h => rw [pow_succ', (z.2.2.2 u m _ (pow_mem m n)).2, h, e]; push_cast; ring
variable [IsTopologicalGroup Q] [CompactSpace Q]
theorem cocycle_eq_zero_of_vanishing_on_powers {O : Subgroup Q} (K : OpenSubgroup Q) {ψ c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {u : Q} (m : u ∈ O) (e : ψ u = 1) (h : ∀ n : ℕ, u ^ n ∈ K → c (u ^ n) = 0) : c u = 0 := by
  have : Finite (Q ⧸ K.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ K.isOpen
  obtain ⟨n, n0, -, k⟩ := K.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite u
  exact (mul_eq_zero.1 ((cocycle_pow_of_character_eq_one z m e n).symm.trans (h n k))).resolve_left (Nat.cast_ne_zero.2 n0.ne')
theorem cocycle_proportional_of_vanishing_on_open {O : Subgroup Q} (K : OpenSubgroup Q) {ψ c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (h : ∀ u ∈ K, c u = 0) {u v : Q} (m : u ∈ O) (n : v ∈ O) : (ψ u - 1) * c v = (ψ v - 1) * c u := by
  have a := z.2.2.2 _ m _ n
  have b := z.2.2.2 _ n _ m
  have w := mul_mem (inv_mem (mul_mem n m)) (mul_mem m n)
  have d := z.2.2.2 _ (mul_mem n m) _ w
  rw [cocycle_eq_zero_of_vanishing_on_powers K z w ?_ fun _ => h _, mul_inv_cancel_left] at d
  · linear_combination d.2 - a.2 + b.2
  · rw [(z.2.2.2 _ (inv_mem (mul_mem n m)) _ (mul_mem m n)).1, a.1, mul_comm (ψ u), ← b.1, (dp_inv z (mul_mem n m)).1]
variable [T2Space Q] [TotallyDisconnectedSpace Q]
theorem character_fixed_of_isTrivialOnHoms_free (ec' : CharactersCocyclesFromValues) (wa : RingLawsAndGerms) (cn : FreeLineConnected) (hp : p ≠ 2) {O : Subgroup Q} {r : ℕ} {x : Fin (r + 1) → Q} (r1 : 1 ≤ r) (fr : Fr p O x) (ch : SubgroupLayerCondition O) {n : MulAut Q} (t : IsTrivialOnHoms p O n) (ζ : CharacterSpace₂ p O) : ζ.1 ∘ n = ζ.1 := by
  funext u
  by_cases m : u ∈ O
  swap
  · exact (ζ.2.2 _ (mt (ch n t.1 u).1 m)).trans (ζ.2.2 u m).symm
  obtain ⟨E1, -, ⟨l, hb, fe⟩, E, -⟩ := ec' p Q O r x hp r1 fr
  obtain ⟨ι, hι⟩ := (E1 1).1 (by simp)
  have e1 : Set.EqOn ι.1 1 O := ((E 1 0 (d1_zero O)).2.2.2 ι.1 0 ι.2.1 hι rfl).1
  have w := (wa p Q O r x hp r1 fr).1
  have m' := (ch n t.1 u).2 m
  exact sub_eq_zero.1 (congrFun ((cn p Q O r x hp r1 fr).2.2 l hb fe _ (sub_mem (w (n u)) (w u)) ι ⟨0, fun u hu => by simp [e1 hu]⟩ ⟨⟨0, fun k => by simp⟩, fun y ψ _ h => by
    simp [sv, h _ m, h _ m', e1 m, e1 m', t.2 l hb.1 u m]⟩) ζ)
theorem exists_weight_basis (co : RestrictionCompositionFormRules) (we : WeightsZeroAndOne₂) (hp : p ≠ 2) (A : Cu X Q) (tg : A.IsProPGroupOfCurve₂) (K : OpenNormalSubgroup Q) : ∃ (I : Type) (_ : Fintype I) (k : I → ℤ) (E : (I → ℂ_[p]) →ₗ[ℂ_[p]] Q → ℂ_[p]),
    (∀ i, k i = 0 ∨ k i = -1) ∧ (∀ a, NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 (E a)) ∧ (∀ c, NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 c → ∃ a, ∀ u ∈ K, E a u = c u) ∧ (∀ a, (∀ u ∈ K, E a u = 0) → a = 0) ∧
    (HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ a, ∀ u ∈ K, E (weightedGaloisAction k (X.res s) a) (κ u) = X.res s • E a u) ∧
    ∀ ψ c a, (∀ u ∈ K, ψ u = 1) → (∀ u ∈ K, E a u = c u) → (A.bz ψ c = 0 ↔ ∀ i, k i ≠ 0 → a i = 0) := by
  obtain ⟨m, n, e, l, G, li, sp, he, hl, ex⟩ := we p X hp Q A tg K
  have C := (co p X hp A.t A.B A.J Q A.π A.mp K.toOpenSubgroup).2
  let b := Sum.elim e l
  have zb : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 (b i) := Sum.rec (fun i => (he i).1.1) fun i => (hl i).1.1
  have S : ∀ (a : _ → ℂ_[p]) (s : Finset _), NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 (∑ i ∈ s, a i • b i) ∧ A.bz 1 (∑ i ∈ s, a i • b i) = ∑ i ∈ s, a i • A.bz 1 (b i) := fun a s => by
    induction s using Finset.cons_induction with
    | empty => exact ⟨d1_zero _, by simpa using (C 1 0 (d1_zero _)).2.1 1 0 (d1_zero _)⟩
    | cons i s _ h =>
      rw [Finset.sum_cons, Finset.sum_cons, ← h.2]
      exact ⟨d1_lin _ (zb i) h.1, (C 1 _ (zb i)).2.1 _ _ h.1⟩
  have v : ∀ a u, Fintype.linearCombination ℂ_[p] b a u = ∑ i, a (.inl i) * e i u + ∑ i, a (.inr i) * l i u := fun a u => by simp [Fintype.linearCombination_apply, b]
  refine ⟨_, inferInstance, Sum.elim 0 (-1), Fintype.linearCombination ℂ_[p] b, by simp, fun a => (S a Finset.univ).1, fun c z => ?_, fun a h => ?_,
    nearOne_mono (nearOne_and (nearOne_forall fun i => (he i).1.2) (nearOne_forall fun i => (hl i).1.2)) fun s h κ g a u hu => ?_, fun ψ c a h h' => ?_⟩
  · obtain ⟨a, h, -⟩ := ex c z
    exact ⟨Sum.elim a.1 a.2, fun u hu => (v _ u).trans (h u hu).symm⟩
  · have := (ex 0 (d1_zero _)).unique (y₁ := (a ∘ .inl, a ∘ .inr)) (y₂ := 0) (fun u hu => (h u hu).symm.trans (v a u)) (by simp)
    exact funext (Sum.rec (congrFun (congrArg Prod.fst this)) (congrFun (congrArg Prod.snd this)))
  · have n := right_ne_zero_of_mul_eq_one (padicCyclotomicChar_inv_mul_self (X.res s))
    have ad : ∀ y z : ℂ_[p], X.res s • (y + z) = X.res s • y + X.res s • z := smul_add (X.res s)
    rw [v, v, ad, galois_smul_sum_mul, galois_smul_sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · simp [weightedGaloisAction, h.1 i κ g u hu]
    · rw [h.2 i κ g u hu, weightedGaloisAction, pow_one, mul_mul_mul_comm]
      exact (congrArg (· * _) ((congrArg (· * _) (zpow_neg_one _)).trans (inv_mul_cancel₀ n))).trans (one_mul _)
  · have q : ∀ V, A.bz ψ c V = ∑ i, a (.inr i) * X.ev V (G i) := fun V => by
      refine (congrFun (((C 1 _ (S a Finset.univ).1).1 ψ c (fun u hu => (h u hu).symm) h').symm.trans (S a _).2) V).trans ?_
      simp [b, fun i => (he i).2, fun i => (hl i).2]
    refine ⟨fun z => Sum.rec (by simp) fun i _ => coefficient_eq_zero_of_values_sum_eq_zero hp A li (fun i => ((sp _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1) (a ∘ .inr) (fun V => (q V).symm.trans (congrFun z V)) i,
      fun z => funext fun V => (q V).trans (Finset.sum_eq_zero fun i _ => by rw [z _ (by simp), zero_mul])⟩
end ProPGrothendieck.HyperbolicCurves
