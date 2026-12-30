import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.ClosedCyclicSubgroup
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.PadicLogarithm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Cocycles.CharacterCongruenceSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.CyclotomicFrobenius

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles Filter Topology MulAut
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
theorem norm_sub_one_lt_one_of_pow_prime_pow₂ {u : ℂ_[p]} {m : ℕ} (h : u ^ p ^ m = 1) : ‖u - 1‖ < 1 := by
  have q0 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  let d : (NormedField.valuation (K := ℂ_[p])).integer := ⟨u, ((pow_eq_one_iff_of_nonneg (norm_nonneg _) q0).1 (by rw [← norm_pow, h, norm_one])).le⟩ - 1
  obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) d 1 m
  replace e : u ^ p ^ m = (u - 1) ^ p ^ m + 1 + p * (d * r).1 := by simpa [d, mul_assoc] using congrArg Subtype.val e
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) q0, ← norm_pow, show (u - 1) ^ p ^ m = -(p * (d * r).1) by linear_combination h - e, norm_neg, norm_mul,
    ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  exact (mul_le_of_le_one_right (norm_nonneg _) (d * r).2).trans_lt Padic.norm_p_lt_one
theorem cy_eq_one_of_mem_inertia {q : Ideal (𝓞 Ω)} (a : q.IsMaximal) (b : (p : 𝓞 Ω) ∉ q) {g} (m : g ∈ q.inertia (Ω ≃ₐ[ℚ] Ω)) : cy p ℚ Ω g = 1 := Units.ext (PadicInt.ext_of_toZModPow.1 fun k => by
  have q0 : p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  have : CharZero Ω := algebraRat.charZero Ω
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ k)
  obtain ⟨y, rfl, e⟩ := exists_ringOfIntegers_coe_eq_rootOfUnity q0 h.pow_eq_one
  have := rootOfUnity_eq_of_sub_mem_prime a.isPrime q0 (fun v => b (a.isPrime.mem_of_pow_mem k (by simpa using v))) (by rw [← smul_pow', e, smul_one]) e (m y)
  refine ZMod.val_injective _ (h.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((cyclotomicCharacter.spec p (MulSemiringAction.toRingAut (Ω ≃ₐ[ℚ] Ω) Ω g) _ h.pow_eq_one).symm.trans
    ((congrArg (algebraMap (𝓞 Ω) Ω) this).trans ?_)))
  simpa using cyclotomicCharacter.spec p 1 _ h.pow_eq_one)
theorem exists_continuous_hom_units_torsion_ker : ∃ l : ℤ_[p]ˣ →* Multiplicative ℂ_[p], Continuous l ∧ ∀ u, (l u = 1 → IsOfFinOrder u) ∧ (l u = 1 → PadicInt.toZModPow 2 u.1 = 1 → u = 1) := by
  obtain ⟨⟨l, h⟩, k⟩ := padic_log_existence_holds p
  obtain ⟨j, n⟩ : ∃ j : ℤ_[p] →+* ℂ_[p], ∀ x, ‖j x‖ = ‖x‖ := ⟨(algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom, fun x => norm_algebraMap' ℂ_[p] x.1⟩
  have o : ∀ u : ℤ_[p]ˣ, ‖j u‖ = 1 := fun u => (n u).trans (PadicInt.norm_units u)
  have i : Isometry j := AddMonoidHomClass.isometry_of_norm j n
  have c0 : Continuous fun u : ℤ_[p]ˣ => l (j u) := (k l h).1.comp_continuous (f := fun u : ℤ_[p]ˣ => j u) (i.continuous.comp Units.continuous_val) o
  refine ⟨.mk' (fun u => ofAdd (l (j u))) fun u v => by rw [Units.val_mul, map_mul, h.1 _ _ (o u) (o v), ofAdd_add], c0, fun u => ⟨fun e =>
    Units.isOfFinOrder_val.1 ((i.injective.isOfFinOrder_iff (f := j.toMonoidHom)).1 (((k l h).2.1 _ (o u)).1 e)), fun e v => ?_⟩⟩
  have e1 : ‖j u - 1‖ = ‖u.1 - 1‖ := by rw [← n, map_sub, map_one]
  have a : ‖j u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := e1.trans_le (by exact_mod_cast (toZModPow_eq_iff_norm_sub_le₃ 2 u.1 1).1 (v.trans (map_one _).symm))
  have b := h.2 _ a
  rw [show l (j u) = 0 from e, zero_sub, norm_neg] at b
  refine Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 (e1 ▸ not_lt.1 fun z => ?_)))
  have c : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  generalize ‖j u - 1‖ = x at a b z
  rw [zpow_neg, ← one_div, le_div_iff₀ (by positivity), zpow_two] at a
  nlinarith only [a, c, (le_mul_iff_one_le_left z).1 (b.trans_eq (by ring : _ = p * x * x))]
theorem apply_conjNormal_pow {G : Type} [Group G] {X : Subgroup G} [X.Normal] {f : X → ℂ_[p]} {d : G} {e} (h : ∀ x, f (conjNormal d x) = e * f x) (n : ℕ) (x) : f (conjNormal (d ^ n) x) = e ^ n * f x := by
  induction n with
  | zero => simp
  | succ n i => rw [pow_succ', map_mul, mul_apply, h, i, pow_succ', mul_assoc]
theorem eq_zero_of_vanishing_on_decomposition_groups (U : OpenNormalSubgroup (Ω ≃ₐ[ℚ] Ω)) {d} (m : d ∈ U) (h : ¬ IsOfFinOrder (cy p ℚ Ω d)) {e : ℂ_[p]} {n : ℕ} (n0 : n ≠ 0) (e1 : e ^ n = 1) (e2 : e ^ U.toSubgroup.index ≠ 1)
    {f : ↥(U.toSubgroup ⊓ (cy p ℚ Ω).ker) → ℂ_[p]} (v : IsFiniteRankAdditiveMap ⊤ f) (z : ∀ (w : Ideal (𝓞 Ω)) g, w.IsMaximal → (p : 𝓞 Ω) ∈ w → g.1 • w = w → f g = 0) (t : ∀ x, f (conjNormal d x) = e * f x) : f = 0 := by
  have := isProfiniteGroup_galoisGroup ℚ Ω
  obtain ⟨-, c, a, S, s1, s2⟩ := v
  replace c := continuousOn_univ.1 c
  let φ : _ →* Multiplicative ℂ_[p] := .mk' (fun x => ofAdd (f x)) fun x y => a x trivial y trivial
  replace a : ∀ x y, f (x * y) = f x + f y := map_mul φ
  have b : ∀ x, f x⁻¹ = -f x := map_inv φ
  have j : ∀ g y, g * y⁻¹ ∈ U.toSubgroup ⊓ (cy p ℚ Ω).ker → ∀ x, f (conjNormal g x) = f (conjNormal y x) := fun g y u x => by
    rw [show conjNormal g x = ⟨_, u⟩ * conjNormal y x * ⟨_, u⟩⁻¹ from Subtype.ext (by simp [mul_assoc]), a, a, b]; ring
  obtain ⟨V, v1, v2⟩ := exists_openSubgroup_closedZpowers_mul_ker _ (cyclotomicCharacter.continuous p ℚ Ω) U (pow_mem m n) fun u => h (IsOfFinOrder.of_pow (map_pow (cy p ℚ Ω) d n ▸ u) n0)
  have i : ∀ g ∈ V, ∀ x, f (conjNormal g x) = f x := fun g u x => let ⟨y, r, s⟩ := v2 ⟨g, u⟩
    (j g y s x).trans (conjNormal_invariant_of_mem_closedZpowers c (fun x => by rw [apply_conjNormal_pow t, e1, one_mul]) y r x)
  have k : ∀ y ∈ U, ∀ g, y * g * y⁻¹ * g⁻¹ ∈ U.toSubgroup ⊓ (cy p ℚ Ω).ker := fun y u g => ⟨by simpa [mul_assoc] using! mul_mem u (U.isNormal'.conj_mem _ (inv_mem u) g), by simp⟩
  have o : ∀ x : ↥(U.toSubgroup ⊓ (cy p ℚ Ω).ker), f ⟨_, k d m x⟩ = (e - 1) * f x := fun x => (a (conjNormal d x) x⁻¹).trans (by rw [t, b]; ring)
  have l : ∀ g ∈ V, ∀ y, f ⟨_, k d m (g * y)⟩ = f ⟨_, k d m g⟩ + f ⟨_, k d m y⟩ := fun g u y => by rw [← i g u ⟨_, k d m y⟩, ← a]; exact congrArg f (Subtype.ext (by simp [mul_assoc]))
  obtain ⟨A, T⟩ := holdsAP p Ω
  obtain ⟨-, T1, -, T2, -⟩ := T V (fun g => f ⟨_, k d m g⟩) ⟨V.isOpen, (c.comp (by fun_prop)).continuousOn, fun g u y _ => l g u y, S, s1, fun _ _ => s2 _ trivial⟩
  refine funext fun x => (mul_eq_zero.1 ((o x).symm.trans (T1 (funext fun τ => ?_) x (v1 x.2)))).resolve_left (sub_ne_zero.2 fun u => e2 (by simp [u]))
  obtain ⟨w, w1, w2, w3⟩ := (padic_log_lemma_five_holds p Ω).1 τ
  obtain ⟨y, y1, y2⟩ := ((padic_log_lemma_five_holds p Ω).2.2 w w1 w2).2 (cy p ℚ Ω d)
  refine T2 τ w (MulAction.stabilizer _ w) w3 (by simp) fun g g1 g2 => ?_
  obtain ⟨δ, d1, d2, d3⟩ : ∃ δ ∈ MulAction.stabilizer _ w, δ ∈ U ∧ ∀ x, f (conjNormal δ x) = e ^ U.toSubgroup.index * f x := ⟨y ^ _, pow_mem y1 _, U.toSubgroup.pow_index_mem y,
    fun x => (j _ _ ⟨U.toSubgroup.mul_mem (U.toSubgroup.pow_index_mem y) (inv_mem (pow_mem m _)), by simp [y2]⟩ x).trans (apply_conjNormal_pow t _ x)⟩
  have r := l _ (v1 (k δ d2 g)) g
  rw [o ⟨_, k δ d2 g⟩, z w ⟨_, k δ d2 g⟩ w1 w2 (mul_mem (mul_mem (mul_mem d1 g1) (inv_mem d1)) (inv_mem g1)), show (⟨_, k d m _⟩ : ↥(U.toSubgroup ⊓ (cy p ℚ Ω).ker)) =
    conjNormal δ (⟨_, k _ (inv_mem d2) d⟩ * ⟨_, k d m g⟩ * conjNormal g ⟨_, k _ (inv_mem d2) d⟩⁻¹) from Subtype.ext (by simp [mul_assoc]), d3, a, a, i g g2, b] at r
  exact (mul_eq_zero.1 (by linear_combination r)).resolve_left (sub_ne_zero.2 e2)
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
attribute [local instance 1000] DivisionSemiring.toSemiring covariant_swap_mul_of_covariant_mul covariant_swap_add_of_covariant_add contravariant_swap_mul_of_contravariant_mul contravariant_swap_add_of_contravariant_add in
attribute [local instance 75] SubmonoidClass.toMulOneClass SubmonoidClass.toMonoid SubmonoidClass.toCommMonoid AddSubmonoidClass.toAddZeroClass AddSubmonoidClass.toAddMonoid AddSubmonoidClass.toAddCommMonoid in
attribute [-instance] IsTopologicalAddTorsor.regularSpace IsTopologicalAddTorsor.t0Space IsTopologicalTorsor.regularSpace IsTopologicalTorsor.t0Space PolynormableSpace.continuousSMul instNontrivialTopologyOfT0SpaceOfNontrivial Ring.HasFiniteQuotients.instFiniteQuotientIdealOfNeZero IsLocalRing.instFiniteQuotientIdealHPowNatMaximalIdealOfIsNoetherianRingOfResidueField instIsMulCommutativeSubtypeMemMinOfIsConcreteLE instIsMulCommutativeSubtypeMemMinOfIsConcreteLE_1 instInfiniteSubtypeMemSubgroupOfIsCyclicOfNontrivial instInfiniteSubtypeMemAddSubgroupOfIsAddCyclicOfNontrivial Matrix.instBorelSpaceOfCountableOfSecondCountableTopology Pi.instCharZero Pi.instExpChar Matrix.instCharZero Matrix.instExpChar Algebra.HasSeparableResidueFieldsAt.isSeparable Algebra.HasSeparableResidueFieldsAt.isSeparable_quotient UniqueFactorizationMonoid.instWfDvdMonoidOfSubsingleton Sigma.isEmpty_fibers CategoryTheory.instIsDiscreteOfSubsingletonOfIsThin CategoryTheory.instLocallySmallOfIsAccessibleCategory in
theorem xf_of_he_iw (he : FourthKummerCharacterStatement) (iw : CompactModuleFiniteEigenvalues) : LocallyTrivialCyclotomicMaps := by
  intro p _ Ω _ _ _ hp U d m h
  have := isProfiniteGroup_galoisGroup ℚ Ω
  have c : Continuous (cy p ℚ Ω) := cyclotomicCharacter.continuous p ℚ Ω
  have i0 : ∀ W : OpenSubgroup (Ω ≃ₐ[ℚ] Ω), W.toSubgroup.index ≠ 0 := fun W => have := W.toSubgroup.quotient_finite_of_isOpen W.isOpen; Subgroup.index_ne_zero_of_finite
  obtain ⟨r, r0, r1⟩ : ∃ r : ℕ, r ≠ 0 ∧ d ^ r ∈ characterCongruenceSubgroup₂ _ c 2 := ⟨_, i0 (characterCongruenceSubgroup₂ _ c 2), (MonoidHom.ker _).pow_index_mem d⟩
  replace h : ¬ IsOfFinOrder (cy p ℚ Ω (d ^ r)) := fun u => h (IsOfFinOrder.of_pow (map_pow (cy p ℚ Ω) d r ▸ u) r0)
  replace m := pow_mem m r
  have a : IsClosed (↑(U.toSubgroup ⊓ (cy p ℚ Ω).ker) : Set (Ω ≃ₐ[ℚ] Ω)) := U.isClosed.inter (isClosed_singleton.preimage c)
  have := isCompact_iff_compactSpace.1 a.isCompact
  have : Pf ↥(U.toSubgroup ⊓ (cy p ℚ Ω).ker) := {}
  obtain ⟨l, l1, l2⟩ := exists_continuous_hom_units_torsion_ker (p := p)
  have k : ∀ y ∈ closedZpowers (d ^ r), l.comp (cy p ℚ Ω) y = 1 → y ∈ U.toSubgroup ⊓ (cy p ℚ Ω).ker := fun y u v => ⟨closedZpowers_le U.isClosed m u, (l2 _).2 v (closedZpowers_le (characterCongruenceSubgroup₂ _ c 2).isClosed r1 u)⟩
  let S : Set ↥(U.toSubgroup ⊓ (cy p ℚ Ω).ker) := {g | ∃ w : Ideal (𝓞 Ω), w.IsMaximal ∧ ((p : 𝓞 Ω) ∈ w ∧ g.1 • w = w ∨ g.1 ∈ w.inertia (Ω ≃ₐ[ℚ] Ω))}
  have s : ∀ g, ∀ x ∈ S, conjNormal g x ∈ S := fun g x ⟨w, u, v⟩ => ⟨g • w, Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ _ g), v.imp
    (fun v => ⟨map_natCast (MulSemiringAction.toRingHom _ (𝓞 Ω) g) p ▸ Ideal.smul_mem_pointwise_smul g _ _ v.1, by simp [mul_smul, v.2]⟩) fun v => gal_inertia w g ▸ ⟨_, v, rfl⟩⟩
  obtain ⟨V, v1, v2⟩ := exists_openSubgroup_closedZpowers_mul_ker _ c U m h
  obtain ⟨e, e1⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ U.toSubgroup.index)
  have q0 : p ^ U.toSubgroup.index ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  refine ((iw p ↥(U.toSubgroup ⊓ (cy p ℚ Ω).ker) ⟨(conjNormal (d ^ r)).toMonoidHom, continuous_conjNormal₆.comp (.prodMk_right (d ^ r))⟩ S (subset_antisymm (by rintro _ ⟨x, u, rfl⟩; exact s _ x u) fun x u => ⟨_, s (d ^ r)⁻¹ x u, ?_⟩)
    (fun W => (exists_conjNormal_pow_congr_conj (l.comp (cy p ℚ Ω)) (l1.comp c) a k W).imp fun k u x => ?_) (((he p Ω hp V).image fun Φ => Φ.comp ⟨Subgroup.inclusion v1, continuous_inclusion v1⟩).subset fun φ u => ?_) _ rfl
    ⟨e, fun ⟨f, f1, f2, f3, f4⟩ => f2 (eq_zero_of_vanishing_on_decomposition_groups U m h q0 e1.pow_eq_one (e1.pow_ne_one_of_pos_of_lt (i0 U.1) (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)) f1
      (fun w g u v y => f3 g ⟨w, u, .inl ⟨v, y⟩⟩) f4), norm_sub_one_lt_one_of_pow_prime_pow₂ e1.pow_eq_one, .of_pow (Nat.pos_of_ne_zero q0) (e1.pow_eq_one ▸ isAlgebraic_one)⟩).biUnion
    fun b _ => (Polynomial.nthRoots r b).finite_toSet).subset fun e ⟨f, f1, f2, f3, f4⟩ => Set.mem_biUnion (x := e ^ r)
      ⟨f, f1, f2, fun g ⟨w, u, v⟩ => f3 w g u v, apply_conjNormal_pow (fun x => f4 x _ rfl) r⟩ ((Polynomial.mem_nthRoots (Nat.pos_of_ne_zero r0)).2 rfl)
  rotate_right
  · exact Subtype.ext (show d ^ r * ((d ^ r)⁻¹ * x * (d ^ r)⁻¹⁻¹) * (d ^ r)⁻¹ = x by group)
  · rw [map_pow] at u
    convert u x using 4
    exact congrFun (hom_coe_pow (fun t : MulAut ↥(U.toSubgroup ⊓ (cy p ℚ Ω).ker) => ⇑t) rfl (fun _ _ => rfl) _ _).symm x
  obtain ⟨Φ, t⟩ := exists_extension_of_conjNormal_invariant a (Subgroup.isClosed_topologicalClosure _) v2 φ (conjNormal_invariant_of_mem_closedZpowers φ.continuous u.1) fun x y => by
    obtain ⟨z, z1, z2, z3⟩ := exists_pow_eq_mem_closedZpowers (l.comp (cy p ℚ Ω)) (l1.comp c) (mt (l2 _).1 h) y ((congrArg l x.2.2).trans (map_one l))
    rw [show x = ⟨z, k z z1 z3⟩ ^ p from Subtype.ext z2.symm, map_pow]
    exact toAdd.injective (by simp)
  refine ⟨Φ, fun q q1 q2 g n => ?_, ContinuousMonoidHom.ext fun x => t _ x rfl⟩
  obtain ⟨y, y1, y2⟩ := v2 g
  exact (t g ⟨g, by simpa using mul_mem y2.1 (closedZpowers_le U.isClosed m y1), cy_eq_one_of_mem_inertia q1 q2 n⟩ rfl).trans (u.2 _ ⟨q, q1, .inr n⟩)
end ProPGrothendieck.KummerCharacters₂.E
