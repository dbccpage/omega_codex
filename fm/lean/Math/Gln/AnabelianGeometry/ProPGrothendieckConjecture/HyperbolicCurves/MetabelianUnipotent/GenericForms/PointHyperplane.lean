import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Parts.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.PointClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.SimpleZeros
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.RelationsForceDependence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.JetsAndDerivations

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Submodule
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {n : ℕ} {l : Fin n → Y.Q → ℂ_[p]} {g G : Fin n → X.Ω} {x x' a : Fin n → Qb p}
def pointHyperplane (x : Fin n → Qb p) : Set (Fin n → ℂ_[p]) := {b | ∑ i, b i * x i = 0}
theorem pointHyperplane_eq_of_proportional {c : Qb p} (h : ∀ i, x i = c * x' i) (o : x ≠ 0) : pointHyperplane x = pointHyperplane x' := Set.ext fun b => by
  have : c ≠ 0 := fun e => o (funext fun i => by simp [h, e])
  simp [pointHyperplane, h, PadicComplex.coe_eq, mul_left_comm _ (algebraMap _ ℂ_[p] c), ← Finset.mul_sum, this]
theorem ne_zero_of_pointHyperplane_eq (h : pointHyperplane x = pointHyperplane x') (o : x ≠ 0) : x' ≠ 0 := fun e => o (funext fun i => by
  have := (Set.ext_iff.1 h (Pi.single i 1)).2 (by simp [pointHyperplane, e])
  simpa [pointHyperplane, Pi.single_apply, PadicComplex.coe_eq] using this)
theorem conj_of_pointHyperplane_eq (nh : A.NonhyperellipticSeparation) (sp : ∀ f, A.Lw ⊤ f ↔ f ∈ span (Qb p) (Set.range g)) {V W : A.P} (h : pointHyperplane (fun i => X.ev V (g i)) = pointHyperplane fun i => X.ev W (g i)) : A.AreConjugatePlaces₂ ⊤ V W := nh V W fun H s o => by
  obtain ⟨a, rfl⟩ := (mem_span_range_iff_exists_fun _).1 ((sp _).1 s)
  have e : ∀ V : A.P, X.ev V (∑ i, a i • g i) = 0 ↔ (fun i => (a i : ℂ_[p])) ∈ pointHyperplane fun i => X.ev V (g i) := fun V => by
    rw [(eval_sum_smul_of_mem V.2.1 a fun i => ((sp _).2 (subset_span ⟨i, rfl⟩)).2.1 V).2, ← map_eq_zero (algebraMap (Qb p) ℂ_[p])]
    simp [pointHyperplane, PadicComplex.coe_eq]
  exact (e W).2 (h.le ((e V).1 o))
variable (g G a x) in
def isZeroValueVectorOfCombination : Prop := ∃ (V : X.ValuationRings) (y : Fin n → X.Ω), (IsPlaceTrivialOnConstants ℚ_[p] V ∧ (y = g ∨ y = G) ∧ (∀ i, y i ∈ V) ∧ ∑ i, a i * X.ev V (y i) = 0) ∧ x = fun i => X.ev V (y i)
theorem exists_pointHyperplane_eq_of_dependent (gp : GenericZerosParallelPair) (hp : p ≠ 2) (n6 : 6 ≤ n) (li : LinearIndependent (Qb p) g) (li' : LinearIndependent (Qb p) G) : ∃ F : Set (MvPolynomial (Fin n) (Qb p)), F.Countable ∧ 0 ∉ F ∧ ∀ a, (∀ f ∈ F, MvPolynomial.eval a f ≠ 0) →
    ∀ (I : Type) (y : I → Fin n → Qb p) (i : Fin 4 → I) j (x : Fin 3 → I), y j ∈ span (Qb p) (y '' (Set.range i \ {j})) → y j ≠ 0 → isZeroValueVectorOfCombination g G (y j) a → (∀ k, isZeroValueVectorOfCombination g G (y (x k)) a) →
      (∀ r, i r ≠ j → y (i r) = 0 ∨ i r ∈ Set.range x) → ∃ k, pointHyperplane (y j) = pointHyperplane (y (x k)) := by
  refine (gp p X hp n g G n6 li li').imp fun F h => ⟨h.1, h.2.1, fun a o I y i j x m z b c d => ?_⟩
  choose V w e f using (Fin.forall_fin_succ (P := fun k => isZeroValueVectorOfCombination g G (y (Fin.cons (α := fun _ => I) j x k)) a)).2 ⟨b, c⟩
  obtain ⟨k, c, q⟩ := h.2.2 a o V w e (f 0 ▸ span_le.2 (by
    rintro _ ⟨_, ⟨⟨r, rfl⟩, o⟩, rfl⟩
    obtain q | ⟨k, q⟩ := d r o
    exacts [q ▸ zero_mem _, subset_span ⟨k, q ▸ (f k.succ).symm⟩]) m)
  exact ⟨k, pointHyperplane_eq_of_proportional (fun i => (congrFun (f 0) i).trans ((q i).trans (congrArg _ (congrFun (f k.succ) i).symm))) z⟩
theorem goodForm_of_zerosSimpleOrLeastOrder {m : ℕ} {V : Fin m → A.P} {H : X.Ω} (h : zerosSimpleOrLeastOrder ⊤ (span (Qb p) (Set.range g)) H V) (o : ∀ W : A.P, (fun i => X.ev W (g i)) ≠ 0) : A.Gd ⊤ H :=
  ⟨h.1.1, h.1.2.1, fun W z => (h.1.2.2 W z).resolve_right fun q => o W (funext fun i => ev_eq_of_valuation_sub_c_lt_one W.2.1 (by
    simpa using (q _ (subset_span ⟨i, rfl⟩)).trans_lt ((ev_eq_zero_iff_valuation_lt_one W.2.1 (h.1.1.2.1 W)).1 z)))⟩
theorem eventually_isBoundedHom_sum_smul (A : Cu X Y.Q) (z : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l i)) : ∀ᶠ a : Fin n → Qb p in 𝓝 0, IsBoundedHom ⊤ (∑ i, (a i : ℂ_[p]) • l i) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (continuousOn_pi.2 fun i => (z i).2.1 : ContinuousOn (fun q i => l i q) _)
  refine ((continuous_norm.mul (continuous_const (y := M))).continuousAt.eventually_lt (continuousAt_const (y := 1)) (by simp)).mono fun a o =>
    ⟨(cocycle_finset_sum_and_form_sum (A := A) Y.odd co_holds ⊤ _ z _).1, fun q _ => ?_⟩
  rw [Finset.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => le_trans ?_ o.le
  rw [Pi.smul_apply, norm_smul, PadicComplex.norm_extends]
  exact mul_le_mul (norm_le_pi_norm a i) ((norm_le_pi_norm (fun i => l i q) i).trans (hM q trivial)) (norm_nonneg _) (norm_nonneg _)
theorem exists_open_set_small_free_lines (A : Cu X Y.Q) (T : Finset (Fin n → ℂ_[p])) {R : (Fin n → Qb p) → Prop} (h : ∀ᶠ a in 𝓝 0, R a) {F : Set (MvPolynomial (Fin n) (Qb p))} (c : F.Countable) (z : 0 ∉ F) :
    ∃ D : (Fin n → Qb p) → Prop, (∀ a h, D a → ∀ᶠ t in 𝓝 (0 : Qb p), D (a + t • h)) ∧ (∃ a, D a ∧ ∀ f ∈ F, MvPolynomial.eval a f ≠ 0) ∧
      ∀ a, D a → R a ∧ ∀ w ∈ span ℚ_[p] (T : Set (Fin n → ℂ_[p])), ∑ j, (a j : ℂ_[p]) * w j = 0 → w = 0 := by
  classical
  obtain ⟨U, u1, u2, u3⟩ := eventually_nhds_iff.1 h
  have e : ∀ a h, a ∈ U → ∀ᶠ t in 𝓝 (0 : Qb p), a + t • h ∈ U := fun a h m => (u2.preimage (f := fun t : Qb p => a + t • h) (by fun_prop)).mem_nhds (by simpa using m)
  have o := fun a h (d : a ∈ U ∧ ∀ w ∈ span ℚ_[p] (T : Set (Fin n → ℂ_[p])), ∑ j, (a j : ℂ_[p]) * w j = 0 → w = 0) => (e a h d.1).and (eventually_form_injective_on_finiteDimensional _ h d.2)
  refine ⟨_, o, ?_, fun a d => ⟨u1 a d.1, d.2⟩⟩
  obtain ⟨a, li, -⟩ := exists_linearIndependent_derivationValuesFree placesOfLargeDegree_holds Y.odd A.mp.rc.1 n (Finset.univ.image fun k : T × Fin n => k.1.1 k.2) Set.finite_empty
  obtain ⟨t, t1, t0⟩ := (((e 0 a u3).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  obtain ⟨h, k⟩ := frequently_rational_eval_ne_zero_on_line c z (0 + t • a)
  refine (k.and_eventually (o _ _ ⟨t1, fun w m q => funext fun i => congrArg Subtype.val (Fintype.linearIndependent_iff.1 li (fun i => ⟨w i, ?_⟩) ?_ i)⟩)).exists.elim fun s q => ⟨_, q.2, q.1.2⟩
  · obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun _).1 (show w ∈ span ℚ_[p] (Set.range fun k : T => k.1) by simpa using m)
    rw [Finset.sum_apply]
    exact sum_mem fun j _ => IntermediateField.smul_mem _ (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i)))))
  · refine mul_left_cancel₀ ((map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 t0) (((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)).trans (q.trans (mul_zero _).symm))
    simp [PadicComplex.coe_eq, IntermediateField.smul_def]
    ring
theorem signed_sum_four_mem_iInf_nearCoboundaries (A : Cu X Y.Q) {D : Set X.Ω} (fD : D.Finite) {T : Finset (Fin n → ℂ_[p])} (ij : ∀ w ∈ span ℚ_[p] (T : Set (Fin n → ℂ_[p])), ∑ j, (a j : ℂ_[p]) * w j = 0 → w = 0)
    (aK : ∀ i, a i ∈ Cu.Kf (fixingSubgroupOverInertia D)) {k' : Fin 4 → X.Au → Fin n → ℂ_[p]} (k : Fin 4 → X.Au → Fin n → ℂ_[p]) (h : ∀ r, k r ∈ twistedCocycles (fixingSubgroupOverInertia D) T ∧ k' r - k r ∈ ⨅ r, nearCoboundaries (fixingSubgroupOverInertia D) T r) {c} (hc : c ∈ closedSpanAddSubgroup T ∧ twistedCoboundaryHom X c ∈ twistedCocycles (fixingSubgroupOverInertia D) T)
    (nr : HoldsNearIdentity₃ X fun s => s ∈ fixingSubgroupOverInertia D → ∀ d : (Fin n → ℂ_[p]) → ℂ_[p], (∀ w, d w = ∑ i, a i * w i) → d (k 0 s) - d (k 1 s) - d (k 2 s) + d (k 3 s) = zC p (X.χ s) * X.res s • d c - d c) :
    ∑ r, (![1, -1, -1, 1] : Fin 4 → ℤ) r • k' r ∈ ⨅ r, nearCoboundaries (fixingSubgroupOverInertia D) T r := by
  have := add_mem (sum_mem (t := Finset.univ) fun r _ => zsmul_mem (h r).2 (![1, -1, -1, 1] r)) (mem_iInf_nearCoboundaries_of_relation_on_free_line Y.odd A.mp.rc.1 fD ij aK (sum_mem (t := Finset.univ) fun r _ => zsmul_mem (h r).1 (![1, -1, -1, 1] r))
    hc.1 hc.2 (nearOne_mono nr fun s q m => Eq.trans (by simp [Fin.sum_univ_four, mul_add, Finset.sum_add_distrib, sub_eq_add_neg]) (q m (fun w => ∑ i, a i * w i) fun _ => rfl)))
  simpa only [smul_sub, Finset.sum_sub_distrib, sub_add_cancel] using this
end ProPGrothendieck.HyperbolicCurves
