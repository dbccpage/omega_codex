import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.PointHyperplane
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.MovingZeros

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Submodule
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] {A : Cu X Q} {n : ℕ} {l : Fin n → Q → ℂ_[p]} {g G : Fin n → X.Ω} {a : Fin n → Qb p}
abbrev curveGroupMapOfUnramified {π : X.Au → P} (mp : IsUnramifiedContinuousMap X A.t A.B A.J π) : Cu X P := ⟨A.t, A.B, A.J, π, mp⟩
theorem conjugate_of_eval_kernel_eq (nh : A.NonhyperellipticSeparation) (sp : ∀ f, A.Lw ⊤ f ↔ f ∈ span (Qb p) (Set.range g)) {V W : A.P} (h : pointHyperplane (fun i => X.ev V (g i)) = pointHyperplane fun i => X.ev W (g i)) : A.AreConjugatePlaces₂ ⊤ V W := nh V W fun H s o => by
  obtain ⟨a, rfl⟩ := (mem_span_range_iff_exists_fun _).1 ((sp _).1 s)
  have e : ∀ V : A.P, X.ev V (∑ i, a i • g i) = 0 ↔ (fun i => (a i : ℂ_[p])) ∈ pointHyperplane fun i => X.ev V (g i) := fun V => by
    rw [(eval_sum_smul_of_mem V.2.1 a fun i => ((sp _).2 (subset_span ⟨i, rfl⟩)).2.1 V).2, ← map_eq_zero (algebraMap (Qb p) ℂ_[p])]
    simp [pointHyperplane, PadicComplex.coe_eq]
  exact (e W).2 (h.le ((e V).1 o))
theorem good_form_of_zerosSimpleOrLeastOrder {m : ℕ} {V : Fin m → A.P} {H : X.Ω} (h : zerosSimpleOrLeastOrder ⊤ (span (Qb p) (Set.range g)) H V) (o : ∀ W : A.P, (fun i => X.ev W (g i)) ≠ 0) : A.Gd ⊤ H :=
  ⟨h.1.1, h.1.2.1, fun W z => (h.1.2.2 W z).resolve_right fun q => o W (funext fun i => ev_eq_of_valuation_sub_c_lt_one W.2.1 (by
    simpa using (q _ (subset_span ⟨i, rfl⟩)).trans_lt ((ev_eq_zero_iff_valuation_lt_one W.2.1 (h.1.1.2.1 W)).1 z)))⟩
theorem weight_class_sub {k : ℕ} {a b : Q → ℂ_[p]} (h : A.HasWeight₂ ⊤ k a) (h' : A.HasWeight₂ ⊤ k b) : A.HasWeight₂ ⊤ k (a - b) :=
  ⟨by simpa [neg_add_eq_sub] using d1_lin (-1) h'.1 h.1, nearOne_mono (nearOne_and h.2 h'.2) fun s o κ g u m => by
    rw [Pi.sub_apply, Pi.sub_apply, o.1 κ g u m, o.2 κ g u m, ← mul_sub]
    exact congrArg _ (map_sub (galoisExtendCompletion _) _ _).symm⟩
variable (hp : p ≠ 2)
include hp
theorem small_free_lines_open_generic (A : Cu X Q) (T : Finset (Fin n → ℂ_[p])) {R : (Fin n → Qb p) → Prop} (h : ∀ᶠ a in 𝓝 0, R a) {F : Set (MvPolynomial (Fin n) (Qb p))} (c : F.Countable) (z : 0 ∉ F) :
    ∃ D : (Fin n → Qb p) → Prop, (∀ a h, D a → ∀ᶠ t in 𝓝 (0 : Qb p), D (a + t • h)) ∧ (∃ a, D a ∧ ∀ f ∈ F, MvPolynomial.eval a f ≠ 0) ∧
      ∀ a, D a → R a ∧ ∀ w ∈ span ℚ_[p] (T : Set (Fin n → ℂ_[p])), ∑ j, (a j : ℂ_[p]) * w j = 0 → w = 0 := by
  classical
  obtain ⟨U, u1, u2, u3⟩ := eventually_nhds_iff.1 h
  have e : ∀ a h, a ∈ U → ∀ᶠ t in 𝓝 (0 : Qb p), a + t • h ∈ U := fun a h m => (u2.preimage (f := fun t : Qb p => a + t • h) (by fun_prop)).mem_nhds (by simpa using m)
  have o := fun a h (d : a ∈ U ∧ ∀ w ∈ span ℚ_[p] (T : Set (Fin n → ℂ_[p])), ∑ j, (a j : ℂ_[p]) * w j = 0 → w = 0) => (e a h d.1).and (eventually_form_injective_on_finiteDimensional _ h d.2)
  refine ⟨_, o, ?_, fun a d => ⟨u1 a d.1, d.2⟩⟩
  obtain ⟨a, li, -⟩ := exists_linearIndependent_derivationValuesFree placesOfLargeDegree_holds hp A.mp.rc.1 n (Finset.univ.image fun k : T × Fin n => k.1.1 k.2) Set.finite_empty
  obtain ⟨t, t1, t0⟩ := (((e 0 a u3).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  obtain ⟨h, k⟩ := frequently_rational_eval_ne_zero_on_line c z (0 + t • a)
  refine (k.and_eventually (o _ _ ⟨t1, fun w m q => funext fun i => congrArg Subtype.val (Fintype.linearIndependent_iff.1 li (fun i => ⟨w i, ?_⟩) ?_ i)⟩)).exists.elim fun s q => ⟨_, q.2, q.1.2⟩
  · obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun _).1 (show w ∈ span ℚ_[p] (Set.range fun k : T => k.1) by simpa using m)
    rw [Finset.sum_apply]
    exact sum_mem fun j _ => IntermediateField.smul_mem _ (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i)))))
  · refine mul_left_cancel₀ ((map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 t0) (((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)).trans (q.trans (mul_zero _).symm))
    simp [PadicComplex.coe_eq, IntermediateField.smul_def]
    ring
theorem alternating_sum_mem_iInf_nearCoboundaries (A : Cu X Q) {D : Set X.Ω} (fD : D.Finite) {T : Finset (Fin n → ℂ_[p])} (ij : ∀ w ∈ span ℚ_[p] (T : Set (Fin n → ℂ_[p])), ∑ j, (a j : ℂ_[p]) * w j = 0 → w = 0)
    (aK : ∀ i, a i ∈ Cu.Kf (fixingSubgroupOverInertia D)) {k' : Fin 4 → X.Au → Fin n → ℂ_[p]} (k : Fin 4 → X.Au → Fin n → ℂ_[p]) (h : ∀ r, k r ∈ twistedCocycles (fixingSubgroupOverInertia D) T ∧ k' r - k r ∈ ⨅ r, nearCoboundaries (fixingSubgroupOverInertia D) T r) {c} (hc : c ∈ closedSpanAddSubgroup T ∧ twistedCoboundaryHom X c ∈ twistedCocycles (fixingSubgroupOverInertia D) T)
    (nr : HoldsNearIdentity₃ X fun s => s ∈ fixingSubgroupOverInertia D → ∀ d : (Fin n → ℂ_[p]) → ℂ_[p], (∀ w, d w = ∑ i, a i * w i) → d (k 0 s) - d (k 1 s) - d (k 2 s) + d (k 3 s) = zC p (X.χ s) * X.res s • d c - d c) :
    ∑ r, (![1, -1, -1, 1] : Fin 4 → ℤ) r • k' r ∈ ⨅ r, nearCoboundaries (fixingSubgroupOverInertia D) T r := by
  have := add_mem (sum_mem (t := Finset.univ) fun r _ => zsmul_mem (h r).2 (![1, -1, -1, 1] r)) (mem_iInf_nearCoboundaries_of_relation_on_free_line hp A.mp.rc.1 fD ij aK (sum_mem (t := Finset.univ) fun r _ => zsmul_mem (h r).1 (![1, -1, -1, 1] r))
    hc.1 hc.2 (nearOne_mono nr fun s q m => Eq.trans (by simp [Fin.sum_univ_four, mul_add, Finset.sum_add_distrib, sub_eq_add_neg]) (q m (fun w => ∑ i, a i * w i) fun _ => rfl)))
  simpa only [smul_sub, Finset.sum_sub_distrib, sub_add_cancel] using this
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem eventually_isBoundedHom_sum (A : Cu X Q) (z : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l i)) : ∀ᶠ a : Fin n → Qb p in 𝓝 0, IsBoundedHom ⊤ (∑ i, (a i : ℂ_[p]) • l i) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (continuousOn_pi.2 fun i => (z i).2.1 : ContinuousOn (fun q i => l i q) _)
  refine ((continuous_norm.mul (continuous_const (y := M))).continuousAt.eventually_lt (continuousAt_const (y := 1)) (by simp)).mono fun a o =>
    ⟨(cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ _ z _).1, fun q _ => ?_⟩
  rw [Finset.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => le_trans ?_ o.le
  rw [Pi.smul_apply, norm_smul, PadicComplex.norm_extends]
  exact mul_le_mul (norm_le_pi_norm a i) ((norm_le_pi_norm (fun i => l i q) i).trans (hM q trivial)) (norm_nonneg _) (norm_nonneg _)
theorem near_one_exists_galois_action (tg : A.IsProPGroupOfCurve₂) : HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ ∀ u, u⁻¹ * κ u ∈ (⊤ : Subgroup Q) := ((galoisActionAndLayers_holds p X hp _ A tg).2.2.1 ⊤).1
theorem wv_linear_combination_and_bz_eq_ev (h : ∀ i, A.HasWeight₂ ⊤ 1 (l i) ∧ A.Lw ⊤ (g i) ∧ ∀ V, A.bz 1 (l i) V = X.ev V (g i)) (a : Fin n → Qb p) :
    A.HasWeight₂ ⊤ 1 (∑ i, (a i : ℂ_[p]) • l i) ∧ ∀ V, A.bz 1 (∑ i, (a i : ℂ_[p]) • l i) V = X.ev V (∑ i, a i • g i) := by
  obtain ⟨z, b⟩ := cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ .univ (fun i => (h i).1.1) fun i => (a i : ℂ_[p])
  refine ⟨⟨z, nearOne_mono (nearOne_and (nearOne_forall fun i => (h i).1.2) (nearOne_forall fun i => nearOne_res_smul_eq (a i))) fun s o κ k u m => ?_⟩, fun V => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [galois_smul_sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [o.1 i κ k u m, o.2 i]; ring
  · rw [b, (eval_sum_smul_of_mem V.2.1 a fun i => (h i).2.1.2.1 V).2]
    simp [(h _).2.2, PadicComplex.coe_eq, Algebra.smul_def]
omit hp in
theorem hom_sum_and_map_sum {A₀ : Cu X P} {u} (q : IsInjectiveLinearOnHoms A₀ A u) (z : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l i)) (b : Fin n → ℂ_[p]) (T : Finset (Fin n)) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (∑ i ∈ T, b i • l i) ∧ u (∑ i ∈ T, b i • l i) = ∑ i ∈ T, b i • u (l i) := by
  induction T using Finset.cons_induction with
  | empty => exact ⟨d1_zero _, by simpa using (q.1 0 (d1_zero _)).2.2 1 0 (d1_zero _)⟩
  | cons i T _ o => rw [Finset.sum_cons, Finset.sum_cons, (q.1 _ (z i)).2.2 _ _ o.1, o.2]; exact ⟨d1_lin _ (z i) o.1, rfl⟩
variable [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
theorem zeros_move_with_classes_on_smaller_curve {m : ℕ} {π : X.Au → P} (mp : IsUnramifiedContinuousMap X A.t A.B A.J π) (sp : ∀ f ∈ span (Qb p) (Set.range G), A.Lw ⊤ f) (sp₀ : ∀ f ∈ span (Qb p) (Set.range G), (curveGroupMapOfUnramified mp).Lw ⊤ f) (t0 : (curveGroupMapOfUnramified mp).IsProPGroupOfCurve₂) (tg : A.IsProPGroupOfCurve₂) {κ : Type} [Finite κ] {l : κ → Fin n → Q → ℂ_[p]} (wv : ∀ c i, A.HasWeight₂ ⊤ 1 (l c i)) {a} {V : Fin m → A.P}
    (zs : zerosSimpleOrLeastOrder (A := curveGroupMapOfUnramified mp) ⊤ (Submodule.span (Qb p) (Set.range G)) (∑ i, a i • G i) V) : ∃ D₀ : Set X.Ω, D₀.Finite ∧ ∀ D ⊇ D₀, D.Finite → ∀ T, (∀ c q, (l c · q) ∈ closedSpanAddSubgroup T) → isCurveZeroState (A := curveGroupMapOfUnramified mp) (fixingSubgroupOverInertia D) G a V ∧
      statesAdmitSmallMoves (Cu.Kf (fixingSubgroupOverInertia D)) (nearCoboundaries (fixingSubgroupOverInertia D) T) (isCurveZeroState (A := curveGroupMapOfUnramified mp) (fixingSubgroupOverInertia D) G) (fun V (x : κ × Fin m) j => X.ev (V x.2) (G j)) (fun V x => pointCocycleClass A (l x.1) (V x.2)) {x | ∃ i, A.bz 1 (l x.1 i) ≠ 0} ∧
      ∀ c, (∀ W, A.IsOrbitStablePlace ⊤ (fixingSubgroupOverInertia D) W → pointCocycleClass A (l c) W ∈ twistedCocycles (fixingSubgroupOverInertia D) T ∧ ∀ W', A.AreConjugatePlaces₂ ⊤ W W' → A.IsOrbitStablePlace ⊤ (fixingSubgroupOverInertia D) W' ∧ pointCocycleClass A (l c) W - pointCocycleClass A (l c) W' ∈ ⨅ r, nearCoboundaries (fixingSubgroupOverInertia D) T r) ∧
        ∀ q, twistedCoboundaryHom X (l c · q) ∈ twistedCocycles (fixingSubgroupOverInertia D) T := by
  have lg := fun i => sp _ (Submodule.subset_span ⟨i, rfl⟩)
  have ls := fun h => sp _ ((Submodule.mem_span_range_iff_exists_fun (Qb p) (v := G)).2 ⟨h, rfl⟩)
  obtain ⟨D₀, f₀, h₀⟩ := exists_subgroup_liesOverRationalPointOutside hp tg (S := Set.range G) (by rintro _ ⟨i, rfl⟩; exact (lg i).1) (Set.finite_range _) V
  obtain ⟨D₁, f₁, h₁⟩ := nearOne_forall fun c => nearOne_forall fun i => (wv c i).2
  obtain ⟨D₂, f₂, h₂⟩ := exists_subgroup_liesOverRationalPointOutside hp t0 (S := ∅) (Set.empty_subset _) Set.finite_empty V
  refine ⟨_, ((f₀.union f₁).union (Set.finite_range (X.c ∘ a))).union f₂, fun D o fD T hT => ?_⟩
  obtain ⟨Γ', -, gs', -, le', dc'⟩ := h₂ D (fun _ h => o (.inr h)) fD
  replace o := Set.subset_union_left.trans o
  obtain ⟨Γ, g1, gs, rt, le, dc⟩ := h₀ D (fun _ h => o (.inl (.inl h))) fD
  obtain rfl : Γ = Γ' := le_antisymm (fun s m => let ⟨_, a, b⟩ := dc s m; (Γ'.mul_mem_cancel_left (gs'.2.1.ge ⟨a, trivial⟩).1).1 (le' b))
    fun s m => let ⟨_, a, b⟩ := dc' s m; (Γ.mul_mem_cancel_left (gs.2.1.ge ⟨a, trivial⟩).1).1 (le b)
  have z := fun c i => (wv c i).1
  have eq := fun c s m κ k i => hom_galois_cyclotomic_equivariant_extend dc (z c i) (fun s m κ k q => by simpa using h₁ s (pointwiseFixer_antitone (fun _ h => o (.inl (.inr h))) m.1) c i κ k q trivial) s m κ k
  have fG : ∀ a : Fin n → Qb p, (∀ i, a i ∈ Cu.Kf (fixingSubgroupOverInertia D)) → ∀ s ∈ Γ, s (∑ i, a i • G i) = ∑ i, a i • G i := fun a k s m => (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => by
    rw [Algebra.smul_def, ← c_eq_algebraMap₂, map_mul, ← c_res_eq_apply_c, res_apply_eq_of_mem_fixedField dc (k i) m, mem_Fx_iff_forall_apply_eq.1 (g1 m) _ ⟨i, rfl⟩])
  have ev : ∀ (W : A.P) h, X.ev W (∑ i, h i • G i) = h ⬝ᵥ fun j => X.ev W (G j) := fun W h => (sum_smul_mem_and_eval_sum W.2.1 h fun i => (lg i).2.1 W).2
  refine ⟨⟨zs, fun i => (kf_mem _ _).2 fun s m => X.c.injective ((c_res_apply s _).trans (mem_Fx_iff_forall_apply_eq.1 m.1 _ (o (.inr ⟨i, rfl⟩)))), fun i s m => rt i s (le m)⟩, fun a V st => ?_,
    fun c => ⟨fun W r => ⟨pointCocycleClass_mem_twistedCocycles gs le (z c) (eq c) (hT c) r, fun W' => pointCocycleClass_sub_mem_nearCoboundaries_of_conj gs le (z c) (eq c) (hT c) r⟩, twistedCoboundaryHom_mem_twistedCocycles gs le (eq c) (hT c)⟩⟩
  replace rt := fun i => liesOverRationalPointOutside_of_subgroup dc (st.2.2 i)
  have gz : ∀ k, X.ev (V k) (∑ i, a i • G i) = 0 := fun k => (st.1.2.2 _).2 ⟨k, 1, ⟨one_mem _, trivial⟩, one_smul _ _⟩
  refine ⟨fun x j => (kf_mem _ _).2 fun s m => by rw [← mv_ev gs (le m) (rt _) (lg j).1 ((lg j).2.1 _), mem_Fx_iff_forall_apply_eq.1 (g1 (le m)) _ ⟨j, rfl⟩], fun h hK r => ?_⟩
  obtain ⟨ε, e0, hε⟩ := eventually_nhds_zero_iff_norm_le.1 (eventually_all.2 fun x : κ × Fin m => pointCocycleClass_sub_mem_nearCoboundaries_of_near gs le (z x.1) (eq x.1) (hT x.1) hp tg (rt x.2) r)
  obtain ⟨ρ, b, r1, sh, E⟩ := exists_rational_near_zeros_of_moved_form hp sp₀ gs' fG st rt hK e0
  replace E := E.mono (q := fun t => t ∈ Cu.Kf (fixingSubgroupOverInertia D) → ∃ W, isSmallStateMove (nearCoboundaries (fixingSubgroupOverInertia D) T) (isCurveZeroState (A := curveGroupMapOfUnramified mp) (fixingSubgroupOverInertia D) G) (fun V (x : κ × Fin m) j => X.ev (V x.2) (G j)) (fun V x => pointCocycleClass A (l x.1) (V x.2)) a h V r t W ∧
      ∀ c k Y, A.IsNearbyPlace (V k) ρ (b k) Y → X.ev Y (∑ i, a i • G i) + t * X.ev Y (∑ i, h i • G i) = 0 → pointCocycleClass A (l c) (W k) - pointCocycleClass A (l c) Y ∈ ⨅ r, nearCoboundaries (fixingSubgroupOverInertia D) T r) fun t u tK => by
    obtain ⟨W, zw, w⟩ := u tK
    have q := fun c k Y y (e : X.ev Y.1 (∑ i, a i • G i) + t * X.ev Y.1 (∑ i, h i • G i) = 0) => (pointCocycleClass_sub_mem_nearCoboundaries_of_conj gs le (z c) (eq c) (hT c) (fun s m => (w k).2.1 s (le m))
      ((w k).2.2 Y y (by rwa [ev, add_dotProduct, smul_dotProduct, ← ev, ← ev]))).2
    exact ⟨W, ⟨⟨zw, fun i => add_mem (st.2.1 i) (mul_mem tK (hK i)), fun k s m => (w k).2.1 s (le m)⟩, fun x => ⟨hε ρ r1 x _ _ (sh _) (w _).1 (w _).2.1,
      fun e => q _ _ _ (sh _).2.1 (by rw [gz, ev, e, mul_zero, add_zero])⟩⟩, q⟩
  refine ⟨E.mono fun t u tK => (u tK).imp fun _ => And.left, fun x nz e e1 nH => ((exists_moved_zero_class_notMem_nearCoboundaries (T := T) gs (z x.1) (eq x.1) hp tg primitivesFromValuesAndPairing_holds dc (rt x.2) (sh x.2) (ls a) (ls h) (fG a st.2.1) (fG h hK) (gz _)
    (ev _ h ▸ nH) nz e1).and_eventually E).mono fun t ⟨⟨t1, U, u1, u2, u3⟩, u⟩ => ?_⟩
  have tK := (kf_mem _ _).2 fun s m => t1 s (le m)
  obtain ⟨W, w1, w2⟩ := u tK
  exact ⟨tK, W, w1, fun o => u3 (by simpa [smul_sub] using sub_mem o (zsmul_mem (w2 x.1 x.2 U u1 u2) e))⟩
end ProPGrothendieck.HyperbolicCurves
