import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.Proportionality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.FormInjectivity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem aeval_mem_and_residue_aeval₃ {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {I : Type} {x : I → X.Ω} (h : ∀ i, x i ∈ V) (q : MvPolynomial I (Qb p)) :
    MvPolynomial.aeval x q ∈ V ∧ X.ev V (MvPolynomial.aeval x q) = MvPolynomial.eval (fun i => X.ev V (x i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa [c_eq_algebraMap₂] using And.intro (c_mem_valuationSubring v a) (placeValue_const v a)
  | add a b c d => rw [map_add, map_add, place_ev_add v c.1 d.1, c.2, d.2]; exact ⟨add_mem c.1 d.1, rfl⟩
  | mul_X a i c => rw [map_mul, map_mul, MvPolynomial.aeval_X, place_ev_mul v c.1 (h i), c.2, MvPolynomial.eval_X]; exact ⟨mul_mem c.1 (h i), rfl⟩
theorem exists_algEquiv_of_equal_values (hp : p ≠ 2) {I : Type} {x y : I → X.Ω} {t : X.Ω} {i : I} (ht : Transcendental (Qb p) t) (hx : Transcendental (Qb p) (x i)) (hy : Transcendental (Qb p) (y i))
    (h : ∃ᶠ z in cofinite, ∃ V ∈ X.PP t {z}, ∃ W, IsPlaceTrivialOnConstants ℚ_[p] W ∧ ∀ k, y k ∈ V ∧ x k ∈ W ∧ X.ev V (y k) = X.ev W (x k)) : ∃ θ : X.Ω ≃ₐ[Qb p] X.Ω, ∀ k, θ (x k) = y k := by
  obtain ⟨φ, h1, s1⟩ := i3_gen (k := Qb p) x rfl
  obtain ⟨ψ, h2, s2⟩ := i3_gen (k := Qb p) y rfl
  have e : ∀ {V W : X.ValuationRings}, IsPlaceTrivialOnConstants ℚ_[p] V → IsPlaceTrivialOnConstants ℚ_[p] W → (∀ k, y k ∈ V ∧ x k ∈ W ∧ X.ev V (y k) = X.ev W (x k)) → ∀ q : MvPolynomial I (Qb p), X.ev V (MvPolynomial.aeval y q) = X.ev W (MvPolynomial.aeval x q) :=
    fun v w k q => by rw [(aeval_mem_and_residue_aeval₃ v (fun i => (k i).1) q).2, (aeval_mem_and_residue_aeval₃ w (fun i => (k i).2.1) q).2]; simp only [(k _).2.2]
  obtain ⟨θ, hθ⟩ := C.is1_frac φ ψ (fun q => by
    rw [Subtype.ext_iff, Subtype.ext_iff, h1, h2]
    refine ⟨fun o => by_contra fun n => ?_, fun o => by_contra fun n => ?_⟩
    · obtain ⟨z, ⟨V, v, W, w, k⟩, a⟩ := (h.and_eventually (((ev_holds₂ p X hp).2 t ht).2.2 _ n)).exists
      exact ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (a V v)).2 (by rw [e v.1 w k, o]; exact place_ev_zero w)
    · obtain ⟨z, ⟨V, v, W, w, k⟩, a⟩ := (h.and_eventually (eventually_places_over_mem_compl hp hy ht (((ev_holds₂ p X hp).2 _ hx).2.2 _ n))).exists
      exact ((valuation_eq_one_iff_mem_and_ev_ne_zero w).1 (not_not.1 (a V v).2.2 W ⟨w, (k i).2.1, (k i).2.2.symm⟩)).2 (by rw [← e v.1 w k, o]; exact place_ev_zero v.1)) s1 s2
  have := isAlgebraic_of_mem_of_transcendental (IntermediateField.subset_adjoin (Qb p) _ (Set.mem_range_self i)) hx
  have := isAlgebraic_of_mem_of_transcendental (IntermediateField.subset_adjoin (Qb p) _ (Set.mem_range_self i)) hy
  have : IsAlgClosure (IntermediateField.adjoin (Qb p) (Set.range x)) X.Ω := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure (IntermediateField.adjoin (Qb p) (Set.range y)) X.Ω := ⟨inferInstance, inferInstance⟩
  have k : ∀ q, IsAlgClosure.equivOfEquiv X.Ω X.Ω θ (MvPolynomial.aeval x q) = MvPolynomial.aeval y q := fun q => by
    rw [← h1, ← h2, ← hθ]; exact IsAlgClosure.equivOfEquiv_algebraMap X.Ω X.Ω θ _
  exact ⟨AlgEquiv.ofRingEquiv (f := IsAlgClosure.equivOfEquiv X.Ω X.Ω θ) fun c => by simpa using k (.C c), fun j => by simpa using k (.X j)⟩
variable {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q}
theorem trivial_cocycle_smul_add {l m : Q → ℂ_[p]} (a : ℂ_[p]) (h : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (k : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (a • l + m) :=
  ⟨continuousOn_const, (h.2.1.const_smul a).add k.2.1, rfl, fun x u y v => ⟨by simp, by simp [(h.2.2.2 x u y v).2, (k.2.2.2 x u y v).2]; ring⟩⟩
theorem cocycle_sum_smul_and_map_eq_zero {Φ : (Q → ℂ_[p]) → ℂ_[p]} (h : ∀ a l m, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m → Φ (a • l + m) = a * Φ l + Φ m) {I : Type} (T : Finset I) (a : I → ℂ_[p]) {l : I → Q → ℂ_[p]}
    (k : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l i) ∧ Φ (l i) = 0) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (∑ i ∈ T, a i • l i) ∧ Φ (∑ i ∈ T, a i • l i) = 0 := by
  induction T using Finset.cons_induction with
  | empty => exact ⟨d1_zero _, by simpa using h 1 0 0 (d1_zero _) (d1_zero _)⟩
  | cons i T _ o => rw [Finset.sum_cons, h _ _ _ (k i).1 o.1, (k i).2, o.2]; exact ⟨trivial_cocycle_smul_add _ (k i).1 o.1, by simp⟩
theorem eventually_places_of_eventually_cofinite {R : X.ValuationRings → Prop} (h : ∀ᶠ z in cofinite, ∀ V ∈ X.PP A.t {z}, R V) : ∀ᶠ V in A.𝓩, R V.1 :=
  eventually_comap.2 (h.mono fun _ k V e => k V ⟨V.2.1, V.2.2.1, e⟩)
theorem mem_geometric_of_fixes_logForm_ratios (hp : p ≠ 2) (tg : A.IsProPGroupOfCurve₂) (nh : A.NonhyperellipticSeparation) {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup X.ConstantField₃) {G : X.Ω} (g0 : G ≠ 0) (h : ∀ H, A.Lw ⊤ H → s H * G = s G * H) : s ∈ A.J := by
  obtain ⟨M, -, -, -, hJ, -⟩ := tg
  refine hJ ▸ mem_Fx_iff_forall_apply_eq.2 fun f m => by_contra fun n => ?_
  have f0 : f ≠ 0 := fun e => n (by rw [e, map_zero])
  have ht := A.mp.rc.1
  have cs : ∀ a, s (X.c a) = X.c a := fun a => mem_Fx_iff_forall_apply_eq.1 hs _ ⟨a, rfl⟩
  obtain ⟨-, ne, u⟩ := (ev_holds₂ p X hp).2 _ ht
  have st : Transcendental (Qb p) (s A.t) := fun q => by
    obtain ⟨a, e⟩ := isAlgebraic_Qb_iff_mem_Cs.1 q
    exact ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, s.injective ((cs a).trans e)⟩)
  obtain ⟨z, ⟨⟨a1, a2⟩, a3, a4⟩, ⟨a5, a6⟩, a7⟩ := ((((eventually_places_over_mem_compl hp ht ht A.mp.rc.2.1).and (eventually_places_over_mem_compl hp st ht A.mp.rc.2.1)).and ((u _ (sub_ne_zero.2 n)).and (u _ f0))).and
    (((u _ ((map_ne_zero s).2 f0)).and (u _ g0)).and (u _ ((map_ne_zero s).2 g0)))).exists
  obtain ⟨W, w⟩ := (ne z).1
  obtain ⟨V, rfl⟩ : ∃ V, s • V = W := ⟨_, smul_inv_smul s W⟩
  have v : IsPlaceTrivialOnConstants ℚ_[p] V := by simpa using Pl_smul_valuationSubring w.1 s⁻¹
  have U := fun {x} => (valuation_eq_one_iff_mem_and_ev_ne_zero w.1 (f := x)).1
  have tV := apply_mem_smul_valuationSubring_iff.1 (a2 _ w).2.1
  have fV := apply_mem_smul_valuationSubring_iff.1 (U (a5 _ w)).1
  obtain ⟨g, ⟨gJ, -⟩, e⟩ := nh ⟨V, v, tV, ev_smul_apply_of_fixes_c v cs tV ▸ (a2 _ w).2.2⟩ ⟨_, a1 _ w⟩ fun H l o => by
    have := congrArg (X.ev (s • V)) (h H l)
    have m1 : H ∈ V := l.2.1 ⟨V, v, tV, ev_smul_apply_of_fixes_c v cs tV ▸ (a2 _ w).2.2⟩
    rw [place_ev_mul w.1 (apply_mem_smul_valuationSubring_iff.2 m1) (U (a6 _ w)).1, place_ev_mul w.1 (U (a7 _ w)).1 (l.2.1 ⟨_, a1 _ w⟩), ev_smul_apply_of_fixes_c v cs m1, o, zero_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (U (a7 _ w)).2
  have := ev_smul_apply_of_fixes_c v (fun a => mem_Fx_iff_forall_apply_eq.1 (A.mp.rc.2.2.1 gJ) _ ⟨a, rfl⟩) fV
  rw [show g • V = s • V from e, mem_Fx_iff_forall_apply_eq.1 (hJ ▸ gJ) f m, ← ev_smul_apply_of_fixes_c v cs fV] at this
  exact (U (a3 _ w)).2 (by rw [place_ev_sub w.1 (U (a5 _ w)).1 (U (a4 _ w)).1, this, sub_self])
theorem exists_transcendental_logForm_ratio (hp : p ≠ 2) (nh : A.NonhyperellipticSeparation) {n : ℕ} {G : Fin n → X.Ω} (li : LinearIndependent (Qb p) G) (lw : ∀ f, A.Lw ⊤ f ↔ f ∈ Submodule.span (Qb p) (Set.range G)) :
    ∃ i j, Transcendental (Qb p) (G i / G j) := by
  by_contra! h
  obtain ⟨g, g0, hg⟩ : ∃ g ≠ 0, ∀ i, G i ∈ Submodule.span (Qb p) {g} := by
    rcases n with _ | n
    · exact ⟨1, one_ne_zero, nofun⟩
    refine ⟨G 0, li.ne_zero 0, fun i => ?_⟩
    obtain ⟨c, e⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (not_not.1 (h i 0))
    exact Submodule.mem_span_singleton.2 ⟨c, by rw [Algebra.smul_def, ← c_eq_algebraMap₂, e, div_mul_cancel₀ _ (li.ne_zero 0)]⟩
  have ht := A.mp.rc.1
  obtain ⟨-, ne, u⟩ := (ev_holds₂ p X hp).2 _ ht
  have o := eventually_places_over_mem_compl hp ht ht A.mp.rc.2.1
  obtain ⟨z, a1, a2⟩ := (o.and (u _ g0)).exists
  obtain ⟨y, b1, b2⟩ := (o.and (eventually_cofinite_ne z)).exists
  obtain ⟨V, v⟩ := (ne z).1
  obtain ⟨W, w⟩ := (ne y).1
  obtain ⟨s, ⟨sJ, -⟩, e⟩ := nh ⟨V, a1 V v⟩ ⟨W, b1 W w⟩ fun H l q => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (Submodule.span_le.2 (Set.range_subset_iff.2 hg) ((lw H).1 l))
    obtain ⟨k1, k2⟩ := (valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (a2 V v)
    rw [Algebra.smul_def, ← c_eq_algebraMap₂, place_ev_c_mul v.1 _ k1] at q
    rw [(mul_eq_zero.1 q).resolve_right k2, zero_smul, place_ev_zero w.1]
  have := smul_mem_PP_of_mem_Fx_insert_Cs (re_le A.mp.rc A.mp.ft sJ) v
  rw [show s • V = W from e] at this
  exact b2 (w.2.2.symm.trans this.2.2)
theorem exists_algebraic_coeffs_of_weight_one (hp : p ≠ 2) (ga : HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ) {m n : ℕ} {e : Fin m → Q → ℂ_[p]} {l : Fin n → Q → ℂ_[p]} (he : ∀ i, A.HasWeight₂ ⊤ 0 (e i)) (hl : ∀ i, A.HasWeight₂ ⊤ 1 (l i))
    (un : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → ∃! a : (Fin m → ℂ_[p]) × (Fin n → ℂ_[p]), ∀ u ∈ (⊤ : Subgroup Q), c u = ∑ i, a.1 i * e i u + ∑ i, a.2 i * l i u) {c} (hc : A.HasWeight₂ ⊤ 1 c) :
    ∃ b : Fin n → Qb p, ∀ u, c u = ∑ i, (b i : ℂ_[p]) * l i u := by
  obtain ⟨b, h⟩ := exists_eq_sum_mul_of_wv hp (O := ⊤) (nearOne_mono ga fun s k => k.imp fun _ a => ⟨a, fun _ => trivial⟩) he hl un hc
  suffices ∀ i, ∃ a : Qb p, b i = a by choose a ha using this; exact ⟨a, fun u => by simpa only [ha] using h u trivial⟩
  obtain ⟨S, f, k⟩ := nearOne_and (nearOne_and ga hc.2) (nearOne_forall fun i => (hl i).2)
  obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 _ A.mp.rc.1).2.1 0).1
  obtain ⟨U, hU⟩ := ((ev_holds₂ p X hp).1 V v.1).2.2.2 S f
  refine fun i => axSenTateInvariants_holds p U _ fun σ m => ?_
  obtain ⟨s, s1, -, rfl⟩ := hU σ m
  obtain ⟨⟨⟨κ, g⟩, k1⟩, k3⟩ := k s s1
  refine congrFun (congrArg Prod.snd ((un c hc.1).unique (y₁ := (0, fun i => X.res s • b i)) (y₂ := (0, b)) (fun u _ => ?_) fun u _ => by simpa using h u trivial)) i
  obtain ⟨u, rfl⟩ := κ.surjective u
  rw [k1 κ g u trivial, h u trivial, galois_smul_sum_mul]
  simp [k3 _ κ g u trivial, Finset.mul_sum, mul_left_comm]
theorem exists_group_hom_of_curve_map {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} (nc : ∀ V, ¬ A.IsCuspPlace V) [IsTopologicalGroup Q] [T2Space Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {A₀ : Cu X Q} (tg : A₀.IsProPGroupOfCurve₂) {τ : X.Au} (h : ∀ s ∈ A₀.J, τ⁻¹ * s * τ ∈ A.J) :
    ∃ (ψ : Q →* Y.Q) (A₁ : Cu X Y.Q), Continuous ψ ∧ A₁.IsComposedWith A₀ ψ ∧ ∀ s ∈ A₀.J, ψ (A₀.π s) = A.π (τ⁻¹ * s * τ) := by
  obtain ⟨M, C, k, g, eJ, id⟩ := tg
  have := g.1.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨ι, hι, tι, -⟩ := exists_geometric_group_hom_aut M (AlgEquiv.refl : X.Ω ≃ₐ[Qb p] X.Ω)
  have mJ : ∀ u, ι u ∈ A₀.J := fun u => eJ ▸ mem_Fx_iff_forall_apply_eq.2 fun x m => (hι u x).trans (u.1.commutes ⟨x, m⟩)
  let k' : ProPGrothendieck.Ge M →* Y.Q := MonoidHom.mk' (fun u => A.π (τ⁻¹ * ι u * τ)) fun a b => by
    rw [← A.mp.mul _ (h _ (mJ a)) _ (h _ (mJ b)), map_mul]; congr 1; group
  have c : Continuous k' := continuous_of_continuousAt_one k' (by
    rw [ContinuousAt, map_one]
    exact (tendsto_nhds_of_tendsto_nhdsWithin (co_tend A.mp ⊤)).comp (Tendsto.comp (g := fun s => τ⁻¹ * s * τ) (y := automorphismGermFilter X) (fun _ o => f3_gm o τ) tι))
  obtain ⟨ψ, c1, c2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift k k' g.2.1 g.2.2.1 c fun u hu => by
    by_contra n
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := k' u)) (Ne.symm n)
    obtain ⟨e, he⟩ := Y.pro N.toOpenSubgroup
    refine hN (Subgroup.mem_sInf.1 (g.2.2.2.le hu) (N.toSubgroup.comap k') ⟨N.isNormal'.comap k', N.isOpen.preimage c,
      by rw [Subgroup.index_comap]; exact exists_eq_pow_of_dvd_prime_pow Fact.out (he ▸ N.toSubgroup.relIndex_dvd_index_of_normal _), fun V v _ s hs => ?_⟩) rfl
    have v' := Pl_Qb_iff_Pl_padic.1 v
    have ie : ι s • V = V := smul_valuationSubring_eq_iff₂.2 fun y => by rw [show ι s y = s.1 y from hι s y]; exact ((inertia_iff_decomposition v' _).1 hs y).symm
    have : k' s = 1 := by_contra fun q => nc _ ⟨Pl_smul_valuationSubring v' τ⁻¹, _, h _ (mJ s), by rw [mul_smul, smul_inv_smul, mul_smul, ie], q⟩
    exact Subgroup.mem_comap.2 (this ▸ one_mem _)
  refine ⟨ψ, ⟨_, _, _, ψ ∘ A₀.π, A₀.mp.rc, A₀.mp.ft, A₀.mp.ne, fun s a s' b => ?_, fun N => A₀.mp.con (N.comap ψ c1), fun V v s a b => ?_⟩, c1, ⟨rfl, rfl, rfl, rfl⟩, fun s m => ?_⟩
  · simp only [Function.comp, A₀.mp.mul s a s' b, map_mul]
  · simp only [Function.comp, A₀.mp.ur V v s a b, map_one]
  · obtain ⟨u, a, b⟩ := id s m
    rw [← b, c2, show s = ι u from AlgEquiv.ext fun x => (a x).trans (hι u x).symm]; rfl
end ProPGrothendieck.HyperbolicCurves
