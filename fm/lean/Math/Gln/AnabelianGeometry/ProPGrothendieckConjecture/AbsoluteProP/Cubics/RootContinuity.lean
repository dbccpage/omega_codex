import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.CubicSteps
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.CurveAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.CosetEmbeddings

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Polynomial Filter Topology
section
variable {F : Type} [Field F]
theorem cb_monic_and_natDegree (c : F × F × F) : (cb c).Monic ∧ (cb c).natDegree = 3 := by
  unfold cb
  constructor
  · monicity!
  · compute_degree!
theorem eval_prod_X_sub_C_three_eq_zero_iff (a : Fin 3 → F) (z : F) : (∏ i, (X - C (a i))).eval z = 0 ↔ ∃ i, z = a i := by
  simp [eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
theorem monic_cubic_eq_prod_of_distinct_roots {f : F[X]} (m : f.Monic) (d : f.natDegree = 3) {a : Fin 3 → F} (i : a.Injective) (r : ∀ i, f.eval (a i) = 0) : f = ∏ i, (X - C (a i)) :=
  eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _) m
    (Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C i) fun j => dvd_iff_isRoot.2 (r j)) (by rw [d, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp)
theorem exists_monic_cubic_eq_prod_of_splits {f : F[X]} (m : f.Monic) (d : f.natDegree = 3) (s : f.Splits) : ∃ a : Fin 3 → F, f = ∏ i, (X - C (a i)) := by
  obtain ⟨x, y, z, h⟩ := Multiset.card_eq_three.1 (s.natDegree_eq_card_roots.symm.trans d)
  refine ⟨![x, y, z], (s.eq_prod_roots_of_monic m).trans ?_⟩
  simp [h, Fin.prod_univ_three, mul_assoc]
end
theorem eventually_exists_cubic_roots_near {F T : Type} [NormedField F] [IsAlgClosed F] [TopologicalSpace T] (g : T → F[X]) (m : ∀ c, (g c).Monic ∧ (g c).natDegree = 3) (k : ∀ z, Continuous fun c => (g c).eval z) {c : T} {a : Fin 3 → F}
    (i : a.Injective) (h : g c = ∏ i, (X - C (a i))) {P : (Fin 3 → F) → Prop} (hP : ∀ᶠ b in 𝓝 a, P b) : ∀ᶠ c' in 𝓝 c, ∃ b, P b ∧ b.Injective ∧ g c' = ∏ i, (X - C (b i)) := by
  have hi : ∀ᶠ b in 𝓝 a, ∀ i j, i ≠ j → b i ≠ b j := eventually_all.2 fun x => eventually_all.2 fun y => eventually_imp_distrib_left.2 fun n =>
    (isOpen_ne_fun (continuous_apply x) (continuous_apply y)).mem_nhds (i.ne n)
  obtain ⟨ε, e, b⟩ := Metric.eventually_nhds_iff.1 (hP.and hi)
  have : ∀ᶠ c' in 𝓝 c, ∀ i, ‖(g c').eval (a i)‖ < ε ^ 3 := eventually_all.2 fun j => (isOpen_lt (k _).norm continuous_const).mem_nhds (by
    show ‖(g c).eval (a j)‖ < _
    rw [h, (eval_prod_X_sub_C_three_eq_zero_iff a _).2 ⟨j, rfl⟩, norm_zero]; positivity)
  filter_upwards [this] with c' u
  obtain ⟨r, hr⟩ := exists_monic_cubic_eq_prod_of_splits (m c').1 (m c').2 (IsAlgClosed.splits _)
  have : ∀ i, ∃ j, dist (r j) (a i) < ε := fun i => by
    by_contra! n
    refine (u i).not_ge ?_
    rw [hr, eval_prod, norm_prod]
    refine le_trans (by simp) (Finset.prod_le_prod₀ (f := fun _ => ε) (fun _ _ => e.le) fun j _ => ?_)
    simpa [dist_eq_norm'] using n j
  choose σ hσ using this
  obtain ⟨h1, h2⟩ := b ((dist_pi_lt_iff e).2 hσ)
  have h3 : Function.Injective fun i => r (σ i) := fun i j v => by_contra fun n => h2 i j n v
  exact ⟨_, h1, h3, monic_cubic_eq_prod_of_distinct_roots (m c').1 (m c').2 h3 fun i => by rw [hr]; exact (eval_prod_X_sub_C_three_eq_zero_iff r _).2 ⟨_, rfl⟩⟩
theorem tr_gk_of_map_eq_prod_X_sub_C {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (e : K →+* Qb p) {f : K[X]} {a : Fin 3 → Qb p} (i : a.Injective) (h : f.map e = ∏ i, (X - C (a i))) : Tr (EmbeddedFieldGaloisGroup e) a := by
  refine ⟨i, fun g m => ?_⟩
  have : ∀ j, ∃ l, g (a j) = a l := fun j => by
    have v : (g : Qb p →+* Qb p).comp e = e := RingHom.ext fun c => (mem_fixingSubgroup_iff _).1 m _ ⟨c, rfl⟩
    have w := hom_eval₂ f e (g : Qb p →+* Qb p) (a j)
    rw [v, ← eval_map, ← eval_map, h, (eval_prod_X_sub_C_three_eq_zero_iff a _).2 ⟨j, rfl⟩, map_zero] at w
    exact (eval_prod_X_sub_C_three_eq_zero_iff a _).1 w.symm
  choose σ hσ using this
  have : σ.Injective := fun x y v => i (g.injective (by rw [hσ, hσ, v]))
  exact ⟨.ofBijective σ this.bijective_of_finite, funext hσ⟩
theorem exists_algEquiv_fixing_rootsOfUnity_map_root (p : ℕ) [NeZero p] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] {f : K[X]} (m : f.Monic)
    (h : Irreducible (f.map (algebraMap K (CyclotomicField p K)))) {x y : Ω} (hx : aeval x f = 0) (hy : aeval y f = 0) : ∃ g : Ω ≃ₐ[K] Ω, (∀ z, z ^ p = 1 → g z = z) ∧ g x = y := by
  let L := CyclotomicField p K
  have : FiniteDimensional K L := IsCyclotomicExtension.finiteDimensional {p} K L
  let φ : L →ₐ[K] Ω := IsAlgClosed.lift
  let _ : Algebra L Ω := φ.toRingHom.toAlgebra
  have : IsScalarTower K L Ω := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have : Algebra.IsAlgebraic L Ω := Algebra.IsAlgebraic.tower_top (K := K) L
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨g, a⟩ := minpoly.exists_algEquiv_of_root' (K := L) (x := y) (Algebra.IsAlgebraic.isAlgebraic x) (by
    rw [← minpoly.eq_of_irreducible_of_monic h (by rwa [aeval_map_algebraMap]) (m.map _)]
    rwa [aeval_map_algebraMap])
  refine ⟨g.restrictScalars K, fun z v => ?_, a⟩
  obtain ⟨j, -, rfl⟩ := ((IsCyclotomicExtension.zeta_spec p K L).map_of_injective (algebraMap L Ω).injective).eq_pow_of_pow_eq_one v
  rw [← map_pow]
  exact g.commutes _
theorem exists_lift_cubic_roots {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K Ω] [Algebra K L] (φ : L →ₐ[K] Ω) {f : K[X]} (m : f.Monic) (d : f.natDegree = 3) (s : (f.map (algebraMap K L)).Splits)
    {a : Fin 3 → Ω} (h : f.map (algebraMap K Ω) = ∏ i, (X - C (a i))) : ∃ b : Fin 3 → L, (∀ i, φ (b i) = a i) ∧ f.map (algebraMap K L) = ∏ i, (X - C (b i)) := by
  have k : (f.map (algebraMap K L)).map φ.toRingHom = f.map (algebraMap K Ω) := by rw [Polynomial.map_map]; congr 1; exact φ.comp_algebraMap
  obtain ⟨r, hr⟩ := exists_monic_cubic_eq_prod_of_splits (m.map (algebraMap K L)) (by rwa [natDegree_map]) s
  have : ∀ i, ∃ j, a i = φ (r j) := fun i => (eval_prod_X_sub_C_three_eq_zero_iff (fun j => φ (r j)) _).1 (by
    rw [← (eval_prod_X_sub_C_three_eq_zero_iff a _).2 ⟨i, rfl⟩, ← h, ← k, hr]; simp [Polynomial.map_prod])
  choose σ hσ using this
  refine ⟨fun i => r (σ i), fun i => (hσ i).symm, map_injective _ φ.toRingHom.injective ?_⟩
  rw [k, h]; simp [Polynomial.map_prod, hσ]
theorem prime_dvd_exponents_of_cr_mul_one_sub_cr_eq_pow {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ_[p] K] (e : K →ₐ[ℚ_[p]] Qb p) {f : K[X]} (m : f.Monic) (d : f.natDegree = 3) (h : IsFullCubic p f) :
    ∃ a : Fin 3 → Qb p, a.Injective ∧ f.map e.toRingHom = ∏ i, (X - C (a i)) ∧ (∀ i i', ∃ g ∈ EmbeddedFieldGaloisGroup e.toRingHom ⊓ RootsOfUnityFixer p p, g (a i) = a i') ∧
      ∀ (i i' : ℕ) y, IsFixedBySubgroup₅ (EmbeddedFieldGaloisGroup e.toRingHom ⊓ fixingSubgroup _ (Set.range a)) y → cr a ^ i * (1 - cr a) ^ i' = y ^ p → p ∣ i ∧ p ∣ i' := by
  let _ : Algebra K (Qb p) := e.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] K (Qb p) := .of_algebraMap_eq fun c => (e.commutes c).symm
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : Algebra.IsAlgebraic K (Qb p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨a, ha⟩ := exists_monic_cubic_eq_prod_of_splits (m.map (algebraMap K (Qb p))) (by rwa [natDegree_map]) (IsAlgClosed.splits _)
  have r : ∀ i, aeval (a i) f = 0 := fun i => by rw [← eval_map_algebraMap, ha]; exact (eval_prod_X_sub_C_three_eq_zero_iff a _).2 ⟨i, rfl⟩
  refine ⟨a, separable_prod_X_sub_C_iff.1 (ha ▸ ((separable_map _).1 h.1.separable).map), ha, fun i j => ?_, fun i j y u v => ?_⟩
  · obtain ⟨g, u, v⟩ := exists_algEquiv_fixing_rootsOfUnity_map_root p m h.1 (r i) (r j)
    exact ⟨g.restrictScalars ℚ_[p], ⟨(mem_fixingSubgroup_iff _).2 (Set.forall_mem_range.2 g.commutes), (mem_fixingSubgroup_iff _).2 u⟩, v⟩
  let φ : f.SplittingField →ₐ[K] Qb p := IsAlgClosed.lift
  obtain ⟨b, hb, w⟩ := exists_lift_cubic_roots φ m d (SplittingField.splits f) ha
  obtain ⟨y, rfl⟩ := (fixed_by_fixingSubgroup_range_iff_mem_range (φ.restrictScalars ℚ_[p]) y).1 fun g n => u g ⟨(mem_fixingSubgroup_iff _).2 (Set.forall_mem_range.2 fun c => (mem_fixingSubgroup_iff _).1 n _ ⟨_, φ.commutes c⟩),
    (mem_fixingSubgroup_iff _).2 (Set.forall_mem_range.2 fun c => (mem_fixingSubgroup_iff _).1 n _ ⟨_, hb c⟩)⟩
  exact h.2 b w i j y (φ.injective (by simpa [cr, hb] using v))
theorem aq_of_cubic_root_hypotheses (m1 : M1) (m5 : M5) (br : HyperbolicCurveGaloisComparison) (gq : GaloisGroupStatement) (fp : EqualOuterActions) (se : PlaceSectionsExist) (dj : DisjointFieldsAndGroups) (y1 : Y1) (y2 : Y2) (y3 : Y3) (y4 : Y4) (fw : CubicFamilyGroupExists) : CubicGroupLocallyConstant := by
  classical
  intro p _ K _ _ _ p2 p3 c hc
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let e : K →ₐ[ℚ_[p]] Qb p := IsAlgClosed.lift
  have hS : 2 ≤ ({0, 1} : Finset K).card := (Finset.card_pair zero_ne_one).ge
  have hS' : (({0, 1} : Finset K) : Set K) = {0, 1} := Finset.coe_pair
  obtain ⟨_, -, ι, q, ov, -⟩ := curveAction_cur m1 br gq p K p2 e (pb {0, 1}) 0 1 (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero zero_ne_one
    (isRoot_prod _ _ _ |>.2 ⟨0, by simp, root_X_sub_C.2 rfl⟩) (isRoot_prod _ _ _ |>.2 ⟨1, by simp, root_X_sub_C.2 rfl⟩)
  have ec := (dj p K p2 K e _ _ rfl rfl).1
  obtain ⟨E, _, _, _, j, m, jm⟩ := y1 p K _ e ι q p2 hS ov hS'
  obtain ⟨M, _, _, π, πs, hZ, fn⟩ := fw p K _ e ι q p2 hS ov E j m p3 hS' jm
  have cur : ∀ (c : K × K × K) (a : Fin 3 → Qb p) V (s : EmbeddedFieldGaloisGroup e.toRingHom →* E), a.Injective → (cb c).map e.toRingHom = ∏ i, (X - C (a i)) → PlaceLiesOver₇ ι K (tt K) (cr a) V → IsCubicValuationSection ι a j V s →
      Pf (GeometricProPGroup p (cb c)) ∧ ∃ q' : GeometricProPGroup p (cb c) →* G0 p, Continuous q' ∧ q'.range = EmbeddedFieldGaloisGroup e.toRingHom ∧ q'.ker ⊓ centralizer q'.ker = ⊥ ∧ ∃ i : π.ker ≃ₜ* q'.ker, CarriesOuterAction (j.comp π) π.ker s q' i := by
    intro c a V s i h hV st
    have r : ∀ l, aeval (ι (a l)) (cb c) = 0 := fun l => by
      rw [aeval_def, ← show ι.comp e.toRingHom = _ from RingHom.ext ov.2.2.1, ← hom_eval₂, ← eval_map, h, (eval_prod_X_sub_C_three_eq_zero_iff a _).2 ⟨l, rfl⟩, map_zero]
    obtain ⟨h1, h2⟩ := m5 p K _ _ _ p2 ⟨e.toRingHom⟩ (cb_monic_and_natDegree c).1.ne_zero ((ι.injective.comp i).ne zero_ne_one) (r 0) (r 1)
    have : T2Space (GeometricProPGroup p (cb c)) := h1.toT2Space
    obtain ⟨-, -, -, ι', q', o⟩ := br p K _ _ _ _ p2 h2 e
    obtain ⟨z, hz⟩ := fn K e.toRingHom (cb c) a V ι' q' rfl i h hV o
    refine ⟨h1, q', o.1, o.2.2.2.2.2, (o.2.2.2.2.1 ▸ gq p K _ _ _ _ p2 ⟨e.toRingHom⟩ h2 : IsCenterFreeProPSubgroup p q'.ker).2, z, fun g => ?_⟩
    obtain ⟨⟨b, b1, b2⟩, b3⟩ := st.2 g
    obtain ⟨y, rfl⟩ := πs b
    obtain ⟨y', h3⟩ := hz y g g.2 b1 b2
    exact ⟨y, y', b3 _ b1 b2, h3⟩
  obtain ⟨a, ai, ha, t1, t2⟩ := prime_dvd_exponents_of_cr_mul_one_sub_cr_eq_pow e (cb_monic_and_natDegree c).1 (cb_monic_and_natDegree c).2 hc
  have tr := tr_gk_of_map_eq_prod_X_sub_C _ ai ha
  obtain ⟨V, hV⟩ := (se p K _ e ι q p2 hS ov (cr a)).1
  obtain ⟨s, st⟩ := (y2 p K _ e ι q p2 hS ov E j m p3 hS' jm).2.2 a V tr hV
  obtain ⟨U, hU⟩ := y4 p K _ e ι q p2 hS ov E j m p3 hS' jm a V s tr hV st t1 t2
  obtain ⟨_, q₁, c₁, r₁, -, i₁, f₁⟩ := cur c a V s ai ha hV st
  filter_upwards [eventually_exists_cubic_roots_near (fun c => (cb c).map e.toRingHom) (fun c => ⟨(cb_monic_and_natDegree c).1.map _, (natDegree_map _).trans (cb_monic_and_natDegree c).2⟩) (fun z => by
    simp only [cb, eval_map, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    fun_prop) ai ha (y3 p K _ e ι q p2 hS ov E j m p3 hS' jm a V s U tr hV st)] with c' ⟨a', h, ai', ha'⟩
  obtain ⟨V', s', hV', st', h⟩ := h (tr_gk_of_map_eq_prod_X_sub_C _ ai' ha')
  obtain ⟨β, hβ⟩ := hU s' st'.1 h
  obtain ⟨_, q₂, c₂, r₂, z₂, i₂, f₂⟩ := cur c' a' V' s' ai' ha' hV' st'
  obtain ⟨z, -⟩ := fp p _ _ _ q₂ q₁ β (i₂.symm.trans i₁) c₂ c₁ r₂ r₁ z₂ fun g =>
    ad_act (j.comp π) _ inferInstance _ hZ s s' q₁ q₂ i₁ i₂.toMulEquiv f₁ f₂ g (β g) (hβ g)
  exact ⟨z.symm⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
