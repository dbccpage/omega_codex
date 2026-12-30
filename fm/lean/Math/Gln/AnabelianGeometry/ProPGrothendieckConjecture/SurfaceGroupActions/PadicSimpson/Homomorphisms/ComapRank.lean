import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GraphClassStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.ChartSolutionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.NormStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {l : X.Au → ℂ_[p]}
theorem map_mul_eq_add_of_rc_unipotent (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1]) {s s' : X.Au} (a : s ∈ J) (b : s' ∈ J) : l (s * s') = l s + l s' := by
  have := congrFun (congrFun (h.2.2.2.2.1 s a s' b) 0) 1
  simpa [Matrix.mul_apply, Fin.sum_univ_two, add_comm] using this
theorem unipotent_entry_map_one (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1]) : l 1 = 0 := by
  simpa using congrFun (congrFun h.2.2.2.1 0) 1
theorem map_conj_eq_of_rc_unipotent (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1]) {j s : X.Au} (a : j ∈ J) (b : s ∈ J) : l (j * s * j⁻¹) = l s := by
  have e := map_mul_eq_add_of_rc_unipotent h a (inv_mem a)
  rw [mul_inv_cancel, unipotent_entry_map_one h] at e
  rw [map_mul_eq_add_of_rc_unipotent h (mul_mem a b) (inv_mem a), map_mul_eq_add_of_rc_unipotent h a b]; linear_combination -e
theorem gm_norm_le_of_rc_unipotent (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1]) (δ : ℝ) (hδ : 0 < δ) : AutomorphismCondition X fun s => ‖l s‖ ≤ δ := by
  obtain ⟨S, f, k⟩ := h.2.2.2.2.2.1 δ hδ
  exact ⟨S, f, fun s hs => by simpa using (k s hs).2 0 1⟩
theorem gm_of_rc_of_forall_mem_subgroup {n : ℕ} {ρ : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J ρ) {P : X.Au → Prop} (k : ∀ s ∈ J, P s) : AutomorphismCondition X P := by
  obtain ⟨S, f, e⟩ := h.2.2.2.2.2.1 1 one_pos
  exact ⟨S, f, fun s hs => k s (e s hs).1⟩
theorem bounded_of_rc_unipotent (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1]) (hJ : J ≤ X.PointwiseFixingSubgroup {t}) : ∃ η, ∀ s ∈ J, ‖l s‖ ≤ η := by
  obtain ⟨S, f, k⟩ := gm_norm_le_of_rc_unipotent h 1 one_pos
  have := finiteIndex_Fx_subgroupOf ev hp h.1 hJ f
  obtain ⟨M, hM⟩ := (Set.finite_range fun q : J ⧸ (X.PointwiseFixingSubgroup S).subgroupOf J => ‖l (q.out : J)‖).bddAbove
  refine ⟨M + 1, fun s hs => ?_⟩
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul ((X.PointwiseFixingSubgroup S).subgroupOf J) ⟨s, hs⟩
  have a := hM ⟨QuotientGroup.mk ⟨s, hs⟩, rfl⟩
  have b := k u.1.1 (by rw [Fx_union_eq_inf]; exact ⟨u.2, h.2.2.1 u.1.2⟩)
  simp only [e, Subgroup.coe_mul] at a
  rw [map_mul_eq_add_of_rc_unipotent h hs u.1.2] at a
  calc ‖l s‖ = ‖(l s + l u.1.1) - l u.1.1‖ := by rw [add_sub_cancel_right]
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add a b
theorem exists_place_valuation_eq_one (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (hB : B.Finite) {H : X.Ω} (h0 : H ≠ 0) : ∃ V ∈ X.PP t Bᶜ, V.valuation H = 1 := by
  obtain ⟨-, a, b⟩ := (ev p X hp).2 t ht
  have : Infinite (Qb p) := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨z, h1, h2⟩ := ((b H h0).and hB.compl_mem_cofinite).exists
  obtain ⟨V, hV⟩ := (a z).1
  exact ⟨V, PP_mono (Set.singleton_subset_iff.2 h2) hV, h1 V hV⟩
theorem unipotent_entry_eq_zC_mul_residue (ev : PlaceValuesAndConjugacy) (hv : CornerIsLogarithmicForm) (hp : p ≠ 2) (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1]) (hJ : J ≤ X.PointwiseFixingSubgroup {t}) (hB : B.Nonempty) {G : X.Ω} (hG : ChartFunctionCondition t B J G)
    (e : ∀ V ∈ X.PP t Bᶜ, cr X t 1 l V = X.ev V G) {V : X.ValuationRings} {r : ℕ → X.Ω} {w' : X.Ω} (m : IsParameterWithDlog t B V (r 0) w') (hr : ∀ m, r (m + 1) ^ p = r m) {s : X.Au} (hs : s ∈ J) {x : ℤ_[p]}
    (sV : s • V = V) (k : X.Km r s x) : l s = zC p x * X.ev V (w' * G) := by
  obtain ⟨n, a, F, h1, h2, h3⟩ := hv p X hp t B J l h hJ hB
  rw [h3 V r w' m hr s hs x sV k]
  congr 1
  have key : ∀ (φ : Module.Dual (Qb p) ℂ_[p]) (W : X.ValuationRings) (u : X.Ω), IsPlaceTrivialOnConstants ℚ_[p] W → (∀ i, u * F i ∈ W) → u * G ∈ W →
      u * (∑ i, X.c (φ (a i)) * F i - X.c (φ 1) * G) ∈ W ∧ φ (∑ i, a i * X.ev W (u * F i) - X.ev W (u * G)) = X.ev W (u * (∑ i, X.c (φ (a i)) * F i - X.c (φ 1) * G)) := by
    intro φ W u v m1 m2
    have e1 : u * (∑ i, X.c (φ (a i)) * F i - X.c (φ 1) * G) = ∑ i, X.c (φ (a i)) * (u * F i) - X.c (φ 1) * (u * G) := by
      rw [mul_sub, Finset.mul_sum]; congr 1
      · exact Finset.sum_congr rfl fun _ _ => by ring
      · ring
    have e2 : ∀ (y : ℂ_[p]) (z : Qb p), φ (y * z) = φ y * z := fun y z => by
      rw [mul_comm, coe_Qb_eq_algebraMap, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    have m3 : ∀ i ∈ Finset.univ, X.c (φ (a i)) * (u * F i) ∈ W := fun i _ => mul_mem (c_mem_valuationSubring v _) (m1 i)
    have m4 := mul_mem (c_mem_valuationSubring v (φ 1)) m2
    rw [e1, place_ev_sub v (sum_mem m3) m4, place_ev_sum v _ _ m3, place_ev_c_mul v _ m2, map_sub, map_sum, ← e2, one_mul]
    refine ⟨sub_mem (sum_mem m3) m4, ?_⟩
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [e2, place_ev_c_mul v _ (m1 i)]
  have v : IsPlaceTrivialOnConstants ℚ_[p] V := m.elim (·.1.1) (·.1)
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff (Qb p)]
  intro φ
  rw [(key φ V w' v (fun i => (h1 i).2.2 V _ _ m) (hG.2.2 V _ _ m)).2]
  by_cases h0 : ∑ i, X.c (φ (a i)) * F i - X.c (φ 1) * G = 0
  · rw [h0, mul_zero, place_ev_zero v]
  obtain ⟨W, hW, e1⟩ := exists_place_valuation_eq_one ev hp h.1 h.2.1 h0
  have := (key φ W 1 hW.1 (fun i => by simpa using (h1 i).2.1 W hW) (by simpa using hG.2.1 W hW)).2
  simp only [one_mul] at this
  rw [← h2 W hW, e W hW, sub_self, map_zero] at this
  exact absurd this.symm ((valuation_eq_one_iff_mem_and_ev_ne_zero hW.1).1 e1).2
theorem rc_and_cr_conj_unipotent (hf : FieldNaturality) (hp : p ≠ 2) (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1]) {a : X.Au} (ha : a ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (n : ∀ s, a * s * a⁻¹ ∈ J ↔ s ∈ J) :
    IsUnramifiedContinuousRep X t B J (fun s => !![1, l (a * s * a⁻¹); 0, 1]) ∧ ∀ V ∈ X.PP t Bᶜ, cr X t 1 (fun s => l (a * s * a⁻¹)) V = cr X t 1 l (a • V) := by
  have ha' := mem_Fx_insert_iff.1 (inv_mem ha)
  refine ⟨⟨h.1, h.2.1, h.2.2.1, by simpa using h.2.2.2.1, fun s b s' c => ?_, fun ε he => ?_, fun V hV s hs e => ?_⟩, fun V hV => ?_⟩
  · have := h.2.2.2.2.1 _ ((n s).2 b) _ ((n s').2 c)
    rwa [show a * s * a⁻¹ * (a * s' * a⁻¹) = a * (s * s') * a⁻¹ by group] at this
  · obtain ⟨S, f, k⟩ := h.2.2.2.2.2.1 ε he
    refine ⟨(a⁻¹ : X.Au) '' S, f.image _, fun s hs => ?_⟩
    rw [Fx_union_eq_inf] at hs
    have := k (a * s * a⁻¹) (by
      rw [Fx_union_eq_inf]
      refine ⟨mem_Fx_iff_forall_apply_eq.2 fun y hy => ?_, mul_mem (mul_mem (mem_Fx_insert_iff.1 ha).2 hs.2) ha'.2⟩
      have := mem_Fx_iff_forall_apply_eq.1 hs.1 _ ⟨y, hy, rfl⟩
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
    exact ⟨(n s).1 this.1, this.2⟩
  · have := h.2.2.2.2.2.2 (a • V) (smul_mem_PP_of_mem_Fx_insert_Cs ha hV) (a * s * a⁻¹) (mul_mem (mul_mem ha hs) (inv_mem ha)) (by rw [mul_smul, inv_smul_smul, mul_smul, e])
    exact ⟨(n s).1 this.1, this.2⟩
  · have := (hf p X hp t B J 2 _ h (a • V) (smul_mem_PP_of_mem_Fx_insert_Cs ha hV)).2.1 a⁻¹
    have r : ∀ z : ℂ_[p], X.res a⁻¹ • z = z := fun z => by rw [res_eq_one_iff_fixes_Cs.2 ha'.2]; exact one_smul (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) z
    rw [chi_eq_one_of_mem_Fx_Cs ha'.2, ha'.1, inv_smul_smul, inv_inv] at this
    simp only [r, one_smul, Units.val_one, map_one, Matrix.map_id'] at this
    exact congrFun (congrFun this 0) 1
theorem cr_congr_on_subgroup (cr' : CornerRules) (hp : p ≠ 2) {n : ℕ} {ρ : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J ρ) {ψ c ψ' c' : X.Au → ℂ_[p]} (e : ∀ s ∈ J, ψ s = ψ' s ∧ c s = c' s)
    {V : X.ValuationRings} (hV : V ∈ X.PP t Bᶜ) : cr X t ψ c V = cr X t ψ' c' V := by
  unfold cr
  rw [((cr' p X hp t B J V hV).1 2 (fun s => !![ψ s, c s; 0, 1]) (fun s => !![ψ' s, c' s; 0, 1])).1 (gm_of_rc_of_forall_mem_subgroup h fun s hs => by rw [(e s hs).1, (e s hs).2])]
theorem mem_of_gn_of_fx_le (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) {L : IntermediateField (Qb p) X.Ω} {g : ℕ} (h : IsFunctionFieldOfGenus (Qb p) L g) (k : X.PointwiseFixingSubgroup L ≤ X.PointwiseFixingSubgroup {t}) : t ∈ L := by
  obtain ⟨_, -, _, -⟩ := h
  have a : Transcendental (Qb p) (algebraMap (RatFunc (Qb p)) L RatFunc.X) :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) L).injective).2 RatFunc.transcendental_X
  have b : Transcendental (Qb p) ((algebraMap (RatFunc (Qb p)) L RatFunc.X : L) : X.Ω) := (transcendental_algebraMap_iff (algebraMap L X.Ω).injective).2 a
  exact (forall_Fx_apply_eq_iff_mem_field ev hp b (F := L.restrictScalars ℚ_[p]) (Subtype.property _) t).1 fun s hs => mem_Fx_singleton_iff.1 (k hs)
theorem finrank_comap_range_eq_ker_add {C U W E : Type} [Field C] [AddCommGroup U] [AddCommGroup W] [AddCommGroup E] [Module C U] [Module C W] [Module C E] [FiniteDimensional C U]
    (Φ : U →ₗ[C] W) (Ψ : E →ₗ[C] W) (i : Function.Injective Ψ) (h : LinearMap.range Ψ ≤ LinearMap.range Φ) :
    Module.finrank C ((LinearMap.range Ψ).comap Φ) = Module.finrank C (LinearMap.ker Φ) + Module.finrank C E := by
  rw [← LinearMap.finrank_range_add_finrank_ker (Φ.domRestrict ((LinearMap.range Ψ).comap Φ)), LinearMap.range_domRestrict, Submodule.map_comap_eq_of_le h, LinearMap.finrank_range_of_inj i,
    LinearMap.ker_domRestrict, (Submodule.comapSubtypeEquivOfLe (LinearMap.ker_le_comap Φ)).finrank_eq, add_comm]
end
end ProPGrothendieck.PadicSimpsonCocycles
