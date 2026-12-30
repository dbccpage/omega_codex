import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.SmallElements

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {n : ℕ} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]}
theorem exists_isLog_smul_interpolation {M G : Type} [NormedRing M] [NormedAlgebra ℚ_[p] M] [FiniteDimensional ℚ_[p] M] [IsUltrametricDist M] [Group G] [TopologicalSpace G] [CompactSpace G] {ρ : G →* M} {ψ : G →* ℚ_[p]}
    (c : Continuous ρ) (d : Continuous ψ) {x y A B a b} (h1 : laL p (ρ x) A) (h2 : laL p (ψ x) a) (h3 : laL p (ρ y) B) (h4 : laL p (ψ y) b) (t : ℚ_[p]) :
    ∃ (r : ℚ_[p]) (z : G), r ≠ 0 ∧ laL p (ρ z) (r • (A + t • (B - A))) ∧ laL p (ψ z) (r * (a + t * (b - a))) := by
  have : IsUltrametricDist (M × ℚ_[p]) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun u v => max_le
    ((IsUltrametricDist.norm_add_le_max u.1 v.1).trans (max_le_max (norm_fst_le u) (norm_fst_le v))) ((IsUltrametricDist.norm_add_le_max u.2 v.2).trans (max_le_max (norm_snd_le u) (norm_snd_le v)))
  have e : Continuous (ρ.prod ψ) := c.prodMk d
  have u := log_mem_tangentCone (p := p) e (x := x) (A := (A, a)) (h1.prodMk_nhds h2)
  have v := log_mem_tangentCone (p := p) e (x := y) (A := (B, b)) (h3.prodMk_nhds h4)
  obtain ⟨r, z, k, -, l⟩ := exists_log_eq_smul_of_mem_tangentConeSubmodule e (add_mem u (Submodule.smul_mem _ t (sub_mem v u)))
  exact ⟨r, z, k, Tendsto.fst_nhds l, Tendsto.snd_nhds l⟩
theorem exists_line_of_logarithms (c : Continuous ρ) {I : Subgroup Z.E} (i : IsClosed (I : Set Z.E)) {x y A B a b} (mx : x ∈ I) (my : y ∈ I) (h1 : flL p (ρ x⁻¹) A) (h2 : laL p ((ch x : ℤ_[p]) : ℚ_[p]) a)
    (h3 : flL p (ρ y⁻¹) B) (h4 : laL p ((ch y : ℤ_[p]) : ℚ_[p]) b) (t : ℚ_[p]) : ∃ r : ℚ_[p], ∃ z ∈ I, r ≠ 0 ∧ flL p (ρ z⁻¹) (r • (A + t • (B - A))) ∧ laL p ((ch z : ℤ_[p]) : ℚ_[p]) (r * (a + t * (b - a))) := by
  have := finiteDimensional_padic_matrix (p := p) (n := n)
  have : CompactSpace I := isCompact_iff_compactSpace.1 i.isCompact
  let ψ : I →* ℚ_[p] := ⟨⟨fun e => ((ch (e⁻¹).1 : ℤ_[p]) : ℚ_[p]), by simp [ch]⟩, fun u v => by simp [ch, mul_comm]⟩
  obtain ⟨r, z, k, l, m⟩ := exists_isLog_smul_interpolation (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) (ρ := ρ.comp I.subtype) (ψ := ψ) (c.comp continuous_subtype_val)
    (continuous_subtype_val.comp (padicCyclotomicChar_cont.comp (Z.con.2.2.comp (continuous_subtype_val.comp continuous_inv)))) (x := ⟨x, mx⟩⁻¹) (y := ⟨y, my⟩⁻¹) h1 (by simpa [ψ] using h2) h3 (by simpa [ψ] using h4) t
  exact ⟨r, z⁻¹, inv_mem z.2, k, by rw [inv_inv]; exact l, m⟩
theorem exists_onlyWeightsMoveOn_one (vu : InertiaLongWordsVanish) (wa : InertiaLogWeight) (wb : InertiaWeightsZeroOneTwo) (wp : InertiaNormalizedSubgroup) (t4 : T4) : ForallSolubleInertiaFamilies fun p _ _ Z 𝓦 => ∀ I ∈ 𝓦, ∀ O, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O → ∃ s ∈ I, ¬ IsOfFinOrder (ch s) ∧ OnlyWeightsMoveOn (GeometricInertiaUnion 𝓦) (Z.κ s) (lm p (zC p (ch s))) {1} O := by
  intro p _ Y Z 𝓦 Θ h2 w so mo I hI O o
  obtain ⟨s, hs, φ, f, D, ug, ps⟩ := wp p Y Z 𝓦 Θ h2 w so mo I hI O o
  obtain ⟨P, c, hP⟩ := exists_closed_subgroup_small_elements Z
  have sm : ∀ J ∈ 𝓦, J ≤ P := fun J j e m => (hP e).2 ((w.2.2.1 J j).2.2.2.1 e m).1
  have : CompactSpace P := isCompact_iff_compactSpace.1 c.isCompact
  have sG : GeometricInertiaUnion 𝓦 ⊆ P.map Z.κ := fun _ ⟨J, j, e, m, _, k⟩ => ⟨e, sm J j m, k⟩
  have fs : ¬ IsOfFinOrder (ch s) := fun q => by
    obtain ⟨a, -, u, v⟩ := exists_log_character_eq_zero_iff_isOfFinOrder h2 ((hP s).1 (sm I hI hs))
    rw [u, v.2 q, map_zero, map_zero] at f
    exact zero_ne_one f
  refine ⟨s, hs, fs, t4 p Y (P.map Z.κ) (GeometricInertiaUnion 𝓦) _ ⟨s, sm I hI hs, rfl⟩ _ _ φ ⟨?_, P, _, _, inferInstance, this, Z.κ.comp P.subtype, (k_con Z).comp (continuous_subtype_val.prodMap continuous_id), ?_⟩ sG ?_ ?_ (hm_of_h2_commonKernel (h2 s)) rfl f
    (vu p Y Z 𝓦 Θ h2 w so).1 (wa p Y Z 𝓦 Θ h2 w so mo I hI s hs) (wb p Y Z 𝓦 Θ h2 w so mo I hI s hs fs) O o D
    (fun k m => mem_map_action_of_isClosed_of_approx c fun N => (ug.2.2.2.2 k m N).imp fun k' a => ⟨(Subgroup.closure_le _).2 (Set.inter_subset_left.trans sG) a.1, a.2⟩) ug ps⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨_, sm I hI ((w.2.2.1 I hI).2.1 ⟨q, rfl⟩), k_j Z q⟩
  · rw [MonoidHom.range_comp, Subgroup.range_subtype]
  · rintro _ ⟨e, m, rfl⟩
    exact (hP e).1 m
  · rintro _ ⟨J, j, e, m, k, rfl⟩
    simpa [ch, k] using hm_of_h2_commonKernel (h2 e)
theorem exists_common_kernel_quotient_end {D : Set Z.E} {A : Z.E → Matrix (Fin n) (Fin n) ℚ_[p]} (hA : ∀ e ∈ D, flL p (ρ e) (A e)) (dc : ∀ g, ∀ e ∈ D, g * e * g⁻¹ ∈ D) : ∃ K : Submodule ℂ_[p] (Fin n → ℂ_[p]),
    (∀ v, v ∈ K ↔ ∀ e ∈ D, bc (A e) *ᵥ v = 0) ∧ ∀ g B, flL p (ρ g) B → ∃ N : End ℂ_[p] (_ ⧸ K), ∀ v, N (K.mkQ v) = K.mkQ (bc B *ᵥ v) := by
  obtain ⟨K, mK⟩ : ∃ K : Submodule ℂ_[p] (Fin n → ℂ_[p]), ∀ v, v ∈ K ↔ ∀ e ∈ D, bc (A e) *ᵥ v = 0 := ⟨⨅ e ∈ D, LinearMap.ker (bc (A e)).mulVecLin, fun v => by simp⟩
  let b := (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix (m := Fin n)
  have st : ∀ g, ∀ v ∈ K, b (ρ g) *ᵥ v ∈ K := fun g v m => (mK _).2 fun e k => by
    show b _ *ᵥ _ = 0
    rw [mulVec_mulVec, ← map_mul, log_mul_rep_eq_rep_mul_log_conj₂ (hA e k) (hA _ (dc g⁻¹ e k)), map_mul, ← mulVec_mulVec, show b _ *ᵥ v = 0 from (mK _).1 m _ (dc _ e k), mulVec_zero]
  let S : Submodule ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]) := ⟨⟨⟨{B | ∀ v ∈ K, b B *ᵥ v ∈ K}, fun x y v m => by rw [map_add, add_mulVec]; exact add_mem (x v m) (y v m)⟩, fun v _ => by simp⟩,
    fun c B x v m => by rw [map_smul, smul_mulVec]; exact K.smul_of_tower_mem c (x v m)⟩
  exact ⟨K, mK, fun g B a => ⟨K.mapQ K (bc B).mulVecLin (log_mem_of_pow_sub_one_mem₂ a S fun m v k => by rw [map_sub, map_one, sub_mulVec, one_mulVec, ← map_pow]; exact sub_mem (st _ v k) k), fun _ => rfl⟩⟩
theorem inertiaWeightOne_of_inertiaWeightsZeroOneTwo (vu : InertiaLongWordsVanish) (wa : InertiaLogWeight) (wb : InertiaWeightsZeroOneTwo) (wp : InertiaNormalizedSubgroup) (t4 : T4) : InertiaWeightOne := by
  intro p _ Y Z 𝓦 Θ h2 w so mo I hI s hs fs O o
  obtain ⟨t, ht, ft, m0⟩ := exists_onlyWeightsMoveOn_one vu wa wb wp t4 p Y Z 𝓦 Θ h2 w so mo I hI O o
  have sw := w.2.2.1
  have si : ∀ e ∈ I, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun e b => ((sw I hI).2.2.2.1 e b).1
  obtain ⟨n, ρ, φ, rp, li, ho, ac⟩ := k_ho (Z := Z) o
  choose! A hA using fun e (h : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) => k_lm rp.1 rp.2.1 h
  choose! c hc using fun e (h : e ∈ I) => exists_log_character_eq_zero_iff_isOfFinOrder h2 (si e h)
  let D : Set Z.E := {e | ∃ I ∈ 𝓦, e ∈ I ∧ Z.pr e = 1}
  have sm : ∀ e ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun e ⟨I, a, b, _⟩ => ((sw I a).2.2.2.1 e b).1
  obtain ⟨K, mK, q⟩ := exists_common_kernel_quotient_end (fun e k => (hA e (sm e k)).1) fun g e ⟨I, a, b, c⟩ => ⟨_, (sw I a).2.2.1 g, ⟨e, b, rfl⟩, by simp [c]⟩
  have f1 : ∀ e v, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e⁻¹) → lg (Z.κ e) (lgF φ v) = lgF φ (bc (A e⁻¹) *ᵥ v) := fun e v h => by rw [← (ac e v).2 h, (hA _ h).2.1]
  have iff : ∀ x ∈ I, ∀ N : End ℂ_[p] (_ ⧸ K), (∀ v, N (K.mkQ v) = K.mkQ (bc (A x⁻¹) *ᵥ v)) → ∀ T, OnlyWeightsMoveOn (GeometricInertiaUnion 𝓦) (Z.κ x) (lm p (zC p (ch x))) T O ↔ ∀ β, wcE N β → ∃ a ∈ T, β = a * algebraMap _ _ (c x) := fun x m N r T => by
    have it : ∀ (β : ℂ_[p]) (j : ℕ) v, (fun f => lg (Z.κ x) f - β • f)^[j] (lgF φ v) = lgF φ ((((bc (A x⁻¹)).mulVecLin - β • (1 : End ℂ_[p] (Fin n → ℂ_[p])) : End ℂ_[p] _) ^ j) v) := fun β j => by
      induction j with
      | zero => exact fun _ => rfl
      | succ j i => exact fun v => by rw [Function.iterate_succ_apply, f1 _ _ (si _ (inv_mem m)), ← map_smul, ← map_sub, i, pow_succ, End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, mulVecLin_apply]
    simp only [quotient_eigenvalue_iff_exists_not_mem (B := (bc (A x⁻¹)).mulVecLin) r, ← (hc x m).2.1]
    refine ⟨fun h β ⟨v, a, j, b⟩ => ?_, ?_⟩
    · rw [mK] at a
      push Not at a
      obtain ⟨e, k, a⟩ := a
      obtain ⟨J, u, i, z⟩ := id k
      refine h _ ⟨J, u, e⁻¹, inv_mem i, by simp [z], rfl⟩ β _ ((ho _).2 ⟨v, rfl⟩) ⟨j, by rw [it, b, map_zero]⟩ fun y => a (eq_zero_of_scalarCombination_eq_zero φ li ?_)
      rwa [f1 _ _ (by simpa using sm e k), inv_inv] at y
    · rintro h _ ⟨J, u, e, i, z, rfl⟩ β l a ⟨j, b⟩ y
      obtain ⟨v, rfl⟩ := (ho _).1 a
      have k : e⁻¹ ∈ D := ⟨J, u, inv_mem i, by simp [z]⟩
      exact h β ⟨v, fun d => y (by rw [f1 _ _ (sm _ k), (mK v).1 d _ k, map_zero]), j, eq_zero_of_scalarCombination_eq_zero φ li ((it ..).symm.trans b)⟩
  obtain ⟨N, r⟩ := q _ _ (hA _ (si _ (inv_mem ht))).1
  obtain ⟨N', r'⟩ := q _ _ (hA _ (si _ (inv_mem hs))).1
  refine (iff s hs N' r' _).2 fun β e => ⟨1, rfl, ?_⟩
  let i := algebraMap ℚ_[p] ℂ_[p]
  have := eigenvalue_add_eq_of_weights_on_line N (N' - N) (c := i (c t)) (c' := i (c s) - i (c t)) ((map_ne_zero i).2 fun z => ft ((hc t ht).2.2.1 z)) (fun z a => by simpa using (iff t ht N r _).1 m0 z a) (fun j j0 z ⟨v, v0, a⟩ => ?_) (z := β) (by simpa using e)
  · simpa using this
  obtain ⟨u, x, m, u0, l1, l2⟩ := exists_line_of_logarithms rp.1 (sw I hI).1 ht hs (hA _ (si _ (inv_mem ht))).1 (hc t ht).1 (hA _ (si _ (inv_mem hs))).1 (hc s hs).1 j
  have e1 := tendsto_nhds_unique (hA _ (si _ (inv_mem m))).1 l1
  have e2 : i (c x) = i u * (i (c t) + j * (i (c s) - i (c t))) := by simp [tendsto_nhds_unique (hc x m).1 l2]
  have u1 := (map_ne_zero i).2 u0
  obtain ⟨k, b, d⟩ := (iff x m (i u • (N + (j : ℂ_[p]) • (N' - N))) (fun y => by
    have : bc (A x⁻¹) = i u • (bc (A t⁻¹) + (j : ℂ_[p]) • (bc (A s⁻¹) - bc (A t⁻¹))) := by rw [e1]; ext; simp [i, mul_add]
    simp only [this, smul_mulVec, add_mulVec, sub_mulVec, map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, r, r']) _).1
    (wb p Y Z 𝓦 Θ h2 w so mo I hI x m (fun f => mul_ne_zero u1 j0 (by rw [← e2, (hc x m).2.2.2 f, map_zero])) O o) (i u * z) ⟨v, v0, by rw [LinearMap.smul_apply, a, smul_smul]⟩
  rw [e2, mul_left_comm, mul_right_inj' u1] at d
  rcases b with rfl | rfl | rfl <;> simp [d]
end ProPGrothendieck.SO.F
