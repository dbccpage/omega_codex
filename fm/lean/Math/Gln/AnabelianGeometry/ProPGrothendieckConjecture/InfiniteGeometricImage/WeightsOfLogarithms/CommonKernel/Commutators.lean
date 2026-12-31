import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.InvariantModule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrbits.FrattiniQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CyclotomicCharacter.InfiniteOrderOnInertia

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B IsUltrametricDist
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc IteratedDifference₂ iteratedDifferenceLinearMap)
open ProPGrothendieck.HyperbolicCurves (lg hasAugmentationPowerBound hasAugmentationOpNormLe precomposeEnd)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem c6_s {κ : MulAut Y.Q} (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ κ) : HyperbolicCurves.isTrivialOnFrattiniQuotient p κ.toMonoidHom := by
  obtain ⟨l, l1, -, -, -, l2⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p Y.Q Y.g Y.a Y.b (fun N o _ => Y.pro ⟨N, o⟩) Y.sf
  have iso : Isometry (zC p) := AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂
  refine ⟨s.1, fun D d1 d2 d3 q => l2 D d1 d2 _ (.inr ⟨d3, fun i => ?_⟩)⟩
  obtain ⟨v, -, k⟩ := s.2.2 q trivial
  refine ⟨(l i v).toAdd, iso.injective ?_⟩
  rw [map_div, toAdd_div, map_sub, map_mul, map_natCast]
  exact sub_eq_of_eq_add' (k (fun u => zC p (l i u).toAdd) ⟨continuousOn_const, (iso.continuous.comp (continuous_toAdd.comp (l1 i).1)).continuousOn, rfl, fun u _ v _ => ⟨(mul_one _).symm, by simp⟩⟩)
theorem c6_r : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
theorem c6_em {X : Type} [NormedAddCommGroup X] [NormedSpace ℚ_[p] X] [IsUltrametricDist X] {n : ℕ} (ι : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] X) (inj : Function.Injective ι) : ∃ (M : Type) (_ : NormedRing M) (_ : NormedAlgebra ℚ_[p] M) (_ : IsUltrametricDist M)
    (Φ : Matrix (Fin n) (Fin n) ℚ_[p] ≃ₐ[ℚ_[p]] M), ∀ B t, 0 ≤ t → (∀ x, ‖ι (B *ᵥ x)‖ ≤ t * ‖ι x‖) → ‖Φ B‖ ≤ t := by
  let e := LinearEquiv.ofInjective ι inj
  refine ⟨LinearMap.range ι →L[ℚ_[p]] LinearMap.range ι, inferInstance, inferInstance, isUltrametricDist_continuousLinearMap₃, (toLinAlgEquiv'.trans (e.conjAlgEquiv ℚ_[p])).trans (End.toContinuousLinearMap _), fun B t t0 h =>
    ContinuousLinearMap.opNorm_le_bound _ t0 (e.surjective.forall.2 fun x => ?_)⟩
  show ‖ι (B *ᵥ e.symm (e x))‖ ≤ t * ‖ι x‖
  rw [e.symm_apply_apply]
  exact h x
theorem exists_opNorm_le_of_hasAugmentationOpNormLe {n c : ℕ} {φ : Fin n → Y.Q → ℚ_[p]} (li : LinearIndependent ℚ_[p] φ) (w : ∀ x : _ → ℂ_[p], lgP ⊤ c (lgF φ x)) : ∃ (M : Type) (_ : NormedRing M) (_ : NormedAlgebra ℚ_[p] M) (_ : IsUltrametricDist M)
    (Φ : Matrix (Fin n) (Fin n) ℚ_[p] ≃ₐ[ℚ_[p]] M), ∀ B t (S : End ℂ_[p] (Y.Q → ℂ_[p])), 0 ≤ t → hasAugmentationOpNormLe (p : ℝ)⁻¹ t S → (∀ x, lgF φ (bc B *ᵥ x) = S (lgF φ x)) → ‖Φ B‖ ≤ t := by
  obtain ⟨r0, r1, -⟩ := inv_prime_pos_and_le_half (p := p)
  let F : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] Y.Q → ℂ_[p] := (lgF φ).restrictScalars ℚ_[p] ∘ₗ (Algebra.linearMap ℚ_[p] ℂ_[p]).compLeft (Fin n)
  have en : ∀ (k : ℕ) (a : ℂ_[p]) C, ‖((p : ℂ_[p]) ^ k)⁻¹ * a‖ ≤ C ↔ ‖a‖ ≤ C * (p : ℝ)⁻¹ ^ k := fun k a C => by rw [norm_mul, norm_inv, norm_pow, c6_r, inv_mul_le_iff₀ (pow_pos r0 k), mul_comm]
  have bd : ∀ x, ∃ C, hasAugmentationPowerBound C (p : ℝ)⁻¹ (F x) := fun x => by
    have m : lgP ⊤ c (F x) := w _
    obtain ⟨C, h⟩ := isCompact_univ.exists_bound_of_continuousOn m.1.continuousOn
    have C0 := (norm_nonneg _).trans (h 1 trivial)
    have b : ∀ l y, ‖IteratedDifference₂ l (F x) y‖ ≤ C := fun l => l.rec (h · trivial) fun z l i y => SurfaceGroupOuterActions.A.padicComplex_norm_sub_le_of_le₂ (i _) (i _)
    refine ⟨C * ((p : ℝ)⁻¹ ^ c)⁻¹, m.1, fun l y => (le_total c l.length).elim (fun o => ?_) fun o => (b l y).trans ?_⟩
    · rw [(logarithmCondition_mono m le_rfl o).2 l rfl fun _ _ => trivial]
      exact norm_zero.trans_le (by positivity)
    · rw [mul_assoc]
      exact le_mul_of_one_le_right C0 ((le_inv_mul_iff₀ (pow_pos r0 c)).2 ((mul_one _).trans_le (pow_le_pow_of_le_one r0.le (by linarith) o)))
  let ι : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] lp (fun _ : List Y.Q × Y.Q => ℂ_[p]) ⊤ := ⟨⟨fun x => ⟨fun z => ((p : ℂ_[p]) ^ z.1.length)⁻¹ * iteratedDifferenceLinearMap z.1 (F x) z.2, memℓp_infty ((bd x).imp fun C h => by
    rintro _ ⟨z, rfl⟩; exact (en _ _ _).2 (h.2 _ _))⟩, fun x y => lp.ext (funext fun z => by simp only [map_add]; exact mul_add _ _ _)⟩,
    fun t x => lp.ext (funext fun z => by simp only [map_smul, LinearMap.map_smul_of_tower]; exact mul_smul_comm t (_ : ℂ_[p]) _)⟩
  have nm : ∀ x C, 0 ≤ C → (‖ι x‖ ≤ C ↔ hasAugmentationPowerBound C (p : ℝ)⁻¹ (F x)) := fun x C o => ⟨fun h => ⟨(w _).1, fun l y => (en _ _ _).1 ((lp.norm_apply_le_norm ENNReal.top_ne_zero (ι x) (l, y)).trans h)⟩,
    fun h => lp.norm_le_of_forall_le o fun z => (en _ _ _).2 (h.2 _ _)⟩
  have inj : Function.Injective ι := (injective_iff_map_eq_zero _).2 fun x o => funext fun i => (algebraMap ℚ_[p] ℂ_[p]).injective ((congrFun (eq_zero_of_scalarCombination_eq_zero φ li (show F x = 0 from funext fun y =>
    norm_le_zero_iff.1 ((((nm x 0 le_rfl).1 (by rw [o, norm_zero])).2 [] y).trans_eq (zero_mul _)))) i).trans (map_zero _).symm)
  have : IsUltrametricDist (lp (fun _ : List Y.Q × Y.Q => ℂ_[p]) ⊤) := isUltrametricDist_of_forall_norm_add_le_max_norm fun a b => lp.norm_le_of_forall_le (by positivity) fun z =>
    (norm_add_le_max _ _).trans (max_le_max (lp.norm_apply_le_norm ENNReal.top_ne_zero a z) (lp.norm_apply_le_norm ENNReal.top_ne_zero b z))
  clear_value ι
  obtain ⟨M, _, _, _, Φ, H⟩ := c6_em ι inj
  refine ⟨M, _, ‹_›, ‹_›, Φ, fun B t S t0 h k => H B t t0 fun x => ?_⟩
  rw [nm _ _ (by positivity), show F (B *ᵥ x) = S (F x) from (congrArg (lgF φ) (funext (RingHom.map_mulVec (algebraMap ℚ_[p] ℂ_[p]) B x))).trans (k _)]
  exact h _ _ ((nm x _ (norm_nonneg _)).1 le_rfl)
def innerOverFieldAtDepth (c : ℕ) (k : MulAut Y.Q) : Prop := ∃ b : Y.Q →₀ ℂ_[p], ∀ f : Y.Q → ℂ_[p], Continuous f → (∀ l : List Y.Q, l.length = c → IteratedDifference₂ l f = 0) → lg k f = b.sum fun q a => a • lg (MulAut.conj q) f
theorem c6_lev (Z : Ac Y) (c : ℕ) : ∃ (n : ℕ) (ν : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]), IsVirtuallyOuterModule ν ∧ (∀ᶠ e in 𝓝 1, (∃ m ≠ 0, Z.κ e ^ (m : ℕ) ∈ In Y) → ν e = 1) ∧
    (∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) → (∃ m ≠ 0, Z.κ e ^ (m : ℕ) ∈ In Y) → innerOverFieldAtDepth c (Z.κ e⁻¹)) ∧ ∀ s s', ∀ m ≠ 0, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ s⁻¹) → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ s'⁻¹) → ν ((s ^ p) ^ (m : ℕ)) = ν ((s' ^ p) ^ m) →
      ∀ u, u = s ^ p * (s' ^ p * (s ^ p)⁻¹) * (s ^ p)⁻¹ * (s' ^ p * (s ^ p)⁻¹)⁻¹ → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ u) → innerOverFieldAtDepth c (Z.κ u⁻¹) := by
  obtain ⟨r0, r1, -⟩ := inv_prime_pos_and_le_half (p := p)
  have ck : ∀ e, Continuous (Z.κ e) := fun e => (k_con Z).comp (.prodMk_right e)
  obtain ⟨n, ρ, φ, cρ, kρ, li, w, d⟩ := k_sub (Z := Z) ⟨⟨⟨{f | lgP ⊤ c f}, fun u v => ⟨u.1.add v.1, fun l a b => by rw [SurfaceGroupOuterActions.A.a2_add, u.2 l a b, v.2 l a b, add_zero]⟩⟩, continuous_const, fun l _ _ => (iteratedDifferenceLinearMap l).map_zero⟩,
    fun t f u => ⟨u.1.const_smul t, fun l a b => ((iteratedDifferenceLinearMap l).map_smul t f).trans ((congrArg _ (u.2 l a b)).trans (smul_zero _))⟩⟩ (O := ⊤) ⟨isOpen_univ, fun _ _ _ _ => trivial⟩ c fun f m =>
      ⟨m, fun e => ⟨m.1.comp (ck e), fun l a _ => (SurfaceGroupOuterActions.A.a2_pre (Z.κ e).toMonoidHom l f).trans (by rw [m.2 _ (by simp [a]) fun _ _ => trivial]; rfl)⟩, fun _ u => u⟩
  replace w : ∀ f : Y.Q → ℂ_[p], lgP ⊤ c f ↔ ∃ x, lgF φ x = f := fun f => SetLike.ext_iff.1 w f
  obtain ⟨M, _, _, _, Φ, nb⟩ := exists_opNorm_le_of_hasAugmentationOpNormLe li fun x => (w _).2 ⟨x, rfl⟩
  have := Φ.toLinearEquiv.finiteDimensional
  have cΦ : Continuous Φ := Φ.toLinearMap.continuous_of_finiteDimensional
  let σ : Z.E →* M := Φ.toMonoidHom.comp ρ
  have d1 : ∀ e x, lgF φ (bc (ρ e) *ᵥ x) = lgF φ x ∘ Z.κ e⁻¹ := fun e x => by simpa only [inv_inv] using (d e⁻¹ x).1
  have b1 : ∀ e, ‖σ e‖ ≤ 1 := fun e => nb _ 1 (precomposeEnd (Z.κ e⁻¹)) zero_le_one (fun C f h => ⟨h.1.comp (ck _), fun l y => by
    exact ((congrArg norm (SurfaceGroupOuterActions.A.iteratedDifference_comp_of_equivariant _ _ (map_mul (Z.κ e⁻¹)) f l y)).trans_le (h.2 _ _)).trans_eq (by simp)⟩) (d1 e)
  have b2 : ∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e⁻¹) → ‖σ (e ^ p) - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 := fun e s => by
    have := nb (ρ e - 1) _ _ r0.le (HyperbolicCurves.p1_k (by linarith) c6_r.le (c6_s s)) fun x => by
      rw [show bc (ρ e - 1) = bc (ρ e) - 1 from (map_sub (algebraMap ℚ_[p] ℂ_[p]).mapMatrix _ _).trans (congrArg _ (map_one _)), sub_mulVec, one_mulVec, map_sub, d1]; rfl
    rw [map_sub, map_one] at this
    have t := (norm_pow_prime_pow_sub_le₃ (p := p) (v := 1) this (by simp) le_rfl 1).trans (mul_le_mul_of_nonneg_left this (by positivity))
    rwa [pow_one, pow_one, one_pow, ← map_pow, ← map_pow, ← sq] at t
  have lk : ∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) → ∃ A, laL p (σ e) A ∧ ∀ x : _ → ℂ_[p], lgF φ (lgM (Φ.symm A) x) = lg (Z.κ e⁻¹) (lgF φ x) := fun e s => by
    obtain ⟨A, t, a, -⟩ := k_lm cρ kρ s
    refine ⟨Φ A, ((cΦ.tendsto _).comp t).congr fun i => by rw [Function.comp, map_smul, map_sub, map_pow, map_one]; rfl, fun x => ?_⟩
    have := (d e⁻¹ x).2
    rw [inv_inv, a] at this
    rw [Φ.symm_apply_apply]
    exact this s
  obtain ⟨U, hU⟩ := exists_open_trivial_on_frattini_mod_inner Z
  let T := Submodule.span ℚ_[p] {A | ∃ q, laL p (σ (Z.j q)) A}
  have tr : ∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) → ∀ A ∈ T, laL p (σ e) A → innerOverFieldAtDepth c (Z.κ e⁻¹) := fun e s A m a => by
    obtain ⟨b, h⟩ : ∃ b : Y.Q →₀ ℂ_[p], ∀ x : _ → ℂ_[p], lgF φ (lgM (Φ.symm A) x) = Finsupp.linearCombination ℂ_[p] (fun q => lg (MulAut.conj q) (lgF φ x)) b := by
      clear a
      induction m using Submodule.span_induction with
      | mem A h =>
        obtain ⟨q, h⟩ := h
        obtain ⟨B, u, v⟩ := lk (Z.j q) (by simpa only [mul_one] using hU q 1 (one_mem _))
        exact ⟨.single q⁻¹ 1, fun x => by rw [tendsto_nhds_unique h u, v, ← map_inv, k_j]; simp⟩
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ u v => exact u.elim fun a u => v.elim fun b v => ⟨a + b, fun x => by simp only [map_add, LinearMap.add_apply, u, v]⟩
      | smul t _ _ u => exact u.elim fun a u => ⟨algebraMap _ ℂ_[p] t • a, fun x => by rw [map_smul, matrixLogarithm_scalar_aux, LinearMap.smul_apply, map_smul, map_smul, u]⟩
    obtain ⟨B, u, v⟩ := lk e s
    refine ⟨b, fun f f1 f2 => ?_⟩
    obtain ⟨x, rfl⟩ := (w f).1 ⟨f1, fun l o _ => f2 l o⟩
    rw [← v, ← tendsto_nhds_unique a u, h, Finsupp.linearCombination_apply]
  have pi : ∀ e A, laL p (σ e) A → (∃ m ≠ 0, Z.κ e ^ (m : ℕ) ∈ In Y) → A ∈ T := fun e A a ⟨m, m0, q, h⟩ => by
    rw [← T.smul_mem_iff (Nat.cast_ne_zero.2 m0 : (m : ℚ_[p]) ≠ 0), Nat.cast_smul_eq_nsmul]
    refine Submodule.subset_span ⟨q, ?_⟩
    have : ρ ((Z.j q)⁻¹ * e ^ m) = 1 := kρ (show Z.κ _ = 1 by rw [map_mul, map_inv, map_pow, k_j, h, inv_mul_cancel])
    rw [show σ (Z.j q) = σ e ^ m from (congrArg Φ (by rw [← mul_inv_cancel_left (Z.j q) (e ^ m), map_mul, this, mul_one])).trans (map_pow σ e m)]
    exact isLog_pow a m
  obtain ⟨k, ν, cν, n1, n2⟩ := c6_abs b1 (cΦ.comp cρ) T fun e => (Submodule.span_le (p := T.comap (LinearMap.mulLeftRight _ (σ e, σ e⁻¹)))).2 fun A ⟨q, h⟩ => Submodule.subset_span ⟨Z.κ e q, (Z.inn e q).1 ▸ c6_lc e h⟩
  have ev : ∀ᶠ e in 𝓝 1, (∃ m ≠ 0, Z.κ e ^ (m : ℕ) ∈ In Y) → ν e = 1 := ((((cΦ.comp cρ).sub (continuous_const (y := 1))).norm.tendsto' 1 0 (by simp)).eventually (ge_mem_nhds (pow_pos r0 2))).mono fun e h o =>
    (exists_isLog_of_norm_sub_one_le h).elim fun A a => n1 e A (pi e A a o) h a
  refine ⟨k, ν, ⟨cν, fun e m => ?_, ((Z.con.1.tendsto' 1 1 (map_one _)).eventually ev).mono fun q h => h ⟨1, one_ne_zero, q, by rw [pow_one, k_j]⟩⟩, ev,
    fun e s o => (lk e s).elim fun A a => tr e s A (pi e A a.1 o) a.1, fun s s' m m0 a b e u v o => (n2 _ _ m m0 (b2 s a) (b2 s' b) e).elim fun A h => tr u o A h.1 (v ▸ h.2)⟩
  have : σ e = 1 := (congrArg Φ (kρ m)).trans (map_one _)
  exact n1 e 0 (zero_mem _) (by simp [this]) (this ▸ log_one_eq_zero)
theorem c6_of (hi : InnerOverFieldAtAllDepths) (ce : OuterCentraliserStatement) : C6 := by
  intro p _ Y Z 𝓦 Θ h2 ⟨⟨I, mI⟩, _, w1, w2⟩ _ mo
  by_contra! n
  choose k ν l1 l2 l3 l4 using c6_lev Z
  obtain ⟨U₀, hU⟩ := exists_open_trivial_on_frattini_mod_inner Z
  obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U₀.isOpen (one_mem U₀)
  have no := U.isNormal'
  have sm : ∀ e ∈ U.toSubgroup, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun e m => by simpa only [map_one, one_mul] using hU 1 e (u m)
  have ii : ∀ e ∈ U.toSubgroup, (∀ c, innerOverFieldAtDepth c (Z.κ e⁻¹)) → Z.κ e ∈ In Y := fun e m h => inv_mem_iff.1 (map_inv Z.κ e ▸ hi p Y _ (sm _ (inv_mem m)) h)
  have hm : ∀ e, HasMultiplier₂ (Z.κ e) (ch e) := fun e => ⟨(k_con Z).comp (.prodMk_right e), fun l m a b => h2 e (fun z => (l z).toAdd) (fun z => (m z).toAdd) ⟨a.continuousOn, by simp⟩ ⟨b.continuousOn, by simp⟩⟩
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have i0 : U.toSubgroup.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  obtain ⟨t, t1, t2⟩ := (mem_nhds_subtype _ _ _).1 (w1 I mI).2.2.2.2
  obtain ⟨σ, σ1, σ2, σ3⟩ := IR.exists_inertia_not_isOfFinOrder_cyclotomicChar Y.odd t1
  obtain ⟨s₀, sI, rfl⟩ : σ ∈ I.map Z.pr := t2 (show (⟨σ, σ2⟩ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) ∈ _ from σ1)
  have sU := U.toSubgroup.pow_index_mem s₀
  replace sI := pow_mem sI U.toSubgroup.index
  have so : ¬ IsOfFinOrder (ch ((s₀ ^ U.toSubgroup.index) ^ p)) := by
    rw [ch, map_pow, map_pow, map_pow, map_pow]
    exact fun o => σ3 ((o.of_pow (Fact.out : p.Prime).ne_zero).of_pow i0)
  generalize s₀ ^ U.toSubgroup.index = s at *
  have cn : ∀ g ∈ U.toSubgroup, Z.pr g = 1 → Z.κ (s ^ p * g * (s ^ p)⁻¹ * g⁻¹) ∈ In Y → Z.κ g ∈ In Y := fun g m o h => ii g m fun c => l3 c g (sm g m)
    (ce p Y _ _ _ (hm _) so (by simpa [ch, o] using hm g) (by simpa only [map_mul, map_inv] using h))
  have key : U.toSubgroup ⊓ Z.pr.ker ≤ (In Y).comap Z.κ := fun g ⟨m, (o : Z.pr g = 1)⟩ => by
    have s' := no.conj_mem s sU g
    have τ := mul_mem (pow_mem s' p) (inv_mem (pow_mem sU p))
    have v := mul_mem (no.conj_mem _ τ (s ^ p)) (inv_mem τ)
    have := cn _ τ (by simp [o]) (ii _ v fun c => by
      obtain ⟨V, v1, v2, v3⟩ := mem_nhds_iff.1 (((w2 _ _ (l1 c)).1 (fun J j => (l2 c).mono fun e h a b => h (n _ ⟨J, j, e, a, b, rfl⟩)) I mI).2 _ ((w1 I mI).2.2.1 g))
      obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one v2 v3
      have := N.isNormal'
      have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
      exact l4 c s _ _ Subgroup.index_ne_zero_of_finite (sm _ (inv_mem sU)) (sm _ (inv_mem s')) (v1 (hN (N.toSubgroup.pow_index_mem (s ^ p, (g * s * g⁻¹) ^ p))) (pow_mem (pow_mem sI _) _)
        (pow_mem (pow_mem (Subgroup.mem_map_of_mem (MulAut.conj g).toMonoidHom sI) _) _) (by simp [o])) _ rfl (sm _ v))
    refine cn g m o (inv_mem_iff.1 ?_)
    rwa [← map_inv, show (s ^ p * g * (s ^ p)⁻¹ * g⁻¹)⁻¹ = (g * s * g⁻¹) ^ p * (s ^ p)⁻¹ by rw [conj_pow]; group]
  have z := mo.2.1
  rw [← Subgroup.relIndex_comap] at z
  have := Subgroup.relIndex_eq_zero_of_le_left key z
  rw [Subgroup.inf_relIndex_right] at this
  exact i0 (Subgroup.index_eq_zero_of_relIndex_eq_zero this)
end ProPGrothendieck.SO.F
