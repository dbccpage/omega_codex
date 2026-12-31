import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.TraceCalculus
import Gln.Functoriality.SmallRank.AutomorphicForms.FiniteMultiplicity.MinimalInvariantSubspaces
section
open scoped Topology InnerProductSpace ComplexConjugate
open Filter
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Sep
open LocalHarmonicAnalysis SymplecticTransfer
section gen
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem fd_cpt {K : E →L[ℂ] E} (hK : IsCompactOperator K) (W : Submodule ℂ E) {δ : NNReal}
    (h : ∀ w ∈ W, ‖w‖ ≤ δ * ‖K w‖) : FiniteDimensional ℂ W := by
  obtain ⟨C, hC, hn⟩ := hK
  have a : AntilipschitzWith δ (K ∘L W.subtypeL) := ContinuousLinearMap.antilipschitz_of_bound _ fun w => h w.1 w.2
  refine .of_totallyBounded_nhds_zero ℂ (U := (K ∘L W.subtypeL) ⁻¹' C) ?_
    (totallyBounded_preimage (a.isUniformInducing (K ∘L W.subtypeL).uniformContinuous) hC.totallyBounded)
  exact continuous_subtype_val.continuousAt.preimage_mem_nhds (t := K ⁻¹' C) hn
theorem tr_zero : HasTr (0 : E →L[ℂ] E) 0 :=
  ⟨0, 0, by simp [summable_zero], by simp [summable_zero], fun v => by simp,
    by simp⟩
theorem tr_smul {T : E →L[ℂ] E} {c} (a : ℂ) (h : HasTr T c) : HasTr (a • T) (a * c) := by
  simpa only [add_zero] using lin a h tr_zero
theorem tr_sum {ι : Type} (s : Finset ι) (T : ι → E →L[ℂ] E) (c : ι → ℂ) (h : ∀ i, HasTr (T i) (c i)) :
    HasTr (∑ i ∈ s, T i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tr_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    simpa only [one_smul, one_mul] using lin 1 (h i) ih
end gen
variable {G : Type} [Group G] [TopologicalSpace G] (X : URep G) {π : UnitaryContinuousRep G}
def ev (N : Submodule ℂ (BoundedIntertwiners X π (MonoidHom.id G))) (a : X.E) : N →ₗ[ℂ] π.E where
  toFun T := T.1.1 a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
set_option synthInstance.maxHeartbeats 200000 in
theorem ev_inj (N : Submodule ℂ (BoundedIntertwiners X π (MonoidHom.id G))) {a : X.E} (ha : a ≠ 0) : Function.Injective (ev X N a) :=
  (injective_iff_map_eq_zero _).2 fun T e => Subtype.ext (Subtype.ext (hom_zero T.1.2 ha e))
theorem hom_norm (j : BoundedIntertwiners X π (MonoidHom.id G)) (x y) : ‖j.1 x‖ * ‖y‖ = ‖x‖ * ‖j.1 y‖ := by
  obtain ⟨c, -, hc⟩ := hom_inner j.2 j.2
  have k : ∀ u, ‖j.1 u‖ ^ 2 = ‖c‖ * ‖u‖ ^ 2 := fun u => by
    have := congrArg norm (hc u u)
    rw [norm_mul, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    simpa only [norm_pow, norm_algebraMap', norm_norm] using this
  rw [← pow_left_inj₀ (by positivity) (by positivity) two_ne_zero, mul_pow, mul_pow, k, k]; ring
theorem finiteDimensional_range_multiplicityOperator (A R : π.E →L[ℂ] π.E) (hA : ∀ g, Commute A (π.L g)) (r : X.E →L[ℂ] X.E)
    (hR : ∀ j : BoundedIntertwiners X π (MonoidHom.id G), R ∘L j.1 = j.1 ∘L r) (r0 : r ≠ 0) (hc : IsCompactOperator (R * A))
    (AA : A * A = A) : FiniteDimensional ℂ (LinearMap.range (onM X π A hA)) := by
  obtain ⟨x, hx⟩ : ∃ x, r x ≠ 0 := by by_contra! h; exact r0 (ContinuousLinearMap.ext h)
  have x0 : x ≠ 0 := fun e => hx (by rw [e, map_zero])
  have p : 0 < ‖r x‖ := norm_pos_iff.2 hx
  have := fd_cpt hc (LinearMap.range (ev X (LinearMap.range (onM X π A hA)) x)) (δ := ⟨‖x‖ / ‖r x‖, by positivity⟩) (by
    rintro _ ⟨⟨j, j', e⟩, rfl⟩
    have e1 : A (j.1 x) = j.1 x := by rw [← e]; exact congrArg (fun T : π.E →L[ℂ] π.E => T (j'.1 x)) AA
    have e2 : R (j.1 x) = j.1 (r x) := congrArg (fun T : X.E →L[ℂ] π.E => T x) (hR j)
    show ‖j.1 x‖ ≤ ‖x‖ / ‖r x‖ * ‖R (A (j.1 x))‖
    rw [e1, e2, div_mul_eq_mul_div, le_div_iff₀ p, hom_norm])
  exact (LinearEquiv.ofInjective _ (ev_inj X _ x0)).symm.finiteDimensional
theorem exists_orthonormal_basis_of_injective {N E : Type} [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (f : N →ₗ[ℂ] E) (hf : Function.Injective f) :
    ∃ (m : ℕ) (b : Module.Basis (Fin m) ℂ N), ∀ (x : N) k, ⟪f (b k), f x⟫_ℂ = b.repr x k := by
  let e := LinearEquiv.ofInjective _ hf
  let o := stdOrthonormalBasis ℂ (LinearMap.range f)
  refine ⟨_, o.toBasis.map e.symm, fun x k => ?_⟩
  have e1 : f (o.toBasis.map e.symm k) = (o k).1 := congrArg Subtype.val (e.apply_symm_apply (o k))
  rw [e1]
  simp only [Module.Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  rfl
theorem exists_orthonormal_basis_intertwiners (N : Submodule ℂ (BoundedIntertwiners X π (MonoidHom.id G))) [FiniteDimensional ℂ N] :
    ∃ (m : ℕ) (b : Module.Basis (Fin m) ℂ N), ∀ (x : N) k u, adjoint (b k).1.1 (x.1.1 u) = b.repr x k • u := by
  have := X.nontriv
  obtain ⟨a, ha⟩ := exists_norm_eq X.E zero_le_one
  have a0 : a ≠ 0 := fun e => by simp [e] at ha
  obtain ⟨m, b, hb⟩ := exists_orthonormal_basis_of_injective (N := N) (E := π.E) (ev X N a) (ev_inj X N a0)
  refine ⟨m, b, fun x k u => ?_⟩
  obtain ⟨c, h1, h2⟩ := hom_inner (b k).1.2 x.1.2
  have := h2 a a
  rw [inner_self_eq_norm_sq_to_K, ha] at this
  rw [h1, ← hb, show ⟪ev X N a (b k), ev X N a x⟫_ℂ = _ from this]
  simp
theorem iso_ext {S T : π.E →L[ℂ] π.E} (h : ∀ j : BoundedIntertwiners X π (MonoidHom.id G), ∀ u, S (j.1 u) = T (j.1 u)) :
    S * IsotypicProjection₂ X π = T * IsotypicProjection₂ X π := ContinuousLinearMap.ext fun x =>
  iso_le X (W := LinearMap.eqLocus S.toLinearMap T.toLinearMap) (isClosed_eq S.continuous T.continuous) h (isotypicProj_mem X π x)
theorem trace_isotypic_eq_mul_finiteRankTrace (A R : π.E →L[ℂ] π.E) (hA : ∀ g, Commute A (π.L g)) (r : X.E →L[ℂ] X.E)
    (hr : ∀ (j : BoundedIntertwiners X π (MonoidHom.id G)) x, R (j.1 x) = j.1 (r x))
    [FiniteDimensional ℂ (LinearMap.range (onM X π A hA))] (c) (S : HasTr (R * A * IsotypicProjection₂ X π) c) (t) (ht : HasTr r t) :
    c = t * finiteRankTrace₃ (onM X π A hA) := by
  obtain ⟨m, b, hb⟩ := exists_orthonormal_basis_intertwiners X (LinearMap.range (onM X π A hA))
  have k : ∀ k, HasTr ((b k).1.1 ∘L r ∘L (adjoint (b k).1.1 ∘L A ∘L IsotypicProjection₂ X π))
      (b.repr ⟨onM X π A hA (b k).1, _, rfl⟩ k * t) := fun k => by
    obtain ⟨c', h1, h2⟩ := rect (adjoint (b k).1.1 ∘L A ∘L IsotypicProjection₂ X π) (b k).1.1 ht
    have e : (adjoint (b k).1.1 ∘L A ∘L IsotypicProjection₂ X π) ∘L (b k).1.1 ∘L r =
        b.repr ⟨onM X π A hA (b k).1, _, rfl⟩ k • r := ContinuousLinearMap.ext fun u => by
      show adjoint (b k).1.1 (A (IsotypicProjection₂ X π ((b k).1.1 (r u)))) = _
      rw [isotypicProj_eq_self X (iso_mem X _ _)]; exact hb ⟨onM X π A hA (b k).1, _, rfl⟩ k (r u)
    rwa [← uniq (e ▸ h2) (tr_smul _ ht)]
  have s := tr_sum Finset.univ _ _ k
  have e : ∑ k, (b k).1.1 ∘L r ∘L (adjoint (b k).1.1 ∘L A ∘L IsotypicProjection₂ X π) = R * A * IsotypicProjection₂ X π := by
    rw [← iso_ext X (S := ∑ k, (b k).1.1 ∘L r ∘L adjoint (b k).1.1 ∘L A) fun j u => ?_, Finset.sum_mul]; · rfl
    have := congrArg (fun x : LinearMap.range (onM X π A hA) => x.1.1 (r u)) (b.sum_repr ⟨onM X π A hA j, j, rfl⟩)
    have e2 : (R * A) (j.1 u) = (onM X π A hA j).1 (r u) := hr (onM X π A hA j) u
    rw [e2, ← this]
    simp only [Submodule.coe_sum, Submodule.coe_smul, _root_.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show adjoint (b k).1.1 (A (j.1 u)) = _ from hb ⟨onM X π A hA j, j, rfl⟩ k u, map_smul, map_smul]
  rw [uniq S (e ▸ s), finiteRankTrace₃, LinearMap.trace_eq_matrix_trace ℂ b, ← Finset.sum_mul, mul_comm]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]; rfl
theorem trace_isotypic_cases_multiplicityOperator (A R : π.E →L[ℂ] π.E) (hA : ∀ g, Commute A (π.L g)) (r : X.E →L[ℂ] X.E)
    (hR : ∀ j : BoundedIntertwiners X π (MonoidHom.id G), R ∘L j.1 = j.1 ∘L r)
    [FiniteDimensional ℂ (LinearMap.range (onM X π A hA))] (c) (h : HasTr (IsotypicProjection₂ X π * (R * A)) c) :
    (onM X π A hA = 0 → c = 0) ∧ (onM X π A hA ≠ 0 → (∃ t, HasTr r t)) ∧
      ∀ t, HasTr r t → c = t * finiteRankTrace₃ (onM X π A hA) := by
  have hr : ∀ (j : BoundedIntertwiners X π (MonoidHom.id G)) x, R (j.1 x) = j.1 (r x) := fun j x =>
    congrArg (fun T : X.E →L[ℂ] π.E => T x) (hR j)
  have S : HasTr (R * A * IsotypicProjection₂ X π) c := by
    obtain ⟨c', h1, h2⟩ := cyc (IsotypicProjection₂ X π) h
    have pp : IsotypicProjection₂ X π * IsotypicProjection₂ X π = IsotypicProjection₂ X π := ContinuousLinearMap.ext fun x => isotypicProj_eq_self X (isotypicProj_mem X π x)
    rw [← mul_assoc, pp] at h1
    rw [uniq h h1]
    rwa [iso_ext X (S := IsotypicProjection₂ X π * (R * A)) (T := R * A) fun j u => isotypicProj_eq_self X (by
      have := iso_mem X (onM X π A hA j) (r u); rwa [← hr] at this)] at h2
  refine ⟨fun z => ?_, fun z => ?_, fun t ht => ?_⟩
  · rw [iso_ext X (S := R * A) (T := 0) fun j u => by
      have : A (j.1 u) = 0 := congrArg (fun f : Module.End ℂ (BoundedIntertwiners X π (MonoidHom.id G)) => (f j).1 u) z
      show R (A _) = 0
      rw [this, map_zero], zero_mul] at S
    exact uniq S tr_zero
  · obtain ⟨j, hj⟩ : ∃ j, onM X π A hA j ≠ 0 := by by_contra! h; exact z (LinearMap.ext h)
    obtain ⟨d, h1, h2⟩ := hom_inner (onM X π A hA j).2 (onM X π A hA j).2
    have d0 : d ≠ 0 := fun e => hj (Subtype.ext (ContinuousLinearMap.ext fun u =>
      inner_self_eq_zero (𝕜 := ℂ).1 (by rw [h2, e, zero_mul])))
    obtain ⟨t, ht, -⟩ := rect j.1 (adjoint (onM X π A hA j).1) S
    have e : adjoint (onM X π A hA j).1 ∘L (R * A * IsotypicProjection₂ X π) ∘L j.1 = d • r := ContinuousLinearMap.ext fun u => by
      show adjoint (onM X π A hA j).1 (R (A (IsotypicProjection₂ X π (j.1 u)))) = d • r u
      rw [isotypicProj_eq_self X (iso_mem X j u), ← h1, ← hr]; rfl
    have := tr_smul d⁻¹ (e ▸ ht)
    rw [smul_smul, inv_mul_cancel₀ d0, one_smul] at this
    exact ⟨_, this⟩
  · exact trace_isotypic_eq_mul_finiteRankTrace X A R hA r hr c S t ht
end SimpleTraceFormula.Sep
namespace SimpleTraceFormula
open SimpleTraceFormula.Sep
theorem sep : IsotypicSeparation := fun _ _ _ _ X => ⟨commute_isotypicProj_of_commute_action X, commute_action_isotypicProj X, exists_common_trace_isotypicProj_mul X, fun _ A R hA r hR =>
  ⟨finiteDimensional_range_multiplicityOperator X A R hA r hR, fun _ => trace_isotypic_cases_multiplicityOperator X A R hA r hR⟩⟩
end SimpleTraceFormula
end
end
section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace BoundedConductorFiniteness
open LocalHarmonicAnalysis SymplecticTransfer

section
variable {H G K : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
def IntertwinersFixedBySubgroup (X : URep G) (π : UnitaryContinuousRep H) (j1 : G →* H) (j2 : K →* H) (J : Subgroup K) : Submodule ℂ (X.E →L[ℂ] π.E) where
  carrier := {T | T ∈ BoundedIntertwiners X π j1 ∧ ∀ k ∈ J, ∀ u, π.ρ (j2 k) (T u) = T u}
  zero_mem' := ⟨zero_mem _, fun _ _ _ => by simp⟩
  add_mem' := fun h h' => ⟨add_mem h.1 h'.1, fun k hk u => by simp [h.2 k hk u, h'.2 k hk u]⟩
  smul_mem' := fun c _ h => ⟨Submodule.smul_mem _ c h.1, fun k hk u => by simp [h.2 k hk u]⟩
def Fix (π : UnitaryContinuousRep H) (j2 : K →* H) (J : Subgroup K) : Submodule ℂ π.E where
  carrier := {v | ∀ k ∈ J, π.ρ (j2 k) v = v}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun h h' k hk => by rw [map_add, h k hk, h' k hk]
  smul_mem' := fun c _ h k hk => by rw [map_smul, h k hk]
theorem fix_closed (π : UnitaryContinuousRep H) (j2 : K →* H) (J : Subgroup K) : IsClosed (Fix π j2 J : Set π.E) := by
  have : (Fix π j2 J : Set π.E) = ⋂ k ∈ J, {v | π.ρ (j2 k) v = v} := by ext; simp [Fix]
  rw [this]
  exact isClosed_biInter fun k _ => isClosed_eq (π.ρ (j2 k)).continuous continuous_id
theorem comm_proj {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (W : Submodule ℂ E)
    [W.HasOrthogonalProjection] (U : E ≃ₗᵢ[ℂ] E) (h : ∀ v ∈ W, U v ∈ W) (h' : ∀ v ∈ W, U.symm v ∈ W) (v : E) :
    W.starProjection (U v) = U (W.starProjection v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (h _ (Submodule.coe_mem _)) fun w hw => ?_
  have e : U v - U (W.starProjection v) = U (v - W.starProjection v) := by rw [map_sub]
  rw [e, ← U.apply_symm_apply w, LinearIsometryEquiv.inner_map_map]
  exact Submodule.inner_left_of_mem_orthogonal (h' w hw) (W.sub_starProjection_mem_orthogonal v)
end
section main
variable {H G K : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group K] [TopologicalSpace K]

def opP {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (μ : Measure H) (a : H → ℂ)
    {G' : Type} [Group G'] [TopologicalSpace G'] (ρ : G' →* (V ≃ₗᵢ[ℂ] V))
    (hρ : ∀ v, Continuous fun g => ρ g v) (p : H → G') (hp : Continuous p) (ha : Integrable a μ) : V →L[ℂ] V :=
  have hi : ∀ v, Integrable (fun x => a x • ρ (p x) v) μ := fun v =>
    (ha.norm.mul_const ‖v‖).mono' (ha.1.smul ((hρ v).comp hp).aestronglyMeasurable)
      (.of_forall fun x => by rw [norm_smul, LinearIsometryEquiv.norm_map])
  LinearMap.mkContinuous
    { toFun := fun v => ∫ x, a x • ρ (p x) v ∂μ
      map_add' := fun v w => by simp only [map_add, smul_add]; exact integral_add (hi v) (hi w)
      map_smul' := fun c v => by simp only [map_smul, RingHom.id_apply, smul_comm (a _) c, integral_smul] }
    (∫ x, ‖a x‖ ∂μ) fun v => by
      rw [← integral_mul_const]
      exact norm_integral_le_of_norm_le (ha.norm.mul_const _)
        (.of_forall fun x => by rw [norm_smul, LinearIsometryEquiv.norm_map])
theorem opP_apply {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (μ : Measure H)
    (a : H → ℂ) {G' : Type} [Group G'] [TopologicalSpace G']
    (ρ : G' →* (V ≃ₗᵢ[ℂ] V)) (hρ : ∀ v, Continuous fun g => ρ g v) (p : H → G') (hp : Continuous p)
    (ha : Integrable a μ) (v : V) : opP μ a ρ hρ p hp ha v = ∫ x, a x • ρ (p x) v ∂μ := rfl

theorem finiteDimensional_intertwinersFixedBySubgroup (sep : IsotypicSeparation) (π : UnitaryContinuousRep H) (μ : Measure H) [IsFiniteMeasureOnCompacts μ] (hc : CompactApproximateIdentity π μ)
    (j1 : G →* H) (j2 : K →* H) (hj1 : Continuous j1) (p1 : H → G) (p2 : H → K) (hp1 : Continuous p1)
    (hp2 : Continuous p2) (h1 : p1 1 = 1) (h2 : p2 1 = 1) (hp : ∀ x, x = j1 (p1 x) * j2 (p2 x))
    (comm : ∀ a b, j1 a * j2 b = j2 b * j1 a) (X : URep G) (J : Subgroup K) (hJ : IsOpen (J : Set K)) :
    FiniteDimensional ℂ (IntertwinersFixedBySubgroup X π j1 j2 J) := by
  classical
  set W := Fix π j2 J
  have : CompleteSpace W := (fix_closed π j2 J).completeSpace_coe
  set A : π.E →L[ℂ] π.E := W.starProjection with hAdef
  set π' : UnitaryContinuousRep G := π.comp j1 hj1
  have stab : ∀ (g : G), ∀ v ∈ W, π.ρ (j1 g) v ∈ W := fun g v hv k hk => by
    rw [← π.mul, ← comm, π.mul, hv k hk]
  have hA : ∀ g, Commute A (π'.L g) := fun g => by
    ext v
    show W.starProjection (π.ρ (j1 g) v) = π.ρ (j1 g) (W.starProjection v)
    refine comm_proj W (π.ρ (j1 g)) (stab g) (fun v hv => ?_) v
    have e : (π.ρ (j1 g)).symm v = π.ρ (j1 g⁻¹) v := by rw [map_inv, map_inv]; rfl
    rw [e]; exact stab _ v hv
  have := X.nontriv
  obtain ⟨u0, hu0⟩ := exists_ne (0 : X.E)
  have hu : 0 < ‖u0‖ := norm_pos_iff.2 hu0
  set U : Set H := {x | p2 x ∈ J ∧ ‖X.ρ (p1 x) u0 - u0‖ < ‖u0‖ / 2}
  have hU : U ∈ 𝓝 (1 : H) := IsOpen.mem_nhds ((hJ.preimage hp2).inter (isOpen_lt
    (((X.cont u0).comp hp1).sub continuous_const).norm continuous_const)) ⟨by rw [h2]; exact J.one_mem,
      by simp [h1, hu]⟩
  obtain ⟨α, ac, as, aU, a0, a1, hcpt⟩ := hc U hU
  have ai : Integrable (fun x => (α x : ℂ)) μ :=
    (Complex.continuous_ofReal.comp ac).integrable_of_hasCompactSupport (as.comp_left Complex.ofReal_zero)
  set R := opP μ (fun x => (α x : ℂ)) π.ρ π.cont (fun x => j1 (p1 x)) (hj1.comp hp1) ai
  set r := opP μ (fun x => (α x : ℂ)) X.ρ X.cont p1 hp1 ai
  have intX : ∀ u, Integrable (fun x => (α x : ℂ) • X.ρ (p1 x) u) μ := fun u =>
    ((Complex.continuous_ofReal.comp ac).smul ((X.cont u).comp hp1)).integrable_of_hasCompactSupport
      ((as.comp_left Complex.ofReal_zero).smul_right)
  have hR : ∀ j : BoundedIntertwiners X π' (MonoidHom.id G), R ∘L j.1 = j.1 ∘L r := fun j => by
    ext u
    simp only [ContinuousLinearMap.comp_apply, R, r, opP_apply]
    rw [← j.1.integral_comp_comm (intX u)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [map_smul]
    rw [j.2 (p1 x) u]; rfl
  have rne : r ≠ 0 := by
    intro h0
    have e1 : r u0 - u0 = ∫ x, (α x : ℂ) • (X.ρ (p1 x) u0 - u0) ∂μ := by
      have : ∫ x, (α x : ℂ) • u0 ∂μ = u0 := by
        rw [integral_smul_const, integral_complex_ofReal, a1]; simp
      simp only [r, opP_apply, smul_sub]
      rw [integral_sub (intX u0) (ai.smul_const u0), this]
    have e2 : ‖r u0 - u0‖ ≤ ‖u0‖ / 2 := by
      rw [e1]
      refine (norm_integral_le_of_norm_le (g := fun x => α x * (‖u0‖ / 2))
        ((ac.integrable_of_hasCompactSupport as).mul_const _) (.of_forall fun x => ?_)).trans ?_
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (a0 x)]
        by_cases hx : α x = 0
        · simp [hx]
        · exact mul_le_mul_of_nonneg_left (aU hx).2.le (a0 x)
      · rw [integral_mul_const, a1, one_mul]
    rw [h0, ContinuousLinearMap.zero_apply, zero_sub, norm_neg] at e2
    linarith
  have hcpt' : IsCompactOperator (R * A) := by
    have : ⇑(R * A) = (fun v => ∫ x, (α x : ℂ) • π.ρ x v ∂μ) ∘ A := by
      funext v
      change R (A v) = _
      simp only [R, opP_apply]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : α x = 0
      · simp [hx]
      have hw : A v ∈ W := Submodule.coe_mem _
      show (α x : ℂ) • π.ρ (j1 (p1 x)) (A v) = (α x : ℂ) • π.ρ x (A v)
      have e := congrArg (fun y => π.ρ y (A v)) (hp x)
      rw [e, π.mul, hw _ (aU hx).1]
    rw [this]; exact hcpt.comp_clm A
  have hAA : A * A = A := by
    ext v
    exact (Submodule.starProjection_eq_self_iff (K := W)).2 (Submodule.coe_mem _)
  have fd := ((sep G X).2.2.2 π' A R hA r hR).1 rne hcpt' hAA
  let φ : IntertwinersFixedBySubgroup X π j1 j2 J →ₗ[ℂ] LinearMap.range (onM X π' A hA) :=
    { toFun := fun T => ⟨⟨T.1, T.2.1⟩, ⟨⟨T.1, T.2.1⟩, Subtype.ext (ContinuousLinearMap.ext fun u =>
        (Submodule.starProjection_eq_self_iff (K := W)).2 fun k hk => T.2.2 k hk u)⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have := fd
  exact FiniteDimensional.of_injective φ fun T T' e => Subtype.ext (congrArg (fun z : LinearMap.range (onM X π' A hA) => (z.1.1 : X.E →L[ℂ] π.E)) e)
end main
end BoundedConductorFiniteness
end SimpleTraceFormula
end
end
section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace IsotypicTrace
open LocalHarmonicAnalysis SymplecticTransfer BoundedConductorFiniteness

section
variable {H G K : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]

theorem symm_eq (π : UnitaryContinuousRep H) (g : H) (v : π.E) : (π.ρ g).symm v = π.ρ g⁻¹ v := by
  rw [map_inv]; rfl

theorem proj_comm {π : UnitaryContinuousRep H} {W : Submodule ℂ π.E} (hW : π.IsClosedInvariant W) [W.HasOrthogonalProjection] (g : H) (v : π.E) :
    W.starProjection (π.ρ g v) = π.ρ g (W.starProjection v) :=
  comm_proj W (π.ρ g) (hW.2 g) (fun v hv => by rw [symm_eq]; exact hW.2 _ v hv) v

theorem proj_hom {π : UnitaryContinuousRep H} {W : Submodule ℂ π.E} (hW : π.IsClosedInvariant W) [W.HasOrthogonalProjection] {X : URep G} {j : G →* H}
    {T : X.E →L[ℂ] π.E} (hT : T ∈ BoundedIntertwiners X π j) : W.starProjection ∘L T ∈ BoundedIntertwiners X π j := fun g u => by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hT g u, proj_comm hW]

theorem orth_ci {π : UnitaryContinuousRep H} {W : Submodule ℂ π.E} (hW : ∀ g, ∀ x ∈ W, π.ρ g x ∈ W) : π.IsClosedInvariant Wᗮ :=
  ⟨Submodule.isClosed_orthogonal _, fun g x hx => by
    refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
    have e : π.ρ g (π.ρ g⁻¹ u) = u := by rw [← π.mul, mul_inv_cancel, π.one]
    rw [← e, LinearIsometryEquiv.inner_map_map]
    exact (Submodule.mem_orthogonal _ _).1 hx _ (hW _ _ hu)⟩

theorem fix_ci (π : UnitaryContinuousRep H) {j1 : G →* H} {j2 : K →* H} (comm : ∀ a b, j1 a * j2 b = j2 b * j1 a)
    (gen : ∀ x, ∃ a b, x = j1 a * j2 b) (J : Subgroup K) (hJ : J.Normal) : π.IsClosedInvariant (Fix π j2 J) :=
  ⟨fix_closed π j2 J, fun g v hv k hk => by
    obtain ⟨a, b, rfl⟩ := gen g
    have e : j2 k * (j1 a * j2 b) = j1 a * j2 b * j2 (b⁻¹ * k * b⁻¹⁻¹) := by
      simp only [map_mul, map_inv, inv_inv]
      rw [← mul_assoc (j2 k), ← comm]
      group
    rw [← π.mul, e, π.mul, hv _ (hJ.conj_mem _ hk _)]⟩

theorem exists_irr {π : UnitaryContinuousRep H} {Q : Submodule ℂ π.E → Prop}
    (hirr : ∀ Z, π.IsClosedInvariant Z → Z ≠ ⊥ → ∃ V ≤ Z, π.IrrSub V ∧ Q V) {X : URep G} {T : X.E →L[ℂ] π.E}
    (hT : T ≠ 0) {Z0 : Submodule ℂ π.E} (hZ : π.IsClosedInvariant Z0) (hr : ∀ u, T u ∈ Z0) :
    ∃ V ≤ Z0, π.IrrSub V ∧ Q V ∧ ∃ y ∈ V, ∃ u, ⟪y, T u⟫_ℂ ≠ 0 := by
  let C : Submodule ℂ π.E :=
    { carrier := {y | ∀ h u, ⟪y, π.ρ h (T u)⟫_ℂ = 0}
      zero_mem' := fun _ _ => inner_zero_left _
      add_mem' := fun ha hb h u => by rw [inner_add_left, ha h u, hb h u, add_zero]
      smul_mem' := fun c _ ha h u => by rw [inner_smul_left, ha h u, mul_zero] }
  have hC : ∀ g, ∀ y ∈ C, π.ρ g y ∈ C := fun g y hy h u => by
    have e : π.ρ h (T u) = π.ρ g (π.ρ (g⁻¹ * h) (T u)) := by
      rw [← π.mul, mul_inv_cancel_left]
    rw [e, LinearIsometryEquiv.inner_map_map]
    exact hy _ u
  have hmem : ∀ u, T u ∈ Cᗮ := fun u => (Submodule.mem_orthogonal _ _).2 fun y hy => by
    simpa using hy 1 u
  have hne : Cᗮ ≠ ⊥ := by
    obtain ⟨u, hu⟩ : ∃ u, T u ≠ 0 := by
      by_contra h
      push Not at h
      exact hT (ContinuousLinearMap.ext h)
    exact fun e => hu (by simpa [e] using hmem u)
  have : CompleteSpace Z0 := hZ.1.completeSpace_coe
  have hle : Cᗮ ≤ Z0 := by
    have : Z0ᗮ ≤ C := fun y hy h u =>
      (Submodule.mem_orthogonal' _ _).1 hy _ (hZ.2 h _ (hr u))
    simpa [Submodule.orthogonal_orthogonal] using Submodule.orthogonal_le this
  obtain ⟨V, hV, hi, hq⟩ := hirr Cᗮ (orth_ci hC) hne
  refine ⟨V, hV.trans hle, hi, hq, ?_⟩
  by_contra hn
  push Not at hn
  refine hi.2.1 (eq_bot_iff.2 fun y hy => ?_)
  have hyC : y ∈ C := fun h u => by
    have e : y = π.ρ h (π.ρ h⁻¹ y) := by
      rw [← π.mul, mul_inv_cancel, π.one]
    rw [e, LinearIsometryEquiv.inner_map_map]
    exact hn _ (hi.1.2 _ _ hy) u
  have := Submodule.inner_right_of_mem_orthogonal hyC (hV hy)
  simpa using this

theorem homG_le_homJ_of_forall_normal_le (π : UnitaryContinuousRep H) {j1 : G →* H} {j2 : K →* H} (comm : ∀ a b, j1 a * j2 b = j2 b * j1 a)
    (gen : ∀ x, ∃ a b, x = j1 a * j2 b) (X : URep G) (J : Subgroup K) (hJ : J.Normal)
    (hirr : ∀ Z, π.IsClosedInvariant Z → Z ≠ ⊥ → ∃ V ≤ Z, π.IrrSub V ∧ ∃ J' : Subgroup K, J'.Normal ∧ IsOpen (J' : Set K) ∧ J' ≤ J ∧
      ∃ v ∈ V, v ≠ 0 ∧ ∀ k ∈ J', π.ρ (j2 k) v = v)
    (hyp : ∀ J' : Subgroup K, J'.Normal → IsOpen (J' : Set K) → J' ≤ J → IntertwinersFixedBySubgroup X π j1 j2 J' ≤ IntertwinersFixedBySubgroup X π j1 j2 J) :
    BoundedIntertwiners X π j1 ≤ IntertwinersFixedBySubgroup X π j1 j2 J := by
  intro T hT
  have hW := fix_ci π comm gen J hJ
  have : CompleteSpace (Fix π j2 J) := hW.1.completeSpace_coe
  set W := Fix π j2 J with hWd
  set T' : X.E →L[ℂ] π.E := T - W.starProjection ∘L T with hT'd
  have hT' : T' ∈ BoundedIntertwiners X π j1 := sub_mem hT (proj_hom hW hT)
  have hr : ∀ u, T' u ∈ Wᗮ := fun u => W.sub_starProjection_mem_orthogonal (T u)
  by_cases h0 : T' = 0
  · refine ⟨hT, fun k hk u => ?_⟩
    have e : T u = W.starProjection (T u) := by
      have := congrArg (fun S : X.E →L[ℂ] π.E => S u) h0
      simpa [hT'd, sub_eq_zero] using this
    have hm : T u ∈ W := by rw [e]; exact Submodule.coe_mem _
    exact hm k hk
  exfalso
  obtain ⟨V, hV, hi, ⟨J', hn, ho, hle, v, hv, v0, hfix⟩, y, hy, u, hyu⟩ :=
    exists_irr (Q := fun V => ∃ J' : Subgroup K, J'.Normal ∧ IsOpen (J' : Set K) ∧ J' ≤ J ∧
      ∃ v ∈ V, v ≠ 0 ∧ ∀ k ∈ J', π.ρ (j2 k) v = v) hirr h0 (orth_ci hW.2) hr
  have hF := fix_ci π comm gen J' hn
  have hVF : V ≤ Fix π j2 J' := by
    rcases hi.2.2 (V ⊓ Fix π j2 J') inf_le_left ⟨by
        rw [Submodule.coe_inf]; exact hi.1.1.inter hF.1, fun g x hx => ⟨hi.1.2 g x hx.1, hF.2 g x hx.2⟩⟩ with e | e
    · exact absurd ((Submodule.eq_bot_iff _).1 e v ⟨hv, hfix⟩) v0
    · exact inf_eq_left.1 e
  have : CompleteSpace V := hi.1.1.completeSpace_coe
  have hT2 : V.starProjection ∘L T' ∈ IntertwinersFixedBySubgroup X π j1 j2 J' :=
    ⟨proj_hom hi.1 hT', fun k hk u => hVF (Submodule.coe_mem _) k hk⟩
  have hz : ∀ u, V.starProjection (T' u) = 0 := fun u => by
    have h1 : V.starProjection (T' u) ∈ W := fun k hk => (hyp J' hn ho hle hT2).2 k hk u
    have h2 : V.starProjection (T' u) ∈ Wᗮ := hV (Submodule.coe_mem _)
    have := Submodule.inner_right_of_mem_orthogonal h1 h2
    simpa using this
  have := V.sub_starProjection_mem_orthogonal (T' u)
  rw [hz, sub_zero] at this
  exact hyu (Submodule.inner_right_of_mem_orthogonal hy this)
end
end IsotypicTrace
end SimpleTraceFormula
end
end
section
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace BoundedConductorFiniteness
open LocalHarmonicAnalysis
variable {H G K : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  (π : UnitaryContinuousRep H) (j1 : G →* H) (j2 : K →* H) (X : SymplecticTransfer.URep G)

def postcomposeRepOnOperators : Representation ℂ K (X.E →L[ℂ] π.E) where
  toFun k := { toFun := fun T => (π.ρ (j2 k)).toContinuousLinearEquiv.toContinuousLinearMap.comp T
               map_add' := fun _ _ => ContinuousLinearMap.comp_add _ _ _
               map_smul' := fun _ _ => ContinuousLinearMap.comp_smul _ _ _ }
  map_one' := by ext T u; simp [LocalHarmonicAnalysis.UnitaryContinuousRep.one]
  map_mul' k k' := by ext T u; simp [LocalHarmonicAnalysis.UnitaryContinuousRep.mul]

theorem fix_stab (J : Subgroup K) [J.Normal] (k : K) : ∀ v ∈ Fix π j2 J, π.ρ (j2 k) v ∈ Fix π j2 J := by
  intro v hv k' hk'
  have : k' * k = k * (k⁻¹ * k' * k) := by group
  rw [← π.mul, ← map_mul, this, map_mul, π.mul, hv _ (by simpa using ‹J.Normal›.conj_mem _ hk' k⁻¹)]

variable {π j1 j2 X}

theorem proj (comm : ∀ a b, j1 a * j2 b = j2 b * j1 a) (J1 J2 : Subgroup K) [J1.Normal] [J2.Normal]
    [FiniteDimensional ℂ (IntertwinersFixedBySubgroup X π j1 j2 J1)]
    (hprop : ∀ r, Irr (postcomposeRepOnOperators π j2 X) r → r ≤ IntertwinersFixedBySubgroup X π j1 j2 J1 → r ≤ IntertwinersFixedBySubgroup X π j1 j2 J2) :
    IntertwinersFixedBySubgroup X π j1 j2 J1 ≤ IntertwinersFixedBySubgroup X π j1 j2 J2 := by
  classical
  set W := Fix π j2 J2
  have : CompleteSpace W := (fix_closed π j2 J2).completeSpace_coe
  set P : π.E →L[ℂ] π.E := W.starProjection
  have inv_stab : ∀ k, ∀ v ∈ W, (π.ρ (j2 k)).symm v ∈ W := fun k v hv => by
    have e : (π.ρ (j2 k)).symm v = π.ρ (j2 k⁻¹) v := by rw [map_inv, map_inv]; rfl
    rw [e]; exact fix_stab π j2 J2 _ v hv
  have Pk : ∀ k v, P (π.ρ (j2 k) v) = π.ρ (j2 k) (P v) := fun k v =>
    comm_proj W (π.ρ (j2 k)) (fix_stab π j2 J2 k) (inv_stab k) v
  have stabG : ∀ (g : G), ∀ v ∈ W, π.ρ (j1 g) v ∈ W := fun g v hv k hk => by
    rw [← π.mul, ← comm, π.mul, hv k hk]
  have Pg : ∀ g v, P (π.ρ (j1 g) v) = π.ρ (j1 g) (P v) := fun g v =>
    comm_proj W (π.ρ (j1 g)) (stabG g) (fun v hv => by
      have e : (π.ρ (j1 g)).symm v = π.ρ (j1 g⁻¹) v := by rw [map_inv, map_inv]; rfl
      rw [e]; exact stabG _ v hv) v
  let Φ : IntertwinersFixedBySubgroup X π j1 j2 J1 →ₗ[ℂ] (X.E →L[ℂ] π.E) :=
    { toFun := fun T => T.1 - P ∘L T.1
      map_add' := fun T T' => by simp only [Submodule.coe_add, ContinuousLinearMap.comp_add]; abel
      map_smul' := fun c T => by simp [ContinuousLinearMap.comp_smul, smul_sub] }
  set Y := LinearMap.range Φ
  have hΦ : ∀ T : IntertwinersFixedBySubgroup X π j1 j2 J1, Φ T ∈ IntertwinersFixedBySubgroup X π j1 j2 J1 := fun T =>
    ⟨fun g u => by
      show T.1 (X.ρ g u) - P (T.1 (X.ρ g u)) = π.ρ (j1 g) (T.1 u - P (T.1 u))
      rw [T.2.1 g u, Pg, map_sub], fun k hk u => by
      show π.ρ (j2 k) (T.1 u - P (T.1 u)) = T.1 u - P (T.1 u)
      rw [map_sub, ← Pk, T.2.2 k hk u]⟩
  have hYle : Y ≤ IntertwinersFixedBySubgroup X π j1 j2 J1 := by rintro _ ⟨T, rfl⟩; exact hΦ T
  have hUInvertiblePart : Inv (postcomposeRepOnOperators π j2 X) Y := by
    rintro k _ ⟨T, rfl⟩
    have hT' : (postcomposeRepOnOperators π j2 X k) T.1 ∈ IntertwinersFixedBySubgroup X π j1 j2 J1 := ⟨fun g u => by
        show π.ρ (j2 k) (T.1 (X.ρ g u)) = π.ρ (j1 g) (π.ρ (j2 k) (T.1 u))
        rw [T.2.1 g u, ← π.mul, ← π.mul, comm], fun k' hk' u => by
        show π.ρ (j2 k') (π.ρ (j2 k) (T.1 u)) = π.ρ (j2 k) (T.1 u)
        have : k' * k = k * (k⁻¹ * k' * k) := by group
        rw [← π.mul, ← map_mul, this, map_mul, π.mul, T.2.2 _ (by simpa using ‹J1.Normal›.conj_mem _ hk' k⁻¹) u]⟩
    refine ⟨⟨_, hT'⟩, ContinuousLinearMap.ext fun u => ?_⟩
    show π.ρ (j2 k) (T.1 u) - P (π.ρ (j2 k) (T.1 u)) = π.ρ (j2 k) (T.1 u - P (T.1 u))
    rw [Pk, map_sub]
  have hY : Y = ⊥ := by
    by_contra h0
    have : FiniteDimensional ℂ Y := Submodule.finiteDimensional_of_le hYle
    obtain ⟨r, hrY, hr⟩ := exists_irr (postcomposeRepOnOperators π j2 X) hUInvertiblePart h0
    obtain ⟨T'', hT'', h''⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr.2.1
    have h2 := hprop r hr (hrY.trans hYle) hT''
    obtain ⟨T, hT⟩ := hrY hT''
    apply h''
    ext u
    have hW : T'' u ∈ W := fun k hk => h2.2 k hk u
    have hWp : T'' u ∈ Wᗮ := by
      rw [← hT]
      show T.1 u - P (T.1 u) ∈ Wᗮ
      exact W.sub_starProjection_mem_orthogonal _
    simpa using Submodule.inner_right_of_mem_orthogonal hW hWp
  intro T hT
  have hz : Φ ⟨T, hT⟩ = 0 := by
    have : Φ ⟨T, hT⟩ ∈ Y := ⟨_, rfl⟩
    rw [hY] at this; exact this
  refine ⟨hT.1, fun k hk u => ?_⟩
  have e : T u = P (T u) := sub_eq_zero.1 (congrArg (fun S' : X.E →L[ℂ] π.E => S' u) hz)
  rw [e]
  exact (Submodule.coe_mem (W.orthogonalProjectionOnto (T u))) k hk
end BoundedConductorFiniteness
end SimpleTraceFormula
end
end
