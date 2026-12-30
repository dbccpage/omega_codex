import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.HomologyCoordinates

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Filter Topology LieAlgebra
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] {G : Subgroup (MulAut Q)} {W : Submodule ℂ_[p] (Q → ℂ_[p])} {σ L : G → Module.End ℂ_[p] W}
def logarithmSpanLieSubalgebra (c : ∀ k k', L k * L k' - L k' * L k ∈ Submodule.span ℚ_[p] (Set.range L)) : LieSubalgebra ℂ_[p] (Module.End ℂ_[p] W) :=
  ⟨Submodule.span _ (Set.range L), fun {x y} a b => Submodule.span_induction₂ (p := fun x y _ _ => ⁅x, y⁆ ∈ Submodule.span ℂ_[p] (Set.range L))
    (by rintro _ _ ⟨k, rfl⟩ ⟨k', rfl⟩; exact Submodule.span_subset_span ℚ_[p] _ _ (c k k')) (by simp) (by simp) (fun _ _ _ _ _ _ u v => by rw [add_lie]; exact add_mem u v)
    (fun _ _ _ _ _ _ u v => by rw [lie_add]; exact add_mem u v) (fun r _ _ _ _ u => by rw [smul_lie]; exact Submodule.smul_mem _ _ u) (fun r _ _ _ _ u => by rw [lie_smul]; exact Submodule.smul_mem _ _ u) a b⟩
theorem norm_prime_padicComplex_lt_one₃ : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
theorem finsupp_sum_smul_log_eq_logCombination (h : ∀ k φ, (L k φ).1 = lg k.1 φ.1) (θ : G →₀ ℂ_[p]) (φ : W) : ((θ.sum fun k a => a • L k) φ).1 = lw (θ.mapDomain (↑)) φ.1 := by
  rw [lw, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  simp [Finsupp.sum, h]
theorem mem_of_mem_support_mapDomain_union {K : Subgroup (MulAut Q)} (θ θ' : G →₀ ℂ_[p]) (h : ∀ k ∈ θ.support, k.1 ∈ K) (h' : ∀ k ∈ θ'.support, k.1 ∈ K) : ∀ k ∈ (θ.mapDomain (↑)).support ∪ (θ'.mapDomain (↑)).support, k ∈ K := fun k m => by
  rcases Finset.mem_union.1 m with m | m <;> obtain ⟨a, b, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support m)
  exacts [h a b, h' a b]
variable (c : ∀ k k', L k * L k' - L k' * L k ∈ Submodule.span ℚ_[p] (Set.range L)) (h : ∀ k φ, (σ k φ).1 = φ.1 ∘ k.1 ∧ (L k φ).1 = lg k.1 φ.1 ∧
  ∀ y, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (φ.1 ((k.1 ^ p ^ n) y) - φ.1 y)) atTop (nhds (lg k.1 φ.1 y)))
include h
theorem a0_ad (k : G) : ∃ A : logarithmSpanLieSubalgebra c →ₗ⁅ℂ_[p]⁆ logarithmSpanLieSubalgebra c, ∀ X, (A X).1 = σ k⁻¹ * X.1 * σ k := by
  have i : σ k * σ k⁻¹ = 1 := LinearMap.ext fun φ => Subtype.ext (funext fun y => by simp [(h _ _).1])
  let f := (LinearMap.mulRight ℂ_[p] (σ k)).comp (LinearMap.mulLeft ℂ_[p] (σ k⁻¹))
  have m : (logarithmSpanLieSubalgebra c).toSubmodule ≤ (logarithmSpanLieSubalgebra c).toSubmodule.comap f := Submodule.span_le.2 (by
    rintro _ ⟨g, rfl⟩
    refine Submodule.subset_span ⟨k * g * k⁻¹, LinearMap.ext fun φ => Subtype.ext (funext fun y => ?_)⟩
    simp [f, (h _ _).1, (h _ _).2.1, lg, conj_pow])
  refine ⟨⟨f.restrict m, fun {x y} => Subtype.ext ?_⟩, fun _ => rfl⟩
  show σ k⁻¹ * (x.1 * y.1 - y.1 * x.1) * σ k = σ k⁻¹ * x.1 * σ k * (σ k⁻¹ * y.1 * σ k) - σ k⁻¹ * y.1 * σ k * (σ k⁻¹ * x.1 * σ k)
  simp only [mul_assoc, ← mul_assoc (σ k), i, one_mul, mul_sub, sub_mul]
theorem a0_rep {r : ℕ} (ρ : G →* Matrix (Fin r) (Fin r) ℂ_[p]) {l : Fin r → Q → ℂ_[p]} (m : ∀ i, l i ∈ W) (e : ∀ i (k : G), l i ∘ k.1 = ∑ j, ρ k i j • l j) (li : LinearIndependent ℂ_[p] l) :
    (∀ (E : Type) [TopologicalSpace E] (f : E → G), (∀ i y, Continuous fun g => l i ((f g).1 y)) → Continuous (ρ ∘ f)) ∧ ∃ μ : logarithmSpanLieSubalgebra c →ₗ⁅ℂ_[p]⁆ Matrix (Fin r) (Fin r) ℂ_[p], (∀ X i, (X.1 ⟨l i, m i⟩).1 = ∑ j, (-μ X) i j • l j) ∧
      (∀ k X X', X'.1 = σ k⁻¹ * X.1 * σ k → μ X' = ρ k * μ X * ρ k⁻¹) ∧ ∀ k, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ • (ρ k ^ p ^ n - 1)) atTop (𝓝 (-μ ⟨L k, Submodule.subset_span ⟨k, rfl⟩⟩)) := by
  let ev : Matrix (Fin r) (Fin r) ℂ_[p] →ₗ[ℂ_[p]] Fin r → Q → ℂ_[p] := (Fintype.linearCombination ℂ_[p] l).compLeft (Fin r)
  have ea : ∀ A i, ev A i = ∑ j, A i j • l j := fun _ _ => rfl
  have ei : Function.Injective ev := fun A B o => funext fun i => li.fintypeLinearCombination_injective (congrFun o i)
  have ce := ev.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 ei)
  let T : Module.End ℂ_[p] W →ₗ[ℂ_[p]] Fin r → Q → ℂ_[p] := LinearMap.pi fun i => W.subtype.comp (LinearMap.applyₗ ⟨l i, m i⟩)
  have mu : ∀ {X Y A B}, T X = ev A → T Y = ev B → T (X * Y) = ev (B * A) := fun {X Y A B} a b => funext fun i => by
    have : Y ⟨l i, m i⟩ = ∑ j, B i j • ⟨l j, m j⟩ := Subtype.ext ((congrFun b i).trans (by simp [ea]))
    show (X (Y ⟨l i, m i⟩)).1 = _
    simp only [this, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, ea, Matrix.mul_apply, Finset.sum_smul, show ∀ j, (X ⟨l j, m j⟩).1 = _ from congrFun a, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  have s : ∀ k, T (σ k) = ev (ρ k) := fun k => funext fun i => (h k _).1.trans (e i k)
  have t : ∀ k, Tendsto (fun n : ℕ => ev (((p : ℂ_[p]) ^ n)⁻¹ • (ρ k ^ p ^ n - 1))) atTop (𝓝 (T (L k))) := fun k => tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun y => by
    have := (h k ⟨l i, m i⟩).2.2 y
    rw [← (h _ _).2.1] at this
    refine this.congr fun n => ?_
    rw [← map_pow, ← map_one ρ, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, ea, ea, ← e, ← e]; rfl
  obtain ⟨g, hg⟩ := ev.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ei)
  have k : ∀ X : logarithmSpanLieSubalgebra c, T X = ev (g (T X)) := fun X => by
    obtain ⟨A, a⟩ := (Submodule.span_le (p := ev.range.comap T)).2 (by rintro _ ⟨k, rfl⟩; exact ce.isClosed_range.mem_of_tendsto (t k) (.of_forall fun _ => ⟨_, rfl⟩)) X.2
    rw [← a]; exact congrArg ev (LinearMap.congr_fun hg A).symm
  obtain ⟨μ, u⟩ : ∃ μ : logarithmSpanLieSubalgebra c →ₗ⁅ℂ_[p]⁆ Matrix (Fin r) (Fin r) ℂ_[p], ∀ X : logarithmSpanLieSubalgebra c, T X = ev (-μ X) := ⟨⟨-g.comp (T.comp (logarithmSpanLieSubalgebra c).subtype), fun {x y} => by
    show -g (T (x.1 * y.1 - y.1 * x.1)) = -g (T x) * -g (T y) - -g (T y) * -g (T x)
    rw [map_sub, mu (k x) (k y), mu (k y) (k x), ← map_sub, neg_mul_neg, neg_mul_neg, neg_eq_iff_eq_neg, neg_sub]
    exact LinearMap.congr_fun hg _⟩, fun X => (k X).trans (congrArg ev (neg_neg _).symm)⟩
  refine ⟨fun E _ f o => ce.continuous_iff.2 (continuous_pi fun i => continuous_pi fun y => (o i y).congr fun g => congrFun (e i (f g)) y), μ,
    fun X => congrFun (u X), fun a X X' o => neg_injective (ei ?_), fun a => ce.tendsto_nhds_iff.2 (u _ ▸ t a)⟩
  rw [← u, o, mu (mu (s _) (u X)) (s _), neg_mul, mul_neg, mul_assoc]
omit h in
theorem a0_df {r : ℕ} {ρ : G →* Matrix (Fin r) (Fin r) ℂ_[p]} {D : G → Matrix (Fin r) (Fin r) ℂ_[p]} (t : ∀ k, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ • (ρ k ^ p ^ n - 1)) atTop (𝓝 (D k)))
    (S : Submodule ℂ_[p] _) (a) (h : ∀ k, ρ k * a * ρ k⁻¹ - a ∈ S) (k) : ⁅D k, a⁆ ∈ S := by
  have p0 : ∀ n, (p : ℂ_[p]) ^ n ≠ 0 := fun n => pow_ne_zero n (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have u := (((t k).mul_const a).sub ((t k).const_mul a)).mul (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_prime_padicComplex_lt_one₃ (p := p))).smul (t k⁻¹)).add_const 1)
  rw [zero_smul, zero_add, mul_one] at u
  refine S.closed_of_finiteDimensional.mem_of_tendsto u (.of_forall fun n => ?_)
  refine Set.mem_of_eq_of_mem ?_ (S.smul_mem ((p : ℂ_[p]) ^ n)⁻¹ (h (k ^ p ^ n)))
  rw [smul_inv_smul₀ (p0 n), sub_add_cancel, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc, ← map_pow, ← map_pow, inv_pow]
  simp [sub_mul, mul_sub, mul_assoc, ← map_mul, -map_pow]
omit h in
theorem exists_finiteIndex_derived_trivial_of_lie_solvable {M E : Type} [LieRing M] [LieAlgebra ℂ_[p] M] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {r : ℕ} {ρ : G →* Matrix (Fin r) (Fin r) ℂ_[p]} (μ : M →ₗ⁅ℂ_[p]⁆ Matrix (Fin r) (Fin r) ℂ_[p])
    {D : G → M} (t : ∀ k, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ • (ρ k ^ p ^ n - 1)) atTop (𝓝 (-μ (D k)))) (f : E →* G) (s : Function.Surjective f) (c : Continuous (ρ ∘ f)) {n} (d : derivedSeries ℂ_[p] M n ≤ μ.ker) :
    ∃ K ≤ G, ∃ d, K.relIndex G ≠ 0 ∧ ∀ k ∈ dr K d, ∃ m, ρ ⟨k, m⟩ = 1 := by
  let ν := Matrix.toLinAlgEquiv'.toAlgHom.toLieHom.comp μ
  have : IsSolvable ν.range := .mk (R := ℂ_[p]) (k := n) ((LieIdeal.derivedSeries_map_eq n ν.surjective_rangeRestrict).symm.trans (LieIdeal.map_eq_bot_iff.2 fun x m => Subtype.ext
    (show Matrix.toLinAlgEquiv' (μ x) = 0 by rw [show μ x = 0 from d m, map_zero])))
  let A : Subalgebra ℂ_[p] (Matrix (Fin r) (Fin r) ℂ_[p]) := ⟨⟨⟨⟨{u | ∀ N : LieSubmodule ℂ_[p] ν.range (Fin r → ℂ_[p]), ∀ v ∈ N, u.mulVec v ∈ N}, fun a b N v m => by rw [← Matrix.mulVec_mulVec]; exact a N _ (b N v m)⟩, by simp⟩,
    fun a b N v m => by rw [Matrix.add_mulVec]; exact add_mem (a N v m) (b N v m), by simp⟩, fun a N v m => by simpa [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec] using N.toSubmodule.smul_mem a m⟩
  let K : Subgroup G := ⟨⟨⟨{k | ρ k ∈ A ∧ ρ k⁻¹ ∈ A}, fun a b => by rw [Set.mem_ofPred_eq, mul_inv_rev, map_mul, map_mul]; exact ⟨mul_mem a.1 b.1, mul_mem b.2 a.2⟩⟩, by simp⟩, fun a => ⟨a.2, by simpa using a.1⟩⟩
  have e : ∀ᶠ g in 𝓝 (1 : E), ρ (f g) ∈ A := ((c.tendsto' 1 1 (by simp)).eventually (eventually_mem_of_matrix_log_mem A (Nat.cast_ne_zero.2 hp.out.ne_zero) norm_prime_padicComplex_lt_one₃)).mono fun g o =>
    o _ (neg_mem fun N v m => N.lie_mem (x := ⟨_, D (f g), rfl⟩) m) (t _)
  have := (K.comap f).quotient_finite_of_isOpen (Subgroup.isOpen_of_mem_nhds _ ((e.and ((continuous_inv.tendsto' 1 1 inv_one).eventually e)).mono fun g o => ⟨o.1, map_inv f g ▸ o.2⟩))
  obtain ⟨d, hd⟩ := a0_tri (L := ν.range) ((Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp ρ).comp (Subgroup.inclusion (Subgroup.map_subtype_le K))) fun ⟨_, k, m, rfl⟩ => m.1
  refine ⟨_, Subgroup.map_subtype_le K, d, ?_, fun _ ⟨k, m, o⟩ => o ▸ ⟨_, Matrix.toLinAlgEquiv'.injective ((hd k m).trans (map_one _).symm)⟩⟩
  rw [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective G.subtype_injective, ← K.index_comap_of_surjective s]
  exact Subgroup.index_ne_zero_of_finite
omit h [Group Q] in
theorem lie_apply_coe_eq_bracket {X Y : Module.End ℂ_[p] W} {A B} (a : ∀ φ, (X φ).1 = A φ.1) (b : ∀ φ, (Y φ).1 = B φ.1) (φ : W) : (⁅X, Y⁆ φ).1 = br A B φ.1 := by
  rw [br, ← b, ← a, ← a, ← b]; rfl
omit h in
theorem a0_fd {C V : Type} [Field C] [AddCommGroup V] [Module C V] [FiniteDimensional C V] (S : LieSubalgebra C (Module.End C V)) : FiniteDimensional C S := inferInstance
end ProPGrothendieck.VirtuallySolubleAction
