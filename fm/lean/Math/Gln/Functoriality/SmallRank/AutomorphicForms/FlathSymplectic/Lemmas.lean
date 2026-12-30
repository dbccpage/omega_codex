import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.AbstractFlath
import Gln.Functoriality.SmallRank.RepresentationTheory.Admissibility.Main
section
open MeasureTheory Filter Topology
open scoped InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer
open ContinuousLinearMap (adjoint)
namespace GlobalFlathSymplectic
variable {H G G1 G2 : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [Group G1]
  [TopologicalSpace G1] [Group G2] [TopologicalSpace G2] [IsTopologicalGroup G2] {j1 : G1 →* H} {j2 : G2 →* H}
def IsKFiniteVector₂ (π : UnitaryContinuousRep H) (K : Set H) (x : π.E) : Prop := FiniteDimensional ℂ (Submodule.span ℂ ((fun k => π.ρ k x) '' K))
theorem IsKFiniteVector₂.mono {π : UnitaryContinuousRep H} {K K' : Set H} {x} (h : IsKFiniteVector₂ π K x) (s : K' ⊆ K) : IsKFiniteVector₂ π K' x :=
  have : FiniteDimensional ℂ _ := h
  Submodule.finiteDimensional_of_le (Submodule.span_mono (Set.image_mono s))
theorem IsKFiniteVector₂.map {π : UnitaryContinuousRep H} {π' : UnitaryContinuousRep G} {K : Set H} {K' : Set G} {x} (h : IsKFiniteVector₂ π K x) (T : π.E →ₗ[ℂ] π'.E)
    (e : ∀ k' ∈ K', ∃ k ∈ K, π'.ρ k' (T x) = T (π.ρ k x)) : IsKFiniteVector₂ π' K' (T x) := by
  have : FiniteDimensional ℂ _ := h
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => π.ρ k x) '' K)).map T)
    (Submodule.span_le.2 ?_)
  rintro _ ⟨k', hk, rfl⟩
  obtain ⟨k, hk, e⟩ := e k' hk
  exact ⟨_, Submodule.subset_span ⟨k, hk, rfl⟩, e.symm⟩
theorem norm_cont {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (f : G → V →L[ℂ] E) (h : ∀ y, Continuous fun k => f k y) :
    Continuous fun k => ‖f k‖ := (continuous_clm_apply.2 h).norm
theorem nss (lg : HasCompactOpenSubgroupBasis G) (π : UnitaryContinuousRep G) {K : Set G} (hK : K ∈ 𝓝 1) {x} (h : IsKFiniteVector₂ π K x) : ∀ᶠ k in 𝓝 1, π.ρ k x = x := by
  set V := Submodule.span ℂ ((fun k => π.ρ k x) '' K)
  have : FiniteDimensional ℂ V := h
  have n : ∀ᶠ k in 𝓝 (1 : G), ‖(π.L k - 1) ∘L V.subtypeL‖ ≤ 1 / 2 := by
    have c' : Continuous fun k => ‖(π.L k - 1) ∘L V.subtypeL‖ := 
      norm_cont _ fun y => (π.cont y.1).sub continuous_const
    refine (c'.tendsto' 1 0 ?_).eventually_le_const one_half_pos
    have : (π.L 1 - 1) ∘L V.subtypeL = 0 := ContinuousLinearMap.ext fun y => sub_eq_zero.2 (π.one y.1)
    simp only [this]; exact ContinuousLinearMap.opNorm_zero
  obtain ⟨J, Jo, -, hJ⟩ := lg _ (inter_mem hK n)
  filter_upwards [Jo.mem_nhds J.one_mem] with k hk
  have w : π.ρ k x - x ∈ V := sub_mem (Submodule.subset_span ⟨k, (hJ hk).1, rfl⟩)
    (Submodule.subset_span ⟨1, mem_of_mem_nhds hK, π.one x⟩)
  have b : ∀ N : ℕ, ‖π.ρ (k ^ N) x - x - (N : ℂ) • (π.ρ k x - x)‖ ≤ N * (1 / 2 * ‖π.ρ k x - x‖) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      have := ((π.L (k ^ N) - 1) ∘L V.subtypeL).le_of_opNorm_le (hJ (J.pow_mem hk N)).2 ⟨_, w⟩
      have e : π.ρ (k ^ (N + 1)) x - x - ((N + 1 : ℕ) : ℂ) • (π.ρ k x - x) =
          (π.ρ (k ^ N) x - x - (N : ℂ) • (π.ρ k x - x)) + (π.ρ (k ^ N) (π.ρ k x - x) - (π.ρ k x - x)) := by
        rw [pow_succ, π.mul, map_sub]; push_cast; module
      rw [e]; push_cast
      exact (norm_add_le _ _).trans ((add_le_add ih this).trans_eq (by simp only [Submodule.coe_norm]; ring))
  by_contra z
  have p := norm_pos_iff.2 (sub_ne_zero.2 z)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * ‖x‖ / ‖π.ρ k x - x‖)
  rw [div_lt_iff₀ p] at hN
  have h1 := norm_sub_norm_le ((N : ℂ) • (π.ρ k x - x)) (π.ρ (k ^ N) x - x)
  have h2 := norm_sub_le (π.ρ (k ^ N) x) x
  rw [norm_smul, Complex.norm_natCast, norm_sub_rev (_ • _)] at h1
  rw [LinearIsometryEquiv.norm_map] at h2
  linarith [b N]
theorem LGrp.prod {G' : Type} [Group G'] [TopologicalSpace G'] (h : HasCompactOpenSubgroupBasis G) (h' : HasCompactOpenSubgroupBasis G') : HasCompactOpenSubgroupBasis (G × G') :=
  fun U hU => by
    obtain ⟨A, hA, B, hB, s⟩ := mem_nhds_prod_iff.1 hU
    obtain ⟨J, a, b, c⟩ := h A hA
    obtain ⟨J', a', b', c'⟩ := h' B hB
    exact ⟨J.prod J', a.prod a', b.prod b', fun x hx => s ⟨c hx.1, c' hx.2⟩⟩
theorem LGrp.pi {I : Type} [Finite I] {G : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (h : ∀ i, HasCompactOpenSubgroupBasis (G i)) : HasCompactOpenSubgroupBasis (∀ i, G i) := fun U hU => by
  rw [nhds_pi, mem_pi] at hU
  obtain ⟨S, -, t, ht, s⟩ := hU
  choose J a b c using fun i => h i _ (ht i)
  exact ⟨Subgroup.pi Set.univ J, isOpen_set_pi Set.finite_univ fun i _ => a i, isCompact_univ_pi b,
    fun x hx => s fun i _ => c i (hx i trivial)⟩
theorem hom_co {A : URep G} {E : URep H} {ι : G →* H} (h : BoundedIntertwiners A (ur E) ι ≠ ⊥) (a : A.E) :
    ∃ x : E.E, ∀ g, E.co x x (ι g) = A.co a a g := by
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨c, -, hc⟩ := hom_inner hT hT
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 T0
  have u0 : u ≠ 0 := fun e => hu (by simp [e])
  have e := hc u u
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
  have p : (‖T u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hu
  refine ⟨((‖u‖ / ‖T u‖ : ℝ) : ℂ) • T a, fun g => ?_⟩
  simp only [URep.co, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [← hT g, hc]
  simp only [Complex.coe_algebraMap] at e
  push_cast; field_simp
  rw [e]; ring
theorem unitaryEquiv_of_forall_factor_hom_ne_bot {I : Type} [Fintype I] [DecidableEq I] {G : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (p : (∀ i, G i) →* H) (hp : Function.Surjective p) (A : ∀ i, URep (G i)) (E E' : URep H)
    (h : ∀ i, BoundedIntertwiners (A i) (ur E) (p.comp (MonoidHom.mulSingle G i)) ≠ ⊥)
    (h' : ∀ i, BoundedIntertwiners (A i) (ur E') (p.comp (MonoidHom.mulSingle G i)) ≠ ⊥) : UEq E E' := by
  choose a ha using fun i => @exists_ne _ (A i).nontriv 0
  exact (productGroupComponentsProperty_holds I G H p hp A a ha).2 E E' (fun i => hom_co (h i) _) fun i => hom_co (h' i) _
theorem hom_down (f : Gen2 j1 j2) {π : URep H} {E : URep G1} (h0 : JSp E (ur π) j1 j2 ≠ ⊥) {A : URep G} {ι : G →* G1}
    (h : BoundedIntertwiners A (ur π) (j1.comp ι) ≠ ⊥) : BoundedIntertwiners A (ur E) ι ≠ ⊥ := fun z => h (eq_bot_iff.2 fun T hT => by
  refine ContinuousLinearMap.ext fun u => totalW f (E := E) (W := ⊤) ?_ (fun _ _ _ => trivial) fun j _ y => ?_
  · have := Submodule.nontrivial_iff_ne_bot.2 h0; exact top_ne_bot
  have : adjoint j.1 ∘L T ∈ BoundedIntertwiners A (ur E) ι := fun g u => (congrArg _ (hT g u)).trans (adj_tw j.1 _ _ (j.2.1 _) _)
  rw [← ContinuousLinearMap.adjoint_inner_right, show adjoint j.1 (T u) = 0 from DFunLike.congr_fun (z.le this) u,
    inner_zero_right])
theorem hom_ne_bot_of_unitaryEquiv {E E' : URep G1} (e : UEq E E') {π : UnitaryContinuousRep H} (h : BoundedIntertwiners E' π j1 ≠ ⊥) : BoundedIntertwiners E π j1 ≠ ⊥ := by
  obtain ⟨e, he⟩ := e
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 h
  refine (Submodule.ne_bot_iff _).2 ⟨T ∘L e.toContinuousLinearEquiv.toContinuousLinearMap,
    fun g u => (congrArg T (he g u)).trans (hT g _), fun z => T0 (ContinuousLinearMap.ext fun u => ?_)⟩
  obtain ⟨u, rfl⟩ := e.surjective u
  exact DFunLike.congr_fun z u
theorem hom_gns (A : URep G) (π : UnitaryContinuousRep H) (j : G →* H) {a : A.E} {x : π.E} (ha : a ≠ 0)
    (h : ∀ g, ⟪x, π.ρ (j g) x⟫_ℂ = A.co a a g) : BoundedIntertwiners A π j ≠ ⊥ := by
  obtain ⟨T, -, hT⟩ := gns A π j a x ha h
  exact (Submodule.ne_bot_iff _).2 ⟨T.toContinuousLinearMap, hT, fun z =>
    ha (T.injective ((DFunLike.congr_fun z a).trans (map_zero _).symm))⟩
theorem hom_ne_bot_of_multiplicitySpace_ne_bot {E : URep G1} {π : UnitaryContinuousRep H} (h : JSp E π j1 j2 ≠ ⊥) : BoundedIntertwiners E π j1 ≠ ⊥ :=
  fun z => h (eq_bot_iff.2 fun T hT => z.le hT.1)
theorem good {f : Gen2 j1 j2} (lg : HasCompactOpenSubgroupBasis G2) {π : UnitaryContinuousRep H} {E : URep G1} {ip} (P : FlathSmoothTensorDecomposition f π E ip)
    (X : Submodule ℂ π.E) (hX : ∀ h, ∀ x ∈ X, π.ρ (j2 h) x ∈ X) {x} (hx : x ∈ X) (sm : x ∈ OpenFixedVectors π j2) :
    ∃ (m : ℕ) (e : Fin m → JSp E π j1 j2), IsOrthonormalForForm ip e ∧ ∑ a, (e a).1 (adjoint (e a).1 x) = x ∧
      ∀ a, ∀ j : JSp E π j1 j2, j.1 (adjoint (e a).1 x) ∈ X := by
  classical
  obtain ⟨J, Jo, -, hJ⟩ := lg _ sm
  obtain ⟨m, e, on, -, -, h⟩ := P.basis J Jo
  refine ⟨m, e, on, h x hJ, fun b j => ?_⟩
  obtain ⟨c, hc⟩ := P.dens ((ip (e b)).smulRight j) (Finset.univ.image e)
  have : j.1 (adjoint (e b).1 x) = c.sum fun h z => z • π.ρ (j2 h) x := by
    conv_rhs => rw [← h x hJ]
    simp only [map_sum, Finset.smul_sum, Finsupp.sum]
    rw [Finset.sum_comm]
    have := fun a => hc (e a) (Finset.mem_image_of_mem e (Finset.mem_univ a)) (adjoint (e a).1 x)
    simp only [Finsupp.sum] at this
    simp only [this, LinearMap.smulRight_apply, on b, Submodule.coe_smul, smul_apply]
    simp
  rw [this]
  exact Submodule.sum_mem _ fun h _ => X.smul_mem _ (hX h x hx)
theorem fix_abs [IsTopologicalGroup H] [MeasurableSpace H] [OpensMeasurableSpace H] {μ : Measure H}
    [IsFiniteMeasureOnCompacts μ] (f : Fl j1 j2) (π : URep H) (hc : CompactApproximateIdentity (ur π) μ) {K : Subgroup G1} {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {ent : G1 → X} (ec : Continuous ent) (hF : Fix G1 K ent)
    [MeasurableSpace G1] [BorelSpace G1] (ν : Measure G1) [hν : ν.IsHaarMeasure] {x : π.E}
    (hK : IsKFiniteVector₂ (ur π) (j1 '' K) x) (sm : x ∈ OpenFixedVectors (ur π) j2) : ∃ a : X → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a ∧
      HasCompactSupport (fun g => a (ent g)) ∧ ∫ g, a (ent g) • π.ρ (j1 g) x ∂ν = x := by
  obtain ⟨⟨E, hE⟩, h⟩ := unitaryFlathProperty_holds G1 G2 j1 j2 f π μ hc
  obtain ⟨ip, P⟩ := h E (hom_ne_bot_of_multiplicitySpace_ne_bot hE)
  obtain ⟨m, e, -, s, -⟩ := good f.lg P ⊤ (fun _ _ _ => trivial) trivial sm
  obtain ⟨α, a, a1, a2, a3, -, -, a4⟩ := hF ν hν E (Fin m) (fun i => adjoint (e i).1 x) (fun i =>
    hK.map (π' := ur E) (adjoint (e i).1).toLinearMap fun k hk =>
      ⟨_, ⟨k, hk, rfl⟩, (adj_tw _ _ _ ((e i).2.1 k) _).symm⟩) _ univ_mem
  obtain rfl : α = fun g => a (ent g) := funext a2
  have it : ∀ u, Integrable (fun g => a (ent g) • E.ρ g u) ν := fun u =>
    ((a1.continuous.comp ec).smul (E.cont u)).integrable_of_hasCompactSupport a3.smul_right
  refine ⟨a, a1, a3, ?_⟩
  conv_rhs => rw [← s]
  conv_lhs => rw [← s]
  simp only [map_sum, Finset.smul_sum]
  have k : ∀ i g, a (ent g) • π.ρ (j1 g) ((e i).1 (adjoint (e i).1 x)) =
      (e i).1 (a (ent g) • E.ρ g (adjoint (e i).1 x)) := fun i g => by rw [map_smul, (e i).2.1]
  simp only [k]
  rw [integral_finsetSum _ fun i _ => (e i).1.integrable_comp (it _)]
  exact Finset.sum_congr rfl fun i _ => by rw [(e i).1.integral_comp_comm (it _), a4]
end GlobalFlathSymplectic
end LocalHarmonicAnalysis
end
end
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RestrictedProductFlath
open SymplecticTransfer AdelicSymplecticBasics
open EisensteinContinuation.N ContinuousLinearMap
section alg
variable {G A B : Type} [Group G] [TopologicalSpace G] [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {π : Representation ℂ G A} {π' : Representation ℂ G B}
theorem admissible_of_rIso (h : AreIsomorphicRepresentations π π') (a : Admis π') : Admis π := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun x => by simpa only [← he, e.injective.eq_iff] using a.1 (e x), fun J hJ => ?_⟩
  obtain ⟨W, w1, w2⟩ := a.2 J hJ
  exact ⟨W.map e.symm.toLinearMap, inferInstance, fun x hx => ⟨e x, w2 _ fun j hj => by rw [← he, hx j hj], by simp⟩⟩
theorem unitz_of_rIso (h : AreIsomorphicRepresentations π π') (a : IsUnitarizableSmooth π') : IsUnitarizableSmooth π := by
  obtain ⟨e, he⟩ := h
  obtain ⟨ip, h1, h2, h3⟩ := a
  exact ⟨(ip.comp e.toLinearMap).compl₂ e.toLinearMap, fun x hx => h1 _ (by simpa using hx), fun x y => h2 _ _,
    fun g x y => by simp [he, h3]⟩
end alg
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 𝒩' : Set (Subgroup H)} {σ σ' : Submodule ℂ (H → ℂ)}
  {G1 G2 : Type} [Group G1] [TopologicalSpace G1] [Group G2] [TopologicalSpace G2] [IsTopologicalGroup G2]
  {j1 : G1 →* H} {j2 : G2 →* H} (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ)
theorem mem_smoothVectors_iff_eventually_translate_eq (φ : σ) : jH hσ φ ∈ OpenFixedVectors (lTwoClosureRep hσ hD) j2 ↔ ∀ᶠ h in 𝓝 (1 : G2), rt (j2 h) φ.1 = φ.1 :=
  eventually_congr (.of_forall fun h => by
    show π0 hσ _ _ = _ ↔ _
    rw [π0_j hσ hD, (hilbertEmbedding_injective hσ hD).eq_iff, Subtype.ext_iff]; rfl)
theorem core {f : Gen2 j1 j2} (lg : HasCompactOpenSubgroupBasis G2) {E : URep G1} {ip} (P : FlathSmoothTensorDecomposition f (lTwoClosureRep hσ hD) E ip) (φ : σ)
    (sm : ∀ᶠ h in 𝓝 (1 : G2), rt (j2 h) φ.1 = φ.1) : ∃ (m : ℕ) (e : Fin m → JSp E (lTwoClosureRep hσ hD) j1 j2)
    (ι : Fin m → JSp E (lTwoClosureRep hσ hD) j1 j2 →ₗ[ℂ] (H → ℂ)), ∑ a, ι a (e a) = φ.1 ∧ ∀ a j, ι a j ∈ σ ∧
      ι a j ∈ Submodule.span ℂ (Set.range fun h => rt (j2 h) φ.1) ∧ ∀ h, ι a (UnitaryMultiplicityRepresentation f E _ h j) = rt (j2 h) (ι a j) := by
  set S := Submodule.span ℂ (Set.range fun h => rt (j2 h) φ.1)
  have i := hilbertEmbedding_injective hσ hD
  obtain ⟨m, e, -, h1, h2⟩ := GlobalFlathSymplectic.good lg P ((S.comap σ.subtype).map (jH hσ)) (by
    rintro h _ ⟨ψ, hψ, rfl⟩
    refine ⟨rtL hσ (j2 h) ψ, ?_, (π0_j hσ hD _ _).symm⟩
    show rt (j2 h) ψ.1 ∈ S
    refine Submodule.span_induction (p := fun x _ => rt (j2 h) x ∈ S) ?_ (zero_mem _) (fun _ _ _ _ => add_mem)
      (fun c _ _ => S.smul_mem c) hψ
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨h * k, funext fun x => by simp [rt, mul_assoc]⟩)
    ⟨φ, Submodule.subset_span ⟨1, funext fun x => by simp [rt]⟩, rfl⟩ ((mem_smoothVectors_iff_eventually_translate_eq hσ hD φ).2 sm)
  choose ι k1 k2 using h2
  let L : Fin m → JSp E (lTwoClosureRep hσ hD) j1 j2 →ₗ[ℂ] σ := fun a =>
    { toFun := ι a
      map_add' := fun x y => i (by rw [map_add, k2, k2, k2]; rfl)
      map_smul' := fun c x => i (by rw [RingHom.id_apply, map_smul, k2, k2]; rfl) }
  refine ⟨m, e, fun a => σ.subtype ∘ₗ L a, ?_, fun a j => ⟨(ι a j).2, k1 a j, fun h => ?_⟩⟩
  · have : ∑ a, ι a (e a) = φ := i (by rw [map_sum, ← h1]; exact Finset.sum_congr rfl fun a _ => k2 _ _)
    rw [← this, Submodule.coe_sum]; rfl
  · exact congrArg Subtype.val (i (a₂ := rtL hσ (j2 h) (ι a j)) (by
      rw [← π0_j hσ hD, k2]; exact (k2 a _).trans rfl))
include hσ hD in
theorem exists_smooth [SecondCountableTopology G2] (c2 : Continuous j2) (lg : HasCompactOpenSubgroupBasis G2) (h0 : σ ≠ ⊥) :
    ∃ φ : σ, φ ≠ 0 ∧ ∀ᶠ h in 𝓝 (1 : G2), rt (j2 h) φ.1 = φ.1 := by
  obtain ⟨φ, hφ, ne⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨g, hg⟩ := Function.ne_iff.1 ne
  have p : 0 < ‖φ g‖ := norm_pos_iff.2 hg
  have c : Continuous fun k => φ (g * j2 k) := (hσ.1 hφ).1.comp (by fun_prop)
  obtain ⟨J, Jo, Jc, hJ⟩ := lg {k | ‖φ (g * j2 k) - φ g‖ ≤ ‖φ g‖ / 2}
    (((c.sub continuous_const).norm.tendsto' 1 0 (by simp)).eventually_le_const (by positivity))
  have : CompactSpace J := isCompact_iff_compactSpace.1 Jc
  let _ : MeasurableSpace J := borel _
  have : BorelSpace J := ⟨rfl⟩
  let ν : Measure J := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts J))⟩
  obtain ⟨h, -⟩ := integral_smul_rep_jH_eq_jH_conv hσ hD ν (j := fun k : J => j2 k) (α := fun _ => 1) (c2.comp continuous_subtype_val)
    continuous_const (HasCompactSupport.of_compactSpace _) ⟨φ, hφ⟩
  refine ⟨⟨_, h⟩, fun e => ?_, ?_⟩
  · have e1 : ∫ k : J, φ (g * j2 k) ∂ν = 0 := by simpa [WhittakerL2Bounds.conv] using congrFun (congrArg Subtype.val e) g
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun k : J => φ (g * j2 k) - φ g) (C := ‖φ g‖ / 2)
      (.of_forall fun k => hJ k.2)
    rw [integral_sub (f := fun k : J => φ (g * j2 k)) ((c.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _), e1] at this
    simp at this; linarith
  · filter_upwards [Jo.mem_nhds J.one_mem] with k hk
    funext x
    simpa [rt, WhittakerL2Bounds.conv, mul_assoc] using integral_mul_left_eq_self (μ := ν) (fun y : J => φ (x * j2 y)) ⟨k, hk⟩
theorem exists_inc (hσ' : ClosedInv Γ 𝒩' μ D σ') (le : σ ≤ σ') : ∃ T : HS hσ →ₗᵢ[ℂ] HS hσ',
    (∀ x, (T x).1 = x.1) ∧ (∀ φ, T (jH hσ φ) = jH hσ' ⟨φ.1, le φ.2⟩) ∧
    ∀ g x, T ((lTwoClosureRep hσ hD).ρ g x) = (lTwoClosureRep hσ' hD).ρ g (T x) := by
  have l : (LinearMap.range (closedInvariantToLp hσ)).topologicalClosure ≤ (LinearMap.range (closedInvariantToLp hσ')).topologicalClosure :=
    Submodule.topologicalClosure_mono (by rintro _ ⟨φ, rfl⟩; exact ⟨⟨φ.1, le φ.2⟩, rfl⟩)
  let T : HS hσ →ₗᵢ[ℂ] HS hσ' := ⟨Submodule.inclusion l, fun _ => rfl⟩
  have e : ∀ φ, T (jH hσ φ) = jH hσ' ⟨φ.1, le φ.2⟩ := fun _ => rfl
  refine ⟨T, fun _ => rfl, e, fun g x => (denseRange_jH hσ).induction_on x (isClosed_eq (T.continuous.comp (π0 hσ g).continuous)
    ((π0 hσ' g).continuous.comp T.continuous)) fun φ => ?_⟩
  show T (π0 hσ g _) = π0 hσ' g _
  rw [π0_j hσ hD, e, e, π0_j hσ' hD]; rfl
omit [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
theorem exists_inner_multiplicitySpace_ne_zero {f : Gen2 j1 j2} {π : URep H} {E : URep G1} {ip} (P : FlathSmoothTensorDecomposition f (ur π) E ip) {x : π.E} (hx : x ≠ 0) :
    ∃ (j : JSp E (ur π) j1 j2) (u : E.E), ⟪j.1 u, x⟫_ℂ ≠ 0 := by
  by_contra! e
  have := P.irr.1
  exact hx (totalW f (E := E) (W := ⊤) top_ne_bot (fun _ _ _ => trivial) fun j _ y => e j y)
theorem exists_flathSmoothTensorDecomposition (f : Fl j1 j2) (π : URep H) [IsFiniteMeasureOnCompacts μ] (h : CompactApproximateIdentity (ur π) μ) :
    ∃ E ip, FlathSmoothTensorDecomposition f.toGen2 (ur π) E ip := by
  obtain ⟨⟨E, hE⟩, h⟩ := unitaryFlathProperty_holds _ _ _ _ f π μ h
  exact ⟨E, h E (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE)⟩
theorem fin1 {f : Gen2 j1 j2} {π : URep H} {E : URep G1} {ip} (P : FlathSmoothTensorDecomposition f (ur π) E ip) {Y : Type} [AddCommGroup Y]
    [Module ℂ Y] {τ : Representation ℂ G2 Y} (i : AreIsomorphicRepresentations τ (UnitaryMultiplicityRepresentation f E (ur π))) {x : π.E} (hx : x ≠ 0)
    (sm : x ∈ OpenFixedVectors (ur π) j2) : ∃ q : π.E →ₗ[ℂ] Y, q x ≠ 0 ∧ ∀ x' ∈ OpenFixedVectors (ur π) j2, ∀ l,
      q (π.ρ (j2 l) x') = τ l (q x') := by
  obtain ⟨e, he⟩ := i
  obtain ⟨j, u, hj⟩ := exists_inner_multiplicitySpace_ne_zero P hx
  obtain ⟨κ, k1, k2⟩ := P.contr u
  obtain ⟨q, hq⟩ := LinearMap.exists_extend (e.symm.toLinearMap ∘ₗ κ)
  have hq' : ∀ x : OpenFixedVectors (ur π) j2, q x.1 = e.symm (κ x) := LinearMap.congr_fun hq
  refine ⟨q, fun z => hj ?_, fun x' s' l => ?_⟩
  · rw [hq' ⟨x, sm⟩, map_eq_zero_iff _ e.symm.injective] at z
    rw [← k1 j ⟨x, sm⟩, z, map_zero]
  · rw [hq' ⟨x', s'⟩]
    refine (hq' (SmoothVectorRep _ _ l ⟨x', s'⟩)).trans (e.injective ?_)
    rw [k2, he, e.apply_symm_apply, e.apply_symm_apply]
include hD in
theorem exists_equivariant_projection_lTwoClosure : ∃ pr : (H → ℂ) →ₗ[ℂ] HS hσ, ∀ f ∈ C2 Γ 𝒩 μ D, (∀ y, pr (rt y f) = π0 hσ y (pr f)) ∧
    (pr f = 0 → ∀ ψ ∈ σ, ∫ g in D, f g * starRingEnd ℂ (ψ g) ∂μ = 0) := by
  have ha := cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD
  obtain ⟨T, -, t1, t2⟩ := exists_inc hσ hD ha hσ.1
  obtain ⟨pr, hp⟩ := LinearMap.exists_extend ((adjoint T.toContinuousLinearMap).toLinearMap ∘ₗ jH ha)
  have hp' : ∀ f : C2S Γ μ D 𝒩, pr f.1 = adjoint T.toContinuousLinearMap (jH ha f) := LinearMap.congr_fun hp
  refine ⟨pr, fun f hf => ⟨fun y => ?_, fun z ψ hψ => ?_⟩⟩
  · rw [hp' ⟨f, hf⟩]
    refine Eq.trans ?_ (adj_tw T.toContinuousLinearMap ((lTwoClosureRep hσ hD).ρ y) ((lTwoClosureRep ha hD).ρ y) (t2 y) _)
    exact (hp' (rtL ha y ⟨f, _⟩)).trans (congrArg _ (π0_j ha hD y _).symm)
  · have := congrArg (inner ℂ (jH hσ ⟨ψ, hψ⟩)) ((hp' ⟨f, hf⟩).symm.trans z)
    rw [adjoint_inner_right, inner_zero_right, inner_hilbertEmbedding] at this
    rw [← this]
    refine integral_congr_ae ?_
    filter_upwards [jH_ae_eq_restrict ha ⟨ψ, hσ.1 hψ⟩] with y hy
    rw [LinearIsometry.coe_toContinuousLinearMap, t1, hy]
end LocalHarmonicAnalysis.RestrictedProductFlath
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open SymplecticTransfer
open GlobalFlathSymplectic
open ContinuousLinearMap (adjoint)
variable {A B C H : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [Group H] [TopologicalSpace H]
  {jI : A →* H} {jF : B × C →* H} {jR : A × B →* H} {jf : C →* H}
  {E : URep (A × B)} {E1 : URep A} {π π' : UnitaryContinuousRep H}
structure CompatibleProductEmbeddings (jI : A →* H) (jF : B × C →* H) (jR : A × B →* H) (jf : C →* H) : Prop where
  e1 : ∀ g, jI g = jR (g, 1)
  e2 : ∀ k, jF k = jR (1, k.1) * jf k.2
abbrev ProductIntertwinerSpace (E1 : URep A) (E : URep (A × B)) := JSp E1 (ur E) (MonoidHom.inl A B) (MonoidHom.inr A B)
variable (c : CompatibleProductEmbeddings jI jF jR jf)
def cmp' (j : JSp E π jR jf) (κ : ProductIntertwinerSpace E1 E) : JSp E1 π jI jF :=
  ⟨j.1.comp κ.1, fun g u => (congrArg j.1 (κ.2.1 g u)).trans ((j.2.1 _ _).trans (by rw [c.e1]; rfl)),
    (κ.2.2.prod_nhds j.2.2).mono fun k hk u => by
      rw [c.e2, π.mul]
      exact (congrArg _ (hk.2 _)).trans ((j.2.1 _ _).symm.trans (congrArg j.1 (hk.1 u)))⟩
def lam (W : π.E →ₗ[ℂ] ℂ) (j : JSp E π jR jf) (g : A) (x : E1.E) : ProductIntertwinerSpace E1 E →ₗ[ℂ] ℂ where
  toFun κ := W (π.ρ (jR (g, 1)) (j.1 (κ.1 x)))
  map_add' a b := by simp
  map_smul' c a := by simp
theorem lam_rep (f : Gen2 (MonoidHom.inl A B) (MonoidHom.inr A B)) (W : π.E →ₗ[ℂ] ℂ) (j : JSp E π jR jf) (g s)
    (x : E1.E) (κ) : lam W j g x (UnitaryMultiplicityRepresentation f E1 (ur E) s κ) = W (π.ρ (jR (g, s)) (j.1 (κ.1 x))) := by
  refine congrArg _ ((congrArg _ (j.2.1 (1, s) _)).trans ((π.mul _ _ _).symm.trans ?_))
  rw [← map_mul]; simp
variable (jI jF jR) (KX : Set E1.E) (NS : Set B) (χ : B → ℂ)
def IsLeftUnipotentEquivariant (W : π.E →ₗ[ℂ] ℂ) : Prop := ∀ (ι : JSp E1 π jI jF), ∀ x ∈ KX, ∀ g, ∀ s ∈ NS,
  W (π.ρ (jR (1, s)) (π.ρ g (ι.1 x))) = χ s * W (π.ρ g (ι.1 x))
def HasProportionalFunctionals (W : π.E →ₗ[ℂ] ℂ) (W' : π'.E →ₗ[ℂ] ℂ) : Prop := ∀ (ι : JSp E1 π jI jF)
  (ι' : JSp E1 π' jI jF), ∀ x0 ∈ KX, ∀ g0, W (π.ρ (jI g0) (ι.1 x0)) ≠ 0 → ∃ c : ℂ, ∀ x ∈ KX,
    ∀ g, W' (π'.ρ (jI g) (ι'.1 x)) = c * W (π.ρ (jI g) (ι.1 x))
def HasUniqueEquivariantFunctional {Y : Type} [AddCommGroup Y] [Module ℂ Y] (τ : Representation ℂ B Y) : Prop := ∀ Λ Λ' : Y →ₗ[ℂ] ℂ,
  (∀ s ∈ NS, ∀ y, Λ (τ s y) = χ s * Λ y) → (∀ s ∈ NS, ∀ y, Λ' (τ s y) = χ s * Λ' y) → ∀ y, Λ y ≠ 0 →
  ∃ d : ℂ, ∀ y, Λ' y = d * Λ y
def IsSumOfIntertwinerImages (u : E.E) : Prop := ∃ (N : ℕ) (κ : Fin N → ProductIntertwinerSpace E1 E) (x : Fin N → E1.E), (∀ a, x a ∈ KX) ∧ ∑ a, (κ a).1 (x a) = u
variable {jI jF jR KX NS χ}
include c in
theorem exists_proportional_on_sumOfIntertwinerImages {f : Gen2 (MonoidHom.inl A B) (MonoidHom.inr A B)} {W : π.E →ₗ[ℂ] ℂ} {W' : π'.E →ₗ[ℂ] ℂ}
    (l1 : IsLeftUnipotentEquivariant jI jF jR KX NS χ W) (l2 : IsLeftUnipotentEquivariant jI jF jR KX NS χ W') (p1 : HasProportionalFunctionals jI jF KX W W)
    (p2 : HasProportionalFunctionals jI jF KX W W') (hl : HasUniqueEquivariantFunctional NS χ (UnitaryMultiplicityRepresentation f E1 (ur E))) (j : JSp E π jR jf) {u0 g0} (k0 : IsSumOfIntertwinerImages KX u0)
    (n0 : W (π.ρ (jR g0) (j.1 u0)) ≠ 0) (j' : JSp E π' jR jf) :
    ∃ d : ℂ, ∀ u, IsSumOfIntertwinerImages KX u → ∀ g, W' (π'.ρ (jR g) (j'.1 u)) = d * W (π.ρ (jR g) (j.1 u)) := by
  have dec : ∀ {π : UnitaryContinuousRep H} (W : π.E →ₗ[ℂ] ℂ) (j : JSp E π jR jf) {N} (κ : Fin N → ProductIntertwinerSpace E1 E)
      (x : Fin N → E1.E) (g : A × B), W (π.ρ (jR g) (j.1 (∑ a, (κ a).1 (x a)))) =
      ∑ a, lam W j g.1 (x a) (UnitaryMultiplicityRepresentation f E1 (ur E) g.2 (κ a)) := fun W j N κ x g => by
    simp only [map_sum]
    exact Finset.sum_congr rfl fun a _ => (lam_rep f W j g.1 g.2 (x a) (κ a)).symm
  have wh : ∀ {π : UnitaryContinuousRep H} {W : π.E →ₗ[ℂ] ℂ}, IsLeftUnipotentEquivariant jI jF jR KX NS χ W → ∀ (j : JSp E π jR jf) g, ∀ x ∈ KX, ∀ s ∈ NS, ∀ κ,
      lam W j g x (UnitaryMultiplicityRepresentation f E1 (ur E) s κ) = χ s * lam W j g x κ := fun {π W} l j g x hx s hs κ => by
    rw [lam_rep, show jR (g, s) = jR (1, s) * jR (g, 1) by rw [← map_mul]; simp, π.mul]
    exact l (cmp' c j κ) x hx _ s hs
  have pr : ∀ {π' : UnitaryContinuousRep H} {W' : π'.E →ₗ[ℂ] ℂ}, HasProportionalFunctionals jI jF KX W W' → ∀ (j' : JSp E π' jR jf) {g0}, ∀ x0 ∈ KX, ∀ {κ0},
      lam W j g0 x0 κ0 ≠ 0 → ∀ κ, ∃ c : ℂ, ∀ x ∈ KX, ∀ g, lam W' j' g x κ = c * lam W j g x κ0 :=
    fun {π' W'} p j' g0 x0 k0 κ0 n0 κ => by
    obtain ⟨d, hd⟩ := p (cmp' c j κ0) (cmp' c j' κ) x0 k0 g0 (by rw [c.e1]; exact n0)
    exact ⟨d, fun x hx g => by have := hd x hx g; rw [c.e1] at this; exact this⟩
  obtain ⟨N, κ, x, kx, rfl⟩ := k0
  rw [dec] at n0
  obtain ⟨a, -, na⟩ := Finset.exists_ne_zero_of_sum_ne_zero n0
  obtain ⟨d, hd⟩ := hl _ _ (wh l1 j g0.1 _ (kx a)) (wh l2 j' g0.1 _ (kx a)) _ na
  refine ⟨d, ?_⟩
  rintro _ ⟨N', κ', x', kx', rfl⟩ g
  rw [dec, dec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  generalize UnitaryMultiplicityRepresentation f E1 (ur E) g.2 (κ' b) = k
  obtain ⟨c, hc⟩ := pr p1 j _ (kx a) na k
  obtain ⟨c', hc'⟩ := pr p2 j' _ (kx a) na k
  have e : c' = d * c := mul_right_cancel₀ na ((hc' _ (kx a) g0.1).symm.trans ((hd k).trans
    ((congrArg (d * ·) (hc _ (kx a) g0.1)).trans (mul_assoc _ _ _).symm)))
  rw [hc' _ (kx' b), hc _ (kx' b), e, mul_assoc]
theorem isSumOfIntertwinerImages_of_kFinite {f : Gen2 (MonoidHom.inl A B) (MonoidHom.inr A B)} (lg : HasCompactOpenSubgroupBasis B) {ip} (P : FlathSmoothTensorDecomposition f (ur E) E1 ip)
    {K1 : Set A} {K2 : Set B} (h2 : K2 ∈ 𝓝 1) {KR : Set (A × B)} (a : ∀ k ∈ K1, (k, 1) ∈ KR) (b : ∀ k ∈ K2, (1, k) ∈ KR)
    {u} (hu : E.IsKFiniteVector KR u) : IsSumOfIntertwinerImages {x : E1.E | E1.IsKFiniteVector K1 x} u := by
  have sm := nss lg ((ur E).comp _ f.c2) h2 (x := u)
    (IsKFiniteVector₂.map (π := ur E) (π' := (ur E).comp _ f.c2) hu LinearMap.id fun k hk => ⟨(1, k), b k hk, rfl⟩)
  obtain ⟨N, e, -, s, -⟩ := good lg P ⊤ (fun _ _ _ => trivial) (x := u) trivial sm
  exact ⟨N, e, _, fun i => IsKFiniteVector₂.map (π := ur E) (π' := ur E1) hu (adjoint (e i).1).toLinearMap fun k hk =>
    ⟨(k, 1), a k hk, (adj_tw _ _ _ ((e i).2.1 k) _).symm⟩, s⟩
theorem decA {G : Type} [Group G] [TopologicalSpace G] {jR : G →* H} {E : URep G} {f : Gen2 jR jf} (lg : HasCompactOpenSubgroupBasis C) {ip}
    (P : FlathSmoothTensorDecomposition f π E ip) (W : π.E →ₗ[ℂ] ℂ) {x} (sm : x ∈ OpenFixedVectors π jf) {K}
    (kf : ∀ j : JSp E π jR jf, E.IsKFiniteVector K (adjoint j.1 x)) (h0 : C) :
    ∃ (N : ℕ) (j : Fin N → JSp E π jR jf) (u : Fin N → E.E), (∀ a, E.IsKFiniteVector K (u a)) ∧
      ∀ g, W (π.ρ (jR g * jf h0) x) = ∑ a, W (π.ρ (jR g) ((j a).1 (u a))) := by
  obtain ⟨N, e, on, s, -⟩ := good lg P ⊤ (fun _ _ _ => trivial) (x := x) trivial sm
  refine ⟨N, fun a => UnitaryMultiplicityRepresentation f E _ h0 (e a), _, fun a => kf (e a), fun g => ?_⟩
  conv_lhs => rw [← s]
  simp only [map_sum, π.mul]; rfl
theorem functional_translate_sum_smul {W : π.E →ₗ[ℂ] ℂ} {N} (d : Fin N → ℂ) (u : Fin N → π.E) (g) :
    W (π.ρ g (∑ b, d b • u b)) = ∑ b, d b * W (π.ρ g (u b)) := by
  simp only [map_sum, map_smul, smul_eq_mul]
end LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
end
end
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RestrictedProductFlath
open SymplecticTransfer AdelicSymplecticBasics
open ContinuousLinearMap Function
variable {I : Type} [Fintype I] [DecidableEq I]
theorem coord_ind {X : I → Type} {F : (∀ i, X i) → Prop} (Good : ∀ i, Set (X i)) (h0 : ∀ a, (∀ i, a i ∈ Good i) → F a)
    (h1 : ∀ a i, (∀ w ∈ Good i, F (update a i w)) → F a) (a) : F a := by
  have : ∀ s : Finset I, ∀ a, (∀ i ∉ s, a i ∈ Good i) → F a := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun a h => h0 a fun i => h i (by simp)
    | insert i s hi ih =>
      refine fun a h => h1 a i fun w hw => ih _ fun j hj => ?_
      by_cases e : j = i
      · subst e; simpa using hw
      · rw [update_of_ne e]; exact h j (by simp [e, hj])
  exact this Finset.univ a (by simp)
theorem coord_eq {X : I → Type} {Z : Type} {F : (∀ i, X i) → Z} (Q : ∀ i, X i → X i)
    (h : ∀ a i, F (update a i (Q i (a i))) = F a) (a) : F (fun i => Q i (a i)) = F a := by
  have : ∀ s : Finset I, F (s.piecewise (fun i => Q i (a i)) a) = F a := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.piecewise_insert, ← ih, ← h (s.piecewise _ a) i, Finset.piecewise_eq_of_notMem _ _ _ hi]
  simpa using this Finset.univ
variable {Hs : I → Type} [∀ i, Group (Hs i)] [∀ i, TopologicalSpace (Hs i)] {π : ∀ i, URep (Hs i)} {B : UnitaryContinuousRep (∀ i, Hs i)}
structure IsHilbertTensorProduct (π : ∀ i, URep (Hs i)) (B : UnitaryContinuousRep (∀ i, Hs i)) (m : MultilinearMap ℂ (fun i => (π i).E) B.E) : Prop where
  inner : ∀ a b, ⟪m a, m b⟫_ℂ = ∏ i, ⟪a i, b i⟫_ℂ
  eqv : ∀ g a, B.ρ g (m a) = m fun i => (π i).ρ (g i) (a i)
  tot : ∀ x, (∀ a, ⟪m a, x⟫_ℂ = 0) → x = 0
theorem mul_norm {E : I → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] {Z : Type}
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] (m : MultilinearMap ℂ E Z)
    (h : ∀ a b, ⟪m a, m b⟫_ℂ = ∏ i, ⟪a i, b i⟫_ℂ) (a) : ‖m a‖ = ∏ i, ‖a i‖ := by
  have := h a a
  simp only [inner_self_eq_norm_sq_to_K, Finset.prod_pow] at this
  refine (pow_left_inj₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _) two_ne_zero).1 ?_
  exact_mod_cast this
variable {m : MultilinearMap ℂ (fun i => (π i).E) B.E}
theorem IsHilbertTensorProduct.slot (h : IsHilbertTensorProduct π B m) (a i) : ∃ T ∈ BoundedIntertwiners (π i) B (MonoidHom.mulSingle Hs i), ∀ w, T w = m (update a i w) := by
  refine ⟨(m.mkContinuous 1 fun a => by rw [mul_norm m h.inner, one_mul]).toContinuousLinearMap a i, fun g w => ?_,
    fun _ => rfl⟩
  refine Eq.trans (congrArg m (funext fun j => ?_)) (h.eqv _ (update a i w)).symm
  by_cases e : j = i
  · subst e; simp
  · simp [e]
theorem IsHilbertTensorProduct.nontriv (h : IsHilbertTensorProduct π B m) : Nontrivial B.E := by
  choose e he using fun i => @exists_ne _ (π i).nontriv 0
  refine ⟨m e, 0, fun z => ?_⟩
  have := h.inner e e
  rw [z, inner_zero_left] at this
  exact Finset.prod_ne_zero_iff.2 (fun i _ => inner_self_ne_zero.2 (he i)) this.symm
theorem IsHilbertTensorProduct.irr (h : IsHilbertTensorProduct π B m) (W) (hW : B.IsClosedInvariant W) : W = ⊥ ∨ W = ⊤ := by
  have := hW.hop
  choose e he using fun i => @exists_ne _ (π i).nontriv 0
  have e0 : ⟪m e, m e⟫_ℂ ≠ 0 := h.inner e e ▸ Finset.prod_ne_zero_iff.2 fun i _ => inner_self_ne_zero.2 (he i)
  set c := ⟪m e, W.starProjection (m e)⟫_ℂ / ⟪m e, m e⟫_ℂ with hc
  let S : B.E →L[ℂ] B.E := W.starProjection - c • ContinuousLinearMap.id ℂ _
  have k := coord_ind (X := fun i => (π i).E × (π i).E)
    (F := fun a => ⟪m fun i => (a i).1, S (m fun i => (a i).2)⟫_ℂ = 0) (fun i => {(e i, e i)}) (fun a ha => by
      obtain rfl : a = fun i => (e i, e i) := funext ha
      simp only [S, _root_.sub_apply, _root_.smul_apply, id_apply, inner_sub_right, inner_smul_right, hc]
      rw [div_mul_cancel₀ _ e0, sub_self]) fun a i ha => by
    obtain ⟨T, t1, t2⟩ := h.slot (fun i => (a i).1) i
    obtain ⟨T', t1', t2'⟩ := h.slot (fun i => (a i).2) i
    have := hom_orth t1 (T' := S ∘L T') (fun g u => by simp [S, t1' g u, hW.proj]) (he i) (by
      rw [ContinuousLinearMap.comp_apply, t2, t2', ← ha _ rfl]
      congr 3 <;> funext j <;> by_cases o : j = i <;> first | (subst o; simp) | simp [o]) (a i).1 (a i).2
    rwa [ContinuousLinearMap.comp_apply, t2, t2', update_eq_self, update_eq_self] at this
  have k2 : ∀ b, S (m b) = 0 := fun b => h.tot _ fun a => k fun i => (a i, b i)
  have k3 : ∀ x, W.starProjection x = c • x := fun x => by
    have : adjoint S (S x) = 0 := h.tot _ fun a => by rw [adjoint_inner_right, k2, inner_zero_left]
    have := congrArg (Inner.inner ℂ x) this
    rw [adjoint_inner_right, inner_zero_right, inner_self_eq_zero] at this
    exact sub_eq_zero.1 this
  refine or_iff_not_imp_left.2 fun ne => eq_top_iff.2 fun x _ => ?_
  obtain ⟨w, hw, w0⟩ := (Submodule.ne_bot_iff _).1 ne
  have := k3 w
  rw [Submodule.starProjection_eq_self_iff.2 hw] at this
  have c1 : c = 1 := (smul_left_injective ℂ w0 (by simpa using this)).symm
  have := W.starProjection_apply_mem x
  rwa [k3, c1, one_smul] at this
section alg
variable {Y : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] (ip : ∀ i, Y i →ₗ⋆[ℂ] Y i →ₗ[ℂ] ℂ)
def pair (j : ∀ i, Y i) : (⨂[ℂ] i, Y i) →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ I ℂ).compLinearMap fun i => ip i (j i))
theorem pair_tprod (j y : ∀ i, Y i) : pair ip j (PiTensorProduct.tprod ℂ y) = ∏ i, ip i (j i) (y i) := by simp [pair]
theorem fin_span (x : ⨂[ℂ] i, Y i) : ∃ s : Finset (∀ i, Y i),
    x ∈ Submodule.span ℂ ((PiTensorProduct.tprod ℂ) '' (s : Set (∀ i, Y i))) := by
  classical
  obtain ⟨t, h1, h2⟩ := Submodule.mem_span_finite_of_mem_span
    (PiTensorProduct.span_tprod_eq_top (R := ℂ) (s := Y) ▸ Submodule.mem_top (x := x))
  obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.1 (image_univ ▸ h1)
  exact ⟨s, by simpa using h2⟩
theorem pair_sep (pd : ∀ i, PD (ip i)) {t} (h : ∀ j, pair ip j t = 0) : t = 0 := by
  classical
  obtain ⟨s, hs⟩ := fin_span t
  choose k e _ _ he using fun i => (pd i).frame (Submodule.span ℂ (s.image (· i) : Set (Y i)))
  have : ∑ a : ∀ i, Fin (k i), pair ip (fun i => e i (a i)) t • PiTensorProduct.tprod ℂ (fun i => e i (a i)) = t := by
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ p q => by simp only [map_add, add_smul, Finset.sum_add_distrib, p, q])
      (fun c a _ p => by simp only [map_smul, smul_assoc, ← Finset.smul_sum, p]) hs
    rintro _ ⟨y, hy, rfl⟩
    simp only [pair_tprod, ← MultilinearMap.map_smul_univ]
    rw [← MultilinearMap.map_sum _ fun i a => ip i (e i a) (y i) • e i a]
    congr 1; funext i
    exact he i _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy)))
  exact this.symm.trans (by simp [h])
end alg
variable {G1 G2 : I → Type} [∀ i, Group (G1 i)] [∀ i, TopologicalSpace (G1 i)] [∀ i, Group (G2 i)]
  [∀ i, TopologicalSpace (G2 i)] [∀ i, IsTopologicalGroup (G2 i)] {j1 : ∀ i, G1 i →* Hs i} {j2 : ∀ i, G2 i →* Hs i}
def piJ (j2 : ∀ i, G2 i →* Hs i) : (∀ i, G2 i) →* ∀ i, Hs i := MonoidHom.pi fun i => (j2 i).comp (Pi.evalMonoidHom _ i)
theorem piJ_apply (l i) : piJ j2 l i = j2 i (l i) := rfl
theorem IsHilbertTensorProduct.fin (h : IsHilbertTensorProduct π B m) {f : ∀ i, Gen2 (j1 i) (j2 i)} (lg : ∀ i, HasCompactOpenSubgroupBasis (G2 i)) {E : ∀ i, URep (G1 i)}
    {ip : ∀ i, JSp (E i) (ur (π i)) (j1 i) (j2 i) →ₗ⋆[ℂ] JSp (E i) (ur (π i)) (j1 i) (j2 i) →ₗ[ℂ] ℂ}
    (P : ∀ i, FlathSmoothTensorDecomposition (f i) (ur (π i)) (E i) (ip i)) {x : OpenFixedVectors B (piJ j2)} (hx : x ≠ 0) :
    ∃ q : OpenFixedVectors B (piJ j2) →ₗ[ℂ] ⨂[ℂ] i, JSp (E i) (ur (π i)) (j1 i) (j2 i), q x ≠ 0 ∧ ∀ l y,
      q (SmoothVectorRep B (piJ j2) l y) = PiTensorProduct.map (fun i => UnitaryMultiplicityRepresentation (f i) (E i) (ur (π i)) (l i)) (q y) := by
  obtain ⟨j0, u, h0⟩ : ∃ (j : ∀ i, JSp (E i) (ur (π i)) (j1 i) (j2 i)) (u : ∀ i, (E i).E),
      ⟪m fun i => (j i).1 (u i), x.1⟫_ℂ ≠ 0 := by
    by_contra! z
    refine hx (Subtype.ext (h.tot _ (coord_ind (fun i => {w | ∃ (j : JSp (E i) (ur (π i)) (j1 i) (j2 i)),
      ∃ u, w = j.1 u}) (fun a ha => ?_) fun a i ha => ?_)))
    · choose j u e using ha
      obtain rfl : a = _ := funext e
      exact z j u
    · obtain ⟨T, -, t2⟩ := h.slot a i
      have : adjoint T x.1 = 0 := by
        by_contra e
        obtain ⟨j, u, ne⟩ := exists_inner_multiplicitySpace_ne_zero (P i) e
        exact ne (by rw [adjoint_inner_right, t2]; exact ha _ ⟨j, u, rfl⟩)
      rw [← update_eq_self i a, ← t2, ← adjoint_inner_right, this, inner_zero_right]
  have ex : ∀ y : OpenFixedVectors B (piJ j2), ∃ t, ∀ j, pair ip j t = ⟪m fun i => (j i).1 (u i), y.1⟫_ℂ := fun y => by
    have y2 : {h | B.ρ (piJ j2 h) y.1 = y.1} ∈ 𝓝 (1 : ∀ i, G2 i) := y.2
    rw [nhds_pi, Filter.mem_pi] at y2
    obtain ⟨S, -, U, hU, s⟩ := y2
    choose J Jo _ hJ using fun i => lg i _ (hU i)
    choose k e _ _ _ he using fun i => (P i).basis (J i) (Jo i)
    refine ⟨∑ a : ∀ i, Fin (k i), ⟪m fun i => (e i (a i)).1 (u i), y.1⟫_ℂ • PiTensorProduct.tprod ℂ fun i => e i (a i),
      fun j => ?_⟩
    rw [← coord_eq (F := fun a => ⟪m a, y.1⟫_ℂ) (fun i w => ∑ a, (e i a).1 (adjoint (e i a).1 w)) (fun a i => ?_)]
    · have : ∀ i a, adjoint (e i a).1 ((j i).1 (u i)) = ip i (e i a) (j i) • u i := fun i a =>
        ext_inner_left ℂ fun z => by rw [adjoint_inner_right, (P i).inner_eq, inner_smul_right]
      simp only [this, map_smul, map_sum, pair_tprod]
      rw [MultilinearMap.map_sum m fun i a => ip i (e i a) (j i) • (e i a).1 (u i), sum_inner]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [m.map_smul_univ, inner_smul_left, map_prod, smul_eq_mul, mul_comm]
      exact congrArg (· * _) (Finset.prod_congr rfl fun i _ => (P i).pd.2 _ _)
    · obtain ⟨T, t1, t2⟩ := h.slot a i
      have fx := he i (adjoint T y.1) fun k hk => by
        refine (adj_tw T _ _ (t1 (j2 i k)) _).symm.trans (congrArg _ ?_)
        have : (MonoidHom.mulSingle Hs i) (j2 i k) = piJ j2 (Pi.mulSingle i k) := funext fun l => by
          by_cases o : l = i
          · subst o; simp [piJ_apply]
          · simp [piJ_apply, o]
        rw [this]
        refine s (a := Pi.mulSingle i k) fun l _ => ?_
        by_cases o : l = i
        · subst o; simpa using hJ l hk
        · simpa [o] using mem_of_mem_nhds (hU l)
      dsimp only
      conv_rhs => rw [← update_eq_self i a, ← t2, ← adjoint_inner_right, ← fx, inner_sum]
      rw [← t2, ← adjoint_inner_right, sum_inner]
      exact Finset.sum_congr rfl fun b _ => by rw [← adjoint_inner_right, adjoint_inner_left]
  choose q hq using ex
  have sep : ∀ {t t'}, (∀ j, pair ip j t = pair ip j t') → t = t' := fun e =>
    sub_eq_zero.1 (pair_sep ip (fun i => (P i).pd) fun j => by rw [map_sub, e, sub_self])
  refine ⟨{ toFun := q
            map_add' := fun a b => sep fun j => by simp [hq, inner_add_right]
            map_smul' := fun c a => sep fun j => by simp [hq, inner_smul_right] }, fun z => h0 ?_,
    fun l y => sep fun j => ?_⟩
  · rw [← hq, show q x = 0 from z, map_zero]
  · have : pair ip j ∘ₗ PiTensorProduct.map (fun i => UnitaryMultiplicityRepresentation (f i) (E i) (ur (π i)) (l i)) =
        pair ip fun i => UnitaryMultiplicityRepresentation (f i) (E i) (ur (π i)) (l i)⁻¹ (j i) := by
      ext y
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod, pair_tprod]
      exact Finset.prod_congr rfl fun i _ => by rw [← (P i).inv (l i) _ (y i), rep_apply_rep_inv_apply]
    refine (hq _ _).trans (Eq.trans ?_ ((hq y _).symm.trans (LinearMap.congr_fun this (q y)).symm))
    show ⟪_, B.ρ _ y.1⟫_ℂ = _
    have := B.adj (piJ j2 l)⁻¹ (m fun i => (j i).1 (u i)) y.1
    rw [inv_inv] at this
    rw [← this, h.eqv, ← map_inv]; rfl
end LocalHarmonicAnalysis.RestrictedProductFlath
end
end
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RestrictedProductFlath
open SymplecticTransfer AdelicSymplecticBasics
open ContinuousLinearMap Function EisensteinContinuation.N
variable {I : Type} [Fintype I] [DecidableEq I]
section meas
variable {X : I → Type} [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i))
theorem mp_update [∀ i, IsProbabilityMeasure (ν i)] (i : I) :
    MeasurePreserving (fun p : X i × ∀ j, X j => update p.2 i p.1) ((ν i).prod (Measure.pi ν)) (Measure.pi ν) := by
  have m : Measurable fun p : X i × ∀ j, X j => update p.2 i p.1 := measurable_update'.comp measurable_swap
  refine ⟨m, (Measure.pi_eq fun s hs => ?_).symm⟩
  have : (fun p : X i × ∀ j, X j => update p.2 i p.1) ⁻¹' univ.pi s = s i ×ˢ univ.pi (update s i univ) := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    refine ⟨fun h => ⟨by simpa using h i, fun j => ?_⟩, fun h j => ?_⟩ <;> by_cases e : j = i
    · subst e; simp
    · simpa [e] using h j
    · subst e; simpa using h.1
    · simpa [e] using h.2 j
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs), this, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self,
    measure_univ, one_mul]
  exact congrArg _ (Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)])
theorem memLp_prod [∀ i, SigmaFinite (ν i)] {a : ∀ i, X i → ℂ} (h : ∀ i, MemLp (a i) 2 (ν i)) :
    MemLp (fun x : ∀ i, X i => ∏ i, a i (x i)) 2 (Measure.pi ν) := by
  refine (memLp_two_iff_integrable_sq_norm (Finset.aestronglyMeasurable_fun_prod _ fun i _ =>
    (h i).aestronglyMeasurable.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval ν i))).2 ?_
  simp only [norm_prod, ← Finset.prod_pow]
  exact Integrable.fintype_prod_dep (f := fun i x => ‖a i x‖ ^ 2) fun i => (memLp_two_iff_integrable_sq_norm (h i).aestronglyMeasurable).1 (h i)
theorem exists_multilinear_lTwo_product [∀ i, SigmaFinite (ν i)] {ν' : Measure (∀ i, X i)} (e : ν' = Measure.pi ν) :
    ∃ M : MultilinearMap ℂ (fun i => Lp ℂ 2 (ν i)) (Lp ℂ 2 ν'), (∀ a b, ⟪M a, M b⟫_ℂ = ∏ i, ⟪a i, b i⟫_ℂ) ∧
      ∀ a (φ : ∀ i, X i → ℂ), (∀ i, a i =ᵐ[ν i] φ i) → M a =ᵐ[ν'] fun x => ∏ i, φ i (x i) := by
  subst e
  let M0 : (∀ i, Lp ℂ 2 (ν i)) → Lp ℂ 2 (Measure.pi ν) := fun a => (memLp_prod ν fun i => Lp.memLp (a i)).toLp _
  have h0 : ∀ a (φ : ∀ i, X i → ℂ), (∀ i, a i =ᵐ[ν i] φ i) → M0 a =ᵐ[Measure.pi ν] fun x => ∏ i, φ i (x i) :=
    fun a φ h => by
    filter_upwards [(memLp_prod ν fun i => Lp.memLp (a i)).coeFn_toLp,
      eventually_all.2 fun i => (Measure.quasiMeasurePreserving_eval ν i).ae_eq_comp (h i)] with x h1 h2
    exact h1.trans (Finset.prod_congr rfl fun i _ => h2 i)
  have h1 : ∀ [DecidableEq I] a i (u : Lp ℂ 2 (ν i)) (φ : X i → ℂ), u =ᵐ[ν i] φ → M0 (update a i u) =ᵐ[Measure.pi ν]
      fun x => φ (x i) * ∏ j ∈ Finset.univ.erase i, a j (x j) := fun a i u φ h => by
    refine (h0 _ (update (fun j => a j) i φ) fun j => ?_).trans (.of_forall fun x => ?_)
    · by_cases e : j = i
      · subst e; simpa using h
      · simp [e]
    · dsimp only
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
      exact congrArg _ (Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)])
  refine ⟨⟨M0, fun a i u v => Lp.ext ?_, fun a i c u => Lp.ext ?_⟩, fun a b => ?_, h0⟩
  · filter_upwards [h1 a i _ _ (Lp.coeFn_add u v), h1 a i u _ .rfl, h1 a i v _ .rfl,
      Lp.coeFn_add (M0 (update a i u)) (M0 (update a i v))] with x p q r s
    rw [p, s, Pi.add_apply, Pi.add_apply, q, r, add_mul]
  · filter_upwards [h1 a i _ _ (Lp.coeFn_smul c u), h1 a i u _ .rfl, Lp.coeFn_smul c (M0 (update a i u))] with x p q s
    rw [p, s, Pi.smul_apply, Pi.smul_apply, q, smul_eq_mul, smul_eq_mul, mul_assoc]
  · simp only [L2.inner_def, ← integral_fintype_prod_eq_prod]
    refine integral_congr_ae ?_
    filter_upwards [h0 a _ fun _ => .rfl, h0 b _ fun _ => .rfl] with x p q
    show ⟪M0 a x, M0 b x⟫_ℂ = _
    simp [p, q, Finset.prod_mul_distrib]
end meas
variable {Hs : I → Type} [∀ i, Group (Hs i)] [∀ i, TopologicalSpace (Hs i)] [∀ i, IsTopologicalGroup (Hs i)]
  [∀ i, LocallyCompactSpace (Hs i)] [∀ i, T2Space (Hs i)] [∀ i, SecondCountableTopology (Hs i)]
  [∀ i, MeasurableSpace (Hs i)] [∀ i, BorelSpace (Hs i)] {Γ : ∀ i, Subgroup (Hs i)} [∀ i, Countable (Γ i)]
  {μ : ∀ i, Measure (Hs i)} [∀ i, (μ i).IsHaarMeasure] [∀ i, (μ i).IsMulRightInvariant] {D : ∀ i, Set (Hs i)}
  {𝒩 : ∀ i, Set (Subgroup (Hs i))}
instance instCountableSubtypeForallMemSubgroupPiUniv : Countable (Subgroup.pi univ Γ) :=
  Injective.countable (f := fun γ : Subgroup.pi univ Γ => fun i => (⟨γ.1 i, γ.2 i trivial⟩ : Γ i))
    fun a b e => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
theorem fd_pi (h1 : ∀ i, MeasurableSet (D i)) (h2 : ∀ i ν, IsFundamentalDomain (Γ i) (D i) ν) (ν) :
    IsFundamentalDomain (Subgroup.pi univ Γ) (univ.pi D) ν := by
  refine IsFundamentalDomain.mk' (MeasurableSet.univ_pi h1).nullMeasurableSet fun x => ?_
  choose g hg using fun i => Measure.ae_count_iff.1 (h2 i Measure.count).ae_covers (x i)
  refine ⟨⟨fun i => g i, fun i _ => (g i).2⟩, fun i _ => hg i, fun γ hγ => Subtype.ext (funext fun i => ?_)⟩
  by_contra e
  have := (h2 i Measure.count).aedisjoint (i := (⟨γ.1 i, γ.2 i trivial⟩ : Γ i)⁻¹) (j := (g i)⁻¹)
    fun o => e (congrArg Subtype.val (inv_injective o))
  rw [onFun, AEDisjoint, Measure.count_eq_zero_iff, eq_empty_iff_forall_notMem] at this
  exact this (x i) ⟨mem_inv_smul_set_iff.2 (hγ i trivial), mem_inv_smul_set_iff.2 (hg i)⟩
variable (Γ 𝒩) in
def CbA (f : (∀ i, Hs i) → ℂ) : Prop := Continuous f ∧ (∃ M, ∀ y, ‖f y‖ ≤ M) ∧
  ∀ i y, (∀ γ ∈ Γ i, f (update y i (γ * y i)) = f y) ∧ Cuspidal (Γ i) (𝒩 i) fun g => f (update y i g)
theorem find (h1 : ∀ i, μ i (D i) = 1) (hs : ∀ i, SpecAbs (Γ i) (𝒩 i) (μ i) (D i)) {f} (hf : CbA Γ 𝒩 f) (h0 : f ≠ 0) :
    ∃ φ : ∀ i, Hs i → ℂ, (∀ i, ∃ σ, CuspRep (Γ i) (𝒩 i) (μ i) (D i) σ ∧ φ i ∈ σ) ∧
      ∫ x, f x * ∏ i, starRingEnd ℂ (φ i (x i)) ∂Measure.pi (fun i => (μ i).restrict (D i)) ≠ 0 := by
  set ν := fun i => (μ i).restrict (D i)
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => ⟨by simp [ν, h1]⟩
  obtain ⟨M, hM⟩ := hf.2.1
  have it : ∀ (s : Finset I) (φ : ∀ i, Hs i → ℂ), (∀ i ∈ s, ∃ σ, CuspRep (Γ i) (𝒩 i) (μ i) (D i) σ ∧ φ i ∈ σ) →
      Integrable (fun x : ∀ i, Hs i => ∏ i ∈ s, starRingEnd ℂ (φ i (x i))) (Measure.pi ν) := fun s φ h => by
    have := Integrable.fintype_prod_dep (μ := ν) (f := fun i x => if i ∈ s then starRingEnd ℂ (φ i x) else 1) fun i => by
      split_ifs with e
      · obtain ⟨σ, a, b⟩ := h i e
        exact (MemLp.star (a.1.1 b).2.2.1).integrable one_le_two
      · exact integrable_const _
    simpa [Finset.prod_ite_mem] using this
  have pc : ∀ (s : Finset I) (y : ∀ i, Hs i), Continuous fun x => s.piecewise x y := fun s y =>
    continuous_pi fun j => by by_cases e : j ∈ s <;> simp only [Finset.piecewise, e, if_true, if_false] <;> fun_prop
  have key : ∀ s : Finset I, ∃ φ : ∀ i, Hs i → ℂ, (∀ i ∈ s, ∃ σ, CuspRep (Γ i) (𝒩 i) (μ i) (D i) σ ∧ φ i ∈ σ) ∧ ∃ y,
      ∫ x, f (s.piecewise x y) * ∏ i ∈ s, starRingEnd ℂ (φ i (x i)) ∂Measure.pi ν ≠ 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => obtain ⟨y, hy⟩ := ne_iff.1 h0; exact ⟨0, by simp, y, by simpa using hy⟩
    | insert i s hi ih =>
      obtain ⟨φ, p1, y, p2⟩ := ih
      set Φ := fun x : ∀ i, Hs i => ∏ i ∈ s, starRingEnd ℂ (φ i (x i)) with hΦ
      have iΦ : Integrable Φ (Measure.pi ν) := it s φ p1
      have fc : Continuous fun p : Hs i × ∀ j, Hs j => f (update (s.piecewise p.2 y) i p.1) :=
        hf.1.comp (((pc s y).comp continuous_snd).update i continuous_fst)
      let A : Hs i → ℂ := fun g => ∫ x, f (update (s.piecewise x y) i g) * Φ x ∂Measure.pi ν
      have bd : ∀ g x, ‖f (update (s.piecewise x y) i g) * Φ x‖ ≤ M * ‖Φ x‖ := fun g x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
      have Ac : Continuous A := continuous_of_dominated
        (fun g => (fc.comp (Continuous.prodMk_right g)).aestronglyMeasurable.mul iΦ.1) (fun g => .of_forall (bd g))
        (iΦ.norm.const_mul M) (.of_forall fun x => (fc.comp (Continuous.prodMk_left x)).mul continuous_const)
      have AC : A ∈ C2 (Γ i) (𝒩 i) (μ i) (D i) := ⟨Ac, fun γ hγ g => by
          refine integral_congr_ae (.of_forall fun x => congrArg (· * _) ?_)
          simpa using (hf.2.2 i (update (s.piecewise x y) i g)).1 γ hγ,
        MemLp.of_bound (μ := ν i) Ac.aestronglyMeasurable _ (.of_forall fun g =>
          norm_integral_le_of_norm_le (iΦ.norm.const_mul M) (.of_forall (bd g))), fun U hU κ E q g => by
        have := q.1
        have : IsFiniteMeasure (κ.restrict E) := ⟨by simp [q.2.2.1]⟩
        refine (integral_integral_swap (f := fun (u : U) x => f (update (s.piecewise x y) i (u.1 * g)) * Φ x)
          ((iΦ.comp_snd _).bdd_mul (c := M) (fc.comp (f := fun p : U × ∀ j, Hs j => (p.1.1 * g, p.2))
            (by fun_prop)).aestronglyMeasurable (.of_forall fun _ => hM _))).trans ?_
        simp only [integral_mul_const, (hf.2.2 i _).2 U hU κ E q g, zero_mul, integral_zero]⟩
      have A0 : A ≠ 0 := fun e => p2 (by
        refine Eq.trans (integral_congr_ae (.of_forall fun x => congrArg (· * _) (congrArg f ?_))) (congrFun e (y i))
        rw [← s.piecewise_eq_of_notMem x y hi, update_eq_self])
      obtain ⟨σ, a, ψ, b, c⟩ : ∃ σ, CuspRep (Γ i) (𝒩 i) (μ i) (D i) σ ∧ ∃ ψ ∈ σ,
          ∫ g in D i, A g * starRingEnd ℂ (ψ g) ∂μ i ≠ 0 := by
        by_contra! z; exact A0 (hs i A AC z)
      have p3 : ∀ j ∈ insert i s, ∃ σ, CuspRep (Γ j) (𝒩 j) (μ j) (D j) σ ∧ update φ i ψ j ∈ σ := fun j hj => by
        by_cases e : j = i
        · subst e; exact ⟨σ, a, by simpa using b⟩
        · rw [update_of_ne e]; exact p1 j ((Finset.mem_insert.1 hj).resolve_left e)
      refine ⟨update φ i ψ, p3, y, fun z => c ?_⟩
      have i2 := (it _ _ p3).bdd_mul (c := M) (hf.1.comp (pc (insert i s) y)).aestronglyMeasurable (.of_forall fun _ => hM _)
      rw [← z, ← (mp_update ν i).map_eq, integral_map (mp_update ν i).measurable.aemeasurable
        (by rw [(mp_update ν i).map_eq]; exact i2.1)]
      refine Eq.trans (integral_congr_ae (.of_forall fun g => ?_))
        (integral_prod _ ((mp_update ν i).integrable_comp_of_integrable i2)).symm
      simp only [A, ← integral_mul_const, Function.comp]
      refine integral_congr_ae (.of_forall fun x => ?_)
      have : s.piecewise (update x i g) y = s.piecewise x y :=
        s.piecewise_congr (fun j hj => update_of_ne (fun o : j = i => hi (o ▸ hj)) _ _) fun _ _ => rfl
      simp only [Finset.piecewise_insert, Finset.prod_insert hi, update_self, this, hΦ]
      rw [mul_assoc, mul_comm (∏ i ∈ s, _)]
      congr 2
      exact Finset.prod_congr rfl fun j hj => by
        rw [update_of_ne (fun o : j = i => hi (o ▸ hj)), update_of_ne (fun o : j = i => hi (o ▸ hj))]
  obtain ⟨φ, a, y, b⟩ := key Finset.univ
  exact ⟨φ, fun i => a i (Finset.mem_univ i), by simpa using b⟩
theorem realise (h1 : ∀ i, μ i (D i) = 1) (hD : ∀ i, IsFundamentalDomain (Γ i) (D i) (μ i))
    (hP : IsFundamentalDomain (Subgroup.pi univ Γ) (univ.pi D) (Measure.pi μ))
    (hΓ : ∀ i, ∀ K : Set (Hs i), IsCompact K → (K ∩ Γ i).Finite) {σ : ∀ i, Submodule ℂ (Hs i → ℂ)}
    (hσ : ∀ i, CuspRep (Γ i) (𝒩 i) (μ i) (D i) (σ i)) : ∃ (B : UnitaryContinuousRep (∀ i, Hs i)) (m : MultilinearMap ℂ _ B.E)
    (pr : ((∀ i, Hs i) → ℂ) →ₗ[ℂ] B.E), IsHilbertTensorProduct (fun i => hsURep (hσ i) (hD i) (hΓ i)) B m ∧
    (∀ (f : ℕ → (∀ i, Hs i) → ℂ) g (M : ℝ), (∀ k, CbA Γ 𝒩 (f k)) → CbA Γ 𝒩 g → (∀ k y, ‖f k y‖ ≤ M) →
      (∀ y, Tendsto (fun k => f k y) atTop (𝓝 (g y))) → Tendsto (fun k => pr (f k)) atTop (𝓝 (pr g))) ∧
    (∀ f y, CbA Γ 𝒩 f → pr (rt y f) = B.ρ y (pr f)) ∧ ∀ f (φ : ∀ i, σ i), CbA Γ 𝒩 f → pr f = 0 →
      ∫ x, f x * ∏ i, starRingEnd ℂ ((φ i).1 (x i)) ∂Measure.pi (fun i => (μ i).restrict (D i)) = 0 := by
  have er := Measure.restrict_pi_pi μ D
  have : ∀ i, IsProbabilityMeasure ((μ i).restrict (D i)) := fun i => ⟨by simp [h1]⟩
  have : IsProbabilityMeasure ((Measure.pi μ).restrict (univ.pi D)) := er ▸ inferInstance
  have ha := cuspidalL2Space_closed_invariant (𝒩 := ∅) hP
  set σa := C2S (Subgroup.pi univ Γ) (Measure.pi μ) (univ.pi D) ∅
  obtain ⟨M, m1, m2⟩ := exists_multilinear_lTwo_product (fun i => (μ i).restrict (D i)) er
  have cb : ∀ f, CbA Γ 𝒩 f → f ∈ σa := fun f hf => ⟨hf.1, fun γ hγ g =>
    coord_eq (F := f) (fun i x => γ i * x) (fun a i => (hf.2.2 i a).1 _ (hγ i trivial)) g,
    MemLp.of_bound hf.1.aestronglyMeasurable _ (.of_forall hf.2.1.choose_spec), fun _ h => h.elim⟩
  have tm : ∀ φ : ∀ i, σ i, (fun x : ∀ i, Hs i => ∏ i, (φ i).1 (x i)) ∈ σa := fun φ =>
    ⟨continuous_finsetProd _ fun i _ => ((hσ i).1.1 (φ i).2).1.comp (continuous_apply i),
      fun γ hγ g => Finset.prod_congr rfl fun i _ => ((hσ i).1.1 (φ i).2).2.1 _ (hγ i trivial) _,
      er ▸ memLp_prod _ fun i => ((hσ i).1.1 (φ i).2).2.2.1, fun _ h => h.elim⟩
  have mj : ∀ φ : ∀ i, σ i, M (fun i => (jH (hσ i).1 (φ i)).1) = (jH ha ⟨_, tm φ⟩).1 := fun φ =>
    Lp.ext ((m2 _ _ fun i => jH_ae_eq_restrict _ _).trans (jH_ae_eq_restrict ha ⟨_, tm φ⟩).symm)
  have dn : DenseRange fun (φ : ∀ i, σ i) i => jH (hσ i).1 (φ i) := DenseRange.piMap fun i => denseRange_jH (hσ i).1
  have Mc : Continuous M := (M.mkContinuous 1 fun a => by rw [mul_norm M m1, one_mul]).cont
  have Mc' : Continuous fun a : ∀ i, HS (hσ i).1 => M fun i => (a i).1 :=
    Mc.comp (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  let m0 : MultilinearMap ℂ (fun i => HS (hσ i).1) (HS ha) :=
    (M.compLinearMap fun i => Submodule.subtype _).codRestrict _ fun a => dn.induction_on a
      ((Submodule.isClosed_topologicalClosure _).preimage Mc') fun φ => (mj φ).symm ▸ (jH ha _).2
  have mc : Continuous m0 := Mc'.subtype_mk _
  have m0j : ∀ φ : ∀ i, σ i, m0 (fun i => jH (hσ i).1 (φ i)) = jH ha ⟨_, tm φ⟩ := fun φ => Subtype.ext (mj φ)
  have eqv : ∀ g a, π0 ha g (m0 a) = m0 fun i => π0 (hσ i).1 (g i) (a i) := fun g a => dn.induction_on a
    (isClosed_eq ((π0 ha g).continuous.comp mc)
      (mc.comp (continuous_pi fun i => (π0 (hσ i).1 (g i)).continuous.comp (continuous_apply i)))) fun φ => by
      simp only [π0_j _ (hD _), m0j, π0_j _ hP]; rfl
  let W := (Submodule.span ℂ (range m0)).topologicalClosure
  have hW : (lTwoClosureRep ha hP).IsClosedInvariant W := ⟨Submodule.isClosed_topologicalClosure _, fun g =>
    Submodule.topologicalClosure_minimal (t := W.comap (π0 ha g).toLinearMap) _ (Submodule.span_le.2 (by
      rintro _ ⟨a, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, (eqv g a).symm⟩)))
      ((Submodule.isClosed_topologicalClosure _).preimage (π0 ha g).continuous)⟩
  have := hW.1.completeSpace_coe
  have mW : ∀ a, m0 a ∈ W := fun a => Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨pr, hp⟩ := LinearMap.exists_extend ((adjoint W.subtypeL).toLinearMap ∘ₗ jH ha)
  have hp' : ∀ f : σa, pr f.1 = adjoint W.subtypeL (jH ha f) := LinearMap.congr_fun hp
  refine ⟨(lTwoClosureRep ha hP).sub hW, m0.codRestrict W mW, pr, ⟨fun a b => m1 _ _, fun g a => Subtype.ext (eqv g a),
    fun x hx => ?_⟩, fun f g C hf hg b t => ?_, fun f y hf => ?_, fun f φ hf z => ?_⟩
  · have : W ≤ LinearMap.ker (innerSL ℂ x.1).toLinearMap := Submodule.topologicalClosure_minimal _
      (Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact inner_eq_zero_symm.1 (hx a))) (isClosed_ker _)
    exact inner_self_eq_zero.1 (this x.2)
  · rw [hp' ⟨g, cb g hg⟩, show (fun k => pr (f k)) = fun k => adjoint W.subtypeL (jH ha ⟨f k, cb _ (hf k)⟩) from
      funext fun k => hp' ⟨f k, _⟩]
    refine ((adjoint W.subtypeL).continuous.tendsto _).comp (tendsto_subtype_rng.2 ?_)
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun k => (cb _ (hf k)).2.2.1) _ (cb g hg).2.2.1).2 ?_
    refine tendsto_Lp_finite_of_tendsto_ae one_le_two (by simp) (fun k => (hf k).1.aestronglyMeasurable)
      (cb g hg).2.2.1 (unifIntegrable_of one_le_two (by simp) (fun k => (hf k).1.aestronglyMeasurable) fun ε hε =>
        ⟨C.toNNReal + 1, fun k => ?_⟩) (.of_forall t)
    have : {x | C.toNNReal + 1 ≤ ‖f k x‖₊} = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have h2 : ((C.toNNReal + 1 : NNReal) : ℝ) ≤ ‖f k x‖ := hx
      push_cast at h2
      linarith [b k x, Real.le_coe_toNNReal C]
    simp [this]
  · rw [hp' ⟨f, cb f hf⟩]
    refine Eq.trans ?_ (adj_tw W.subtypeL _ ((lTwoClosureRep ha hP).ρ y) (fun _ => rfl) _)
    exact (hp' (rtL ha y ⟨f, _⟩)).trans (congrArg _ (π0_j ha hP y _).symm)
  · have := congrArg (inner ℂ (⟨_, mW fun i => jH (hσ i).1 (φ i)⟩ : W)) ((hp' ⟨f, cb f hf⟩).symm.trans z)
    rw [adjoint_inner_right, inner_zero_right, inner_hilbertEmbedding] at this
    rw [← this, ← er]
    refine integral_congr_ae ?_
    filter_upwards [jH_ae_eq_restrict ha ⟨_, tm φ⟩] with y hy
    rw [show W.subtypeL ⟨_, mW fun i => jH (hσ i).1 (φ i)⟩ = _ from m0j φ, hy, map_prod]
end LocalHarmonicAnalysis.RestrictedProductFlath
end
end
