import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.InfiniteImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.CommutingLinearMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField Subgroup Filter Topology
open ProPGrothendieck.CurvesBelowTowersStatements (GeometricFunctionField geometricFunctionFieldInclusion)
section
variable {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
theorem map_mem_topologicalClosure_zpowers (f : G →* E) (c : Continuous f) {x y : G} {z : E} (a : f x ∈ (zpowers z).topologicalClosure) (m : y ∈ (zpowers x).topologicalClosure) : f y ∈ (zpowers z).topologicalClosure :=
  topologicalClosure_minimal _ (t := (zpowers z).topologicalClosure.comap f) (zpowers_le.2 a) ((isClosed_topologicalClosure _).preimage c) m
theorem pow_mem_topologicalClosure_zpowers_pow {x y : G} (k : ℕ) (m : y ∈ (zpowers x).topologicalClosure) : y ^ k ∈ (zpowers (x ^ k)).topologicalClosure :=
  map_mem_closure (f := (· ^ k)) (continuous_pow k) m (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by simp only [← zpow_natCast, ← zpow_mul, mul_comm]⟩)
variable [CompactSpace G]
theorem mem_map_topologicalClosure_zpowers [T2Space E] (f : G →* E) (c : Continuous f) {x : G} {z : E} (m : z ∈ (zpowers (f x)).topologicalClosure) : z ∈ (zpowers x).topologicalClosure.map f :=
  topologicalClosure_minimal _ (zpowers_le.2 (mem_map_of_mem f (le_topologicalClosure _ (mem_zpowers x)))) (c.isClosedMap _ (isClosed_topologicalClosure _)) m
theorem exists_isClosed_conj_mem_closure_zpowers (x : G) : ∃ H : Subgroup G, IsClosed (H : Set G) ∧ ∀ g, g ∈ H ↔ g * x * g⁻¹ ∈ (zpowers x).topologicalClosure := by
  let S : Submonoid G := ⟨⟨{g | g * x * g⁻¹ ∈ (zpowers x).topologicalClosure}, fun {a b} u w => by
    simpa [mul_assoc] using map_mem_topologicalClosure_zpowers (MulAut.conj a).toMonoidHom ((continuous_const.mul continuous_id).mul continuous_const) u w⟩, by simpa using le_topologicalClosure _ (mem_zpowers x)⟩
  have c : IsClosed (S : Set G) := (isClosed_topologicalClosure _).preimage (show Continuous fun g : G => g * x * g⁻¹ by fun_prop)
  refine ⟨⟨S, fun {g} m => closure_minimal ?_ c ((closure_range_zpow_eq_pow g).le (subset_closure ⟨-1, zpow_neg_one g⟩))⟩, c, fun _ => .rfl⟩
  rintro _ ⟨n, rfl⟩
  exact S.pow_mem m n
theorem eventually_exists_mem_inf_mul_inv_mem (N H W : Subgroup G) [N.Normal] (c : IsClosed (N : Set G)) (cH : IsClosed (H : Set G)) (o : IsOpen (W : Set G)) (h : ∀ᶠ s in 𝓝 (1 : G), ∃ d ∈ N, d * s ∈ H) :
    ∀ᶠ s in 𝓝 (1 : G), ∃ σ ∈ W ⊓ H, σ * s⁻¹ ∈ N := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 cH.isCompact
  have c : Continuous (QuotientGroup.mk' N) := QuotientGroup.continuous_mk
  filter_upwards [((hs_map ((QuotientGroup.mk' N).comp H.subtype) (c.comp continuous_subtype_val) (isOpen_of_mem_nhds _
    (mem_of_superset (QuotientGroup.isOpenMap_coe.image_mem_nhds h) (by
      rintro _ ⟨s, ⟨d, a, b⟩, rfl⟩
      exact ⟨⟨d * s, b⟩, by simp [(QuotientGroup.eq_one_iff d).2 a]⟩))) (W.subgroupOf H) (o.preimage continuous_subtype_val)).preimage c).mem_nhds
        (x := 1) ⟨1, W.one_mem, rfl⟩] with s ⟨σ, b, e⟩
  exact ⟨σ, ⟨b, σ.2⟩, by simpa [div_eq_mul_inv] using QuotientGroup.eq_iff_div_mem.1 e⟩
theorem exists_openSubgroup_of_eventually_nhds_one₂ [TotallyDisconnectedSpace G] {P : G → Prop} (h : ∀ᶠ s in 𝓝 (1 : G), P s) : ∃ U : OpenSubgroup G, ∀ s ∈ U, P s := by
  obtain ⟨O, a, o, m⟩ := mem_nhds_iff.1 h
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  exact ⟨U.toOpenSubgroup, fun s k => a (hU k)⟩
end
theorem exists_algEquiv_of_valuation_comap_eq (F : Type) {Ω : Type} [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (a : Algebra.IsAlgebraic F Ω) (V W : ValuationSubring Ω)
    (h : V.comap (algebraMap F Ω) = W.comap (algebraMap F Ω)) : ∃ g : Ω ≃ₐ[F] Ω, ∀ x, g x ∈ W ↔ x ∈ V :=
  have : IsAlgClosure F Ω := ⟨inferInstance, a⟩
  (FinitelyGeneratedFields.cj F Ω V W).1 h
theorem eventually_exists_mul_preserves_place {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} {C} (cv : Cv L C) {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V) :
    ∀ᶠ s : Ω ≃ₐ[L] Ω in 𝓝 1, ∃ d ∈ ProPGrothendieck.Ge L, ∀ x, (d * s) x ∈ V ↔ x ∈ V := by
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have := cv.2.2.2.1
  obtain ⟨-, al, -, -, ψ, S, -, -, e, hS, -⟩ := geometricGroup_comparison 2 K Ω L {V.comap (algebraMap L Ω)} ⟨cv.1, cv.2.1, cv.2.2.1, this, Set.finite_singleton _⟩
  have : CharZero (GeometricFunctionField L) := charZero_of_injective_algebraMap (algebraMap (algebraicClosure K Ω) _).injective
  have a : ∀ᶠ s : Ω ≃ₐ[L] Ω in 𝓝 1, ∀ W ∈ S, (V.comap (s.symm : Ω →+* Ω)).comap (algebraMap (GeometricFunctionField L) Ω) = W.1 → W.1 = V.comap (algebraMap (GeometricFunctionField L) Ω) := by
    refine (eventually_all_finset S).2 fun W _ => ?_
    by_cases w : W.1 = V.comap (algebraMap (GeometricFunctionField L) Ω)
    · exact .of_forall fun _ _ => w
    obtain ⟨x, hx⟩ := not_forall.1 (mt (ValuationSubring.ext _ _) w)
    filter_upwards [(isOpen_stabilizer_algEquiv L x.1).mem_nhds rfl] with s m q
    refine (hx ?_).elim
    rw [← q]
    exact iff_of_eq (congrArg (· ∈ V) (s.symm_apply_eq.2 (Eq.symm m)))
  filter_upwards [a] with s hs
  obtain ⟨g, hg⟩ := exists_algEquiv_of_valuation_comap_eq (GeometricFunctionField L) al _ V (hs ⟨(V.comap (s.symm : Ω →+* Ω)).comap (algebraMap (GeometricFunctionField L) Ω), fun c => v.2 _ (((mem_algebraicClosure_iff.1 c.2).algHom (s.symm.restrictScalars K).toAlgHom) :),
    fun q => v.1 (eq_top_iff.2 fun y _ => s.symm_apply_apply y ▸ ((valuationSubring_eq_top_of_isAlgebraic (A := GeometricFunctionField L) (V.comap (s.symm : Ω →+* Ω)) fun a => q.ge trivial).ge trivial : s y ∈ V.comap (s.symm : Ω →+* Ω)))⟩
    ((hS _).2 (comap_algEquiv_comap_algebraMap_eq L V s.symm)) rfl)
  exact ⟨_, (ψ g).2, fun x => by rw [AlgEquiv.mul_apply, e, hg]; exact iff_of_eq (congrArg (· ∈ V) (s.symm_apply_apply x))⟩
end ProPGrothendieck.HyperbolicCurves
