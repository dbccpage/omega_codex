import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroTree.GraphLemmas
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OrthogonalTreeFlows
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section slots
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ} (o' t' : Fin k → Ω) (ω : Ω)

theorem card_flags_eq_valence :
    (Finset.univ.filter fun q : Fin k × Bool => cond q.2 (t' q.1) (o' q.1) = ω).card =
      val o' t' ω := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, cond_true, cond_false]
  rw [Finset.sum_add_distrib]
  unfold val
  rw [Finset.card_filter, Finset.card_filter]

attribute [-simp] Bool.cond_eq_ite Nat.factorization_def WithZero.inv_exp le_max_iff lt_max_iff lt_min_iff max_lt_iff min_le_iff min_lt_iff Set.image_insert_eq Function.Embedding.coe_trans iInf_of_isEmpty iSup_of_empty' Submodule.norm_coe Circle.norm_coe Associates.mk_eq_mk_iff_associated Associates.quot_mk_eq_mk Associates.quotient_mk_eq_mk TensorProduct.congr_symm Finsupp.ofSupportFinite_coe ENNReal.edist_eq_top_iff exteriorPower.finrank_eq Rat.padicValuation_cast ContinuousLinearMap.coe_le_coe_iff stdSimplex.add_eq_one List.tfae_cons_of_mem WeakPseudoEMetricSpace.edist_self in
theorem flag_eq_of_valence_le_one (h : val o' t' ω ≤ 1) (q q0 : Fin k × Bool)
    (hq : cond q.2 (t' q.1) (o' q.1) = ω) (hq0 : cond q0.2 (t' q0.1) (o' q0.1) = ω) : q = q0 := by
  rw [← card_flags_eq_valence] at h
  exact Finset.card_le_one.mp h q (by simp [hq]) q0 (by simp [hq0])

theorem exists_other_flag_of_valence_two (h : val o' t' ω = 2) (q0 : Fin k × Bool)
    (hq0 : cond q0.2 (t' q0.1) (o' q0.1) = ω) :
    ∃ σ : Fin k × Bool, σ ≠ q0 ∧ cond σ.2 (t' σ.1) (o' σ.1) = ω ∧
      ∀ q : Fin k × Bool, cond q.2 (t' q.1) (o' q.1) = ω → q = q0 ∨ q = σ := by
  rw [← card_flags_eq_valence] at h
  obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp h
  have hmem : ∀ q : Fin k × Bool, cond q.2 (t' q.1) (o' q.1) = ω ↔ q = a ∨ q = b := by
    intro q
    have := Finset.ext_iff.mp hS q
    simpa using this
  rcases (hmem q0).mp hq0 with rfl | rfl
  · exact ⟨b, hab.symm, (hmem b).mpr (Or.inr rfl), fun q hq => (hmem q).mp hq⟩
  · exact ⟨a, hab, (hmem a).mpr (Or.inl rfl), fun q hq => ((hmem q).mp hq).symm⟩
end slots

section tree
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [T2Space D] [TotallyDisconnectedSpace D] {G : ℕ} {A B : Fin G → (⊤ : Subgroup D)}
  {k : ℕ} {c : Fin k → D}
  {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [MulAction D V] [ContinuousSMul D V]
  {o t : procyclicCosetSpace c → V}

def edgeEndOrbit (o : procyclicCosetSpace c → V) (s : Fin k) : MulAction.orbitRel.Quotient D V :=
  vertexOrbitClass D (o (baseEdge c s))

theorem orbit_endpoint_eq_edgeEndOrbit (q : Fin k × Bool) :
    vertexOrbitClass D (baseEdgeEndpoint c o t q) = cond q.2 (edgeEndOrbit t q.1) (edgeEndOrbit o q.1) := by
  rcases q with ⟨i, _ | _⟩ <;> rfl

variable [Fintype (MulAction.orbitRel.Quotient D V)] [DecidableEq (MulAction.orbitRel.Quotient D V)]

theorem two_le_valence_quotient_graph (hK : orthogonalProcyclicHypotheses p G A B c) (hT : isProfiniteTreeModP p c V o t) (hR : isReducedTree c V o t)
    (hH0 : ∀ χ ∈ locallyConstantHomsZMod p D, (∀ s, χ (c s) = 0) → ∀ (v : V) (y : D), y • v = v → χ y = 0)
    (ω : MulAction.orbitRel.Quotient D V) : 2 ≤ val (edgeEndOrbit o) (edgeEndOrbit t) ω := by
  by_contra hlt
  have hle : val (edgeEndOrbit o) (edgeEndOrbit t) ω ≤ 1 := by omega
  obtain ⟨q0, hq0⟩ := exists_orbitClass_edgeEnd_eq p c o t hT ω
  obtain ⟨l1, l2, hl1, hl2, hind⟩ := twoIndependentHoms_stabilizer_edgeEnd p c o t (fun i => hasTwoIndependentHoms_stabilizer_endpoints p hK hT hR i) q0
  let φ : ZMod p × ZMod p →ₗ[ZMod p] ZMod p :=
    { toFun := fun a => a.1 * l1 (c q0.1) + a.2 * l2 (c q0.1)
      map_add' := by intro a b; simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := by
        intro s a
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have hcomb := homOnSubgroup_linear_combination p _ l1 l2 hl1 hl2 a.1 a.2
    have hz := vertex_hom_eq_zero_of_vanishes_on_flags p hT hH0 (baseEdgeEndpoint c o t q0) _ hcomb (fun q x hx => by
      have hq : vertexOrbitClass D (baseEdgeEndpoint c o t q) = ω := by
        rw [← hx, orbitClass_smul]; exact hq0
      have hqq : q = q0 := flag_eq_of_valence_le_one _ _ ω hle q q0 (by rw [← orbit_endpoint_eq_edgeEndOrbit]; exact hq)
        (by rw [← orbit_endpoint_eq_edgeEndOrbit]; exact hq0)
      subst hqq
      have hc := stabilizerHom_conj_eq_of_smul_eq p (fun y => a.1 * l1 y + a.2 * l2 y) _ _ hcomb.2 x 1 (c q.1) hx (one_smul _ _)
        (edge_generator_smul_endpoint p hT q)
      simp only [inv_one, one_mul, mul_one] at hc
      exact hc.trans ha)
    obtain ⟨h1, h2⟩ := hind a.1 a.2 hz
    exact Prod.ext h1 h2
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simp [Module.finrank_prod] at this

theorem three_le_valence_quotient_graph (hRg : crossingZeroOfVertexHomDifference p) (hK : orthogonalProcyclicHypotheses p G A B c) (hT : isProfiniteTreeModP p c V o t)
    (hR : isReducedTree c V o t)
    (hH0 : ∀ χ ∈ locallyConstantHomsZMod p D, (∀ s, χ (c s) = 0) → ∀ (v : V) (y : D), y • v = v → χ y = 0)
    (q0 : Fin k × Bool)
    (hU : ∀ f : locallyConstantModP p V, (∀ e, f (t e) - f (o e) = edgeOrbitIndicator p c q0.1 e) →
      ∃ (z : D) (v : V), f (z • v) ≠ f v) :
    3 ≤ val (edgeEndOrbit o) (edgeEndOrbit t) (vertexOrbitClass D (baseEdgeEndpoint c o t q0)) := by
  classical
  by_contra hlt
  have h2 := two_le_valence_quotient_graph p hK hT hR hH0 (vertexOrbitClass D (baseEdgeEndpoint c o t q0))
  have heq : val (edgeEndOrbit o) (edgeEndOrbit t) (vertexOrbitClass D (baseEdgeEndpoint c o t q0)) = 2 := by omega
  obtain ⟨σ, hσne, hσ, hall⟩ := exists_other_flag_of_valence_two _ _ _ heq q0 (orbit_endpoint_eq_edgeEndOrbit q0).symm
  rw [← orbit_endpoint_eq_edgeEndOrbit] at hσ
  obtain ⟨xσ, hxσ⟩ := (orbitClass_eq_iff_exists_smul D _ _).mp hσ
  obtain ⟨l1, l2, hl1, hl2, hind⟩ := twoIndependentHoms_stabilizer_edgeEnd p c o t (fun i => hasTwoIndependentHoms_stabilizer_endpoints p hK hT hR i) q0
  let Φ : ZMod p × ZMod p →ₗ[ZMod p] ZMod p × ZMod p :=
    { toFun := fun a => (a.1 * l1 (c q0.1) + a.2 * l2 (c q0.1),
        a.1 * l1 (xσ⁻¹ * c σ.1 * xσ) + a.2 * l2 (xσ⁻¹ * c σ.1 * xσ))
      map_add' := by
        intro a b
        simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
        constructor <;> ring
      map_smul' := by
        intro s a
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Prod.smul_mk,
          Prod.mk.injEq]
        constructor <;> ring }
  have hval : ∀ (a : ZMod p × ZMod p) (q : Fin k × Bool) (x : D),
      x • baseEdgeEndpoint c o t q0 = baseEdgeEndpoint c o t q →
      a.1 * l1 (x⁻¹ * c q.1 * x) + a.2 * l2 (x⁻¹ * c q.1 * x) =
        if q = q0 then (Φ a).1 else (Φ a).2 := by
    intro a q x hx
    have hcomb := homOnSubgroup_linear_combination p _ l1 l2 hl1 hl2 a.1 a.2
    have hq : vertexOrbitClass D (baseEdgeEndpoint c o t q) = vertexOrbitClass D (baseEdgeEndpoint c o t q0) := by
      rw [← hx, orbitClass_smul]
    rcases hall q (by rw [← orbit_endpoint_eq_edgeEndOrbit]; exact hq) with rfl | rfl
    · have := stabilizerHom_conj_eq_of_smul_eq p (fun y => a.1 * l1 y + a.2 * l2 y) _ _ hcomb.2 x 1 (c q.1) hx (one_smul _ _)
        (edge_generator_smul_endpoint p hT q)
      simp only [inv_one, one_mul, mul_one] at this
      rw [if_pos rfl]
      exact this
    · have := stabilizerHom_conj_eq_of_smul_eq p (fun y => a.1 * l1 y + a.2 * l2 y) _ _ hcomb.2 x xσ (c q.1) hx hxσ
        (edge_generator_smul_endpoint p hT q)
      rw [if_neg hσne]
      exact this
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have hcomb := homOnSubgroup_linear_combination p _ l1 l2 hl1 hl2 a.1 a.2
    have hz := vertex_hom_eq_zero_of_vanishes_on_flags p hT hH0 (baseEdgeEndpoint c o t q0) _ hcomb (fun q x hx => by
      show a.1 * l1 (x⁻¹ * c q.1 * x) + a.2 * l2 (x⁻¹ * c q.1 * x) = 0
      rw [hval a q x hx, ha]
      simp)
    obtain ⟨h1, h2⟩ := hind a.1 a.2 hz
    exact Prod.ext h1 h2
  obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.mp hinj (cond q0.2 1 (-1), 0)
  have hxs : ∀ q : Fin k × Bool, ∃ x : D,
      x • orbitRepFixing (baseEdgeEndpoint c o t q0) (vertexOrbitClass D (baseEdgeEndpoint c o t q)) = baseEdgeEndpoint c o t q :=
    fun q => (orbitClass_eq_iff_exists_smul D _ _).mp (orbit_orbitRepFixing _ _).symm
  choose xs hxs using hxs
  let h : MulAction.orbitRel.Quotient D V → D → ZMod p := fun ω' =>
    if ω' = vertexOrbitClass D (baseEdgeEndpoint c o t q0) then fun y => a.1 * l1 y + a.2 * l2 y else fun _ => 0
  have hHom : ∀ ω', isLocallyConstantHomZMod p (MulAction.stabilizer D (orbitRepFixing (baseEdgeEndpoint c o t q0) ω')) (h ω') := by
    intro ω'
    by_cases hω : ω' = vertexOrbitClass D (baseEdgeEndpoint c o t q0)
    · subst hω
      simp only [h, if_true, orbitRepFixing_self]
      exact homOnSubgroup_linear_combination p _ l1 l2 hl1 hl2 a.1 a.2
    · simp only [h, hω, if_false]
      exact homOnSubgroup_zero p _
  have key : ∀ q : Fin k × Bool, h (vertexOrbitClass D (baseEdgeEndpoint c o t q)) ((xs q)⁻¹ * c q.1 * xs q) =
      if q = q0 then cond q0.2 1 (-1) else 0 := by
    intro q
    by_cases hq : vertexOrbitClass D (baseEdgeEndpoint c o t q) = vertexOrbitClass D (baseEdgeEndpoint c o t q0)
    · have hx := hxs q
      rw [hq, orbitRepFixing_self] at hx
      simp only [h, hq, if_true]
      rw [hval a q (xs q) hx, ha]
    · have hne : q ≠ q0 := fun e => hq (by rw [e])
      simp [h, hq, hne]
  obtain ⟨f, hf⟩ := hT.2.2.2.2.2.2 (edgeOrbitIndicator p c q0.1)
  obtain ⟨z, v, hne⟩ := hU f hf
  refine hne (hRg D G A B k c hK V o t hT _ (orbitRepFixing (baseEdgeEndpoint c o t q0)) (exists_smul_orbitRepFixing_eq _)
    (eq_of_smul_orbitRepFixing_eq _) (fun q => vertexOrbitClass D (baseEdgeEndpoint c o t q)) xs hxs q0.1 ⟨h, hHom, ?_⟩ f hf z v)
  intro i
  have k1 := key (i, true)
  have k2 := key (i, false)
  simp only at k1 k2
  rw [k1, k2]
  obtain ⟨s, b0⟩ := q0
  by_cases his : i = s
  · subst his
    cases b0 <;> simp
  · simp [his]
end tree
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OrthogonalTreeFlows
