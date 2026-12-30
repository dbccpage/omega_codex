import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.ExtensionFunctoriality

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g n k : ℕ} {α β : Fin g → F} {x : Fin n → F}

theorem as_cyc_inv (y : F) : Cyc y⁻¹ = Cyc y := by
  unfold Cyc
  rw [Subgroup.zpowers_inv]

theorem as_comm (hP : ProP p F) {y a b : F} (ha : a ∈ Cyc y) (hb : b ∈ Cyc y) : a * b = b * a := by
  obtain ⟨u, hu⟩ := exists_padicPower_of_mem_cyc hP ha
  obtain ⟨v, hv⟩ := exists_padicPower_of_mem_cyc hP hb
  exact padicPower_unique (padicPower_add₂ hu hv) (add_comm v u ▸ padicPower_add₂ hv hu)

theorem as_norm (hP : ProP p F) (hM : MarkSys p α β x) {y s : F} (hy : MaxCyc y)
    (h : s * y * s⁻¹ ∈ Cyc y) : s ∈ Cyc y :=
  (ProPTreeDecomposition.DoubleActionExtension.maximalProcyclicMalnormal_holds₂ p F g n α β x hP hM).2.1 y s y hy hy.1 (grp_self y) h

theorem as_edge {G : CuspidalGraphOfGroups F k n} (hS : G.Str p x) (e : Fin k) :
    Cyc (G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹) = Cyc (G.c e) := by
  rw [eq_inv_of_mul_eq_one_left (hS.2.1 e)]
  exact as_cyc_inv _

theorem maxCyc_flag_generator (hp : p ≠ 2) (hP : ProP p F) (hM : MarkSys p α β x) {G : CuspidalGraphOfGroups F k n} (hS : G.Str p x)
    (hC : G.Cls x) (b : GraphFlag k n) : MaxCyc (G.y b) := by
  rcases b with ⟨e, _ | _⟩ | j
  · have h := maxCyc_conj_of_maxCyc (G.t e)⁻¹ (ProPTreeDecomposition.VertexGroupAction.maxCyc_of_cyc_eq (as_edge hS e) (hC.1 e).1)
    rwa [show (G.t e)⁻¹ * (G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹) * (G.t e)⁻¹⁻¹ =
      G.y (Sum.inl (e, false)) by group] at h
  · exact (hC.1 e).1
  · obtain ⟨t, ht⟩ := hS.2.2 j
    exact ProPTreeDecomposition.VertexGroupAction.maxCyc_of_cyc_eq ht (maxCyc_conj_of_maxCyc t ((cuspDifferenceLowersWeight_holds₂ p hp F g n α β x hP hM).1 j))

theorem as_flag (hp : p ≠ 2) (hP : ProP p F) {G : CuspidalGraphOfGroups F k n} (hS : G.Str p x) {b b' : GraphFlag k n}
    (hv : G.vx b' = G.vx b) {d : F} (hd : d ∈ G.D (G.vx b)) (h : Cyc (d * G.y b * d⁻¹) = Cyc (G.y b')) :
    b = b' := by
  obtain ⟨hcl, hM, hz⟩ := hS.1 (G.vx b)
  have : CompactSpace (G.D (G.vx b)) := isCompact_iff_compactSpace.1 hcl.isCompact
  obtain ⟨d1, hd1, e1⟩ := hz ((G.ev _).symm ⟨b, rfl⟩)
  obtain ⟨d2, hd2, e2⟩ := hz ((G.ev _).symm ⟨b', hv⟩)
  simp only [Equiv.apply_symm_apply] at e1 e2
  by_contra hne
  refine (cuspDifferenceLowersWeight_holds₂ p hp _ _ _ _ _ _ (ProPTreeDecomposition.VertexGroupAction.proP_subgroup_of_proP p hP _) hM).2.1 ((G.ev _).symm ⟨b, rfl⟩)
    ((G.ev _).symm ⟨b', hv⟩) (fun h1 => hne (congrArg Subtype.val ((G.ev _).symm.injective h1)))
    ⟨⟨d2 * d * d1⁻¹, mul_mem (mul_mem hd2 hd) (inv_mem hd1)⟩, ?_⟩
  have key : Cyc (G.z _ ((G.ev _).symm ⟨b', hv⟩) : F) =
      Cyc (d2 * d * d1⁻¹ * G.z _ ((G.ev _).symm ⟨b, rfl⟩) * (d2 * d * d1⁻¹)⁻¹) := by
    rw [e2, cyc_conj_eq_cyc_conj _ e1, ← cyc_conj_eq_cyc_conj d2 h]
    congr 1
    group
  exact le_antisymm (grp_le_of_mem (ProPTreeDecomposition.DoubleActionExtension.mem_cyc_of_coe_mem_cyc₂ _ hcl (key ▸ grp_self _)))
    (grp_le_of_mem (ProPTreeDecomposition.DoubleActionExtension.mem_cyc_of_coe_mem_cyc₂ _ hcl (key.symm ▸ grp_self _)))
end

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {π : E →* Γ}

theorem as_NE (D : Subgroup π.ker) (e : E) :
    e ∈ ExtensionNormaliser π D ↔ ∀ d : π.ker, d ∈ D ↔ MulAut.conjNormal e d ∈ D := by
  unfold ExtensionNormaliser
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro h d
    have := h d
    constructor
    · intro hd
      obtain ⟨d', hd', e1⟩ := this.1 ⟨d, hd, rfl⟩
      rwa [show MulAut.conjNormal e d = d' from Subtype.ext e1.symm]
    · intro hd
      obtain ⟨d', hd', e1⟩ := this.2 ⟨_, hd, rfl⟩
      rwa [← show d' = d from Subtype.ext e1]
  · intro h a
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨_, (h d).1 hd, rfl⟩
    · rintro ⟨d, hd, e1⟩
      refine ⟨(MulAut.conjNormal e).symm d, (h _).2 (by simpa using hd), ?_⟩
      change e⁻¹ * (d : E) * e⁻¹⁻¹ = a
      rw [show (d : E) = e * a * e⁻¹ from e1]
      group

theorem as_NE_closed (D : Subgroup π.ker) (hD : IsClosed (D : Set π.ker)) : IsClosed (ExtensionNormaliser π D : Set E) := by
  have hc : ∀ d : π.ker, Continuous fun e : E => MulAut.conjNormal e d := fun d =>
    continuous_induced_rng.2 ((continuous_id.mul continuous_const).mul continuous_inv)
  have : (ExtensionNormaliser π D : Set E) = ⋂ d ∈ D, ((fun e : E => MulAut.conjNormal e d) ⁻¹' D ∩
      (fun e : E => MulAut.conjNormal e⁻¹ d) ⁻¹' D) := by
    ext e
    simp only [Set.mem_iInter]
    constructor
    · intro h d hd
      exact ⟨((as_NE D e).1 h d).1 hd, ((as_NE D _).1 (inv_mem h) d).1 hd⟩
    · intro h
      refine (as_NE D e).2 fun d => ⟨fun hd => (h d hd).1, fun hd => ?_⟩
      simpa using (h _ hd).2
  rw [this]
  exact isClosed_biInter fun d _ => (hD.preimage (hc d)).inter (hD.preimage ((hc d).comp continuous_inv))

theorem as_NE_cyc [T2Space E] [CompactSpace π.ker] (y : π.ker) (e : E) :
    e ∈ ExtensionNormaliser π (Cyc y) ↔ Cyc (MulAut.conjNormal e y) = Cyc y := by
  have h0 := grp_cyc_map ((MulAut.conjNormal e : MulAut π.ker) : π.ker →* π.ker) (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π e) y
  simp only [MonoidHom.coe_coe] at h0
  rw [as_NE, h0]
  constructor
  · intro h
    ext d
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (h a).1 ha
    · intro hd
      exact ⟨(MulAut.conjNormal e).symm d, (h _).2 (by simpa using hd), by simp⟩
  · intro h d
    conv_rhs => rw [← h]
    exact ⟨fun hd => ⟨d, hd, rfl⟩, fun ⟨a, ha, e1⟩ => by rwa [← (MulAut.conjNormal e).injective e1]⟩
end

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
