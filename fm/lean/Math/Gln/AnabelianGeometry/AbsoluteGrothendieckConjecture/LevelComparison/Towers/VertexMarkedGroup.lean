import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Towers.TransportStatement

namespace AbsoluteGrothendieck.LevelTreeComparison.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
theorem tw_lift {A D B : Type} [Group A] [Group D] [Group B] {q : A →* D} (hs : Function.Surjective q) (f : A →* B)
    (h : ∀ u : A, q u = 1 → f u = 1) : ∃ ψ : D →* B, ∀ u : A, ψ (q u) = f u :=
  ⟨q.liftOfRightInverse (Function.surjInv hs) (Function.rightInverse_surjInv hs) ⟨f, fun u hu => h u hu⟩,
    fun u => q.liftOfRightInverse_comp_apply _ _ _ u⟩

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {n : ℕ}
  {x : Fin n → π.ker}

variable (x) in
structure vertexMarkedQuotient (N V : Subgroup π.ker) {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (q : V →* D)
    (g1 : ℕ) {n1 : ℕ} (y : Fin n1 → D) (X : Fin n1 → Subgroup π.ker) (EU : Subgroup E) : Prop where
  pc : Continuous π
  qc : Continuous q
  qs : Function.Surjective q
  ker : ∀ d : V, q d = 1 ↔ (d : π.ker) ∈ Op p N
  pro : ProP p D
  mr : ∃ α β : Fin g1 → D, MarkSys p α β y
  fl : ∀ c : Fin n1, X c ∈ LevelFlags π x N ∧ X c ≤ V ∧ ∀ d : V, (d : π.ker) ∈ X c ↔ q d ∈ Cyc (y c)
  ls : ∀ Y ∈ LevelFlags π x N, Y ≤ V → ∃! c : Fin n1, ∃ a ∈ V, Y = cj a (X c)
  rk : HasCharacterRank p (Op p N) V (2 * g1 + n1 - 1)
  cl : IsClosed (V : Set π.ker)
  nV : N ⊓ nz V = V
  oV : Op p N ≤ V
  tr : ∀ (e : E), ∀ Y ∈ LevelFlags π x N, cE π e Y ∈ LevelFlags π x (cE π e N)
  nF : ∀ Y ∈ LevelFlags π x N, N ⊓ nz Y = Y
  eo : IsOpen (EU : Set E)
  em : ∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ N
  en : EU ≤ MarkedGraphOfGroups.ExtensionNormaliser π N
  no : IsOpen (MarkedGraphOfGroups.ExtensionNormaliser π N : Set E)
structure tw_Sd (N V : Subgroup π.ker) {D : Type} [Group D] (q : V →* D) (EU : Subgroup E)
    {KK : Type} [Field KK] [Algebra (Qb p) KK] (af : D →* RingAut KK) (S : Subgroup E) (Φ : S →* RingAut KK) : Prop where
  le : S ≤ EU ⊓ Sv π N V
  cl : IsClosed (S : Set E)
  op : IsOpen ((S.map (Γ.subtype.comp π) : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p))
  sj : ∀ w : D, ∃ u : V, q u = w ∧ ((u : π.ker) : E) ∈ S
  semi : ∀ d : S, ProPCurveIsomorphisms.Semi p (π d : padicAbsGaloisGroup p) (Φ d : KK ≃+* KK)
  st : ∀ z : KK, IsOpen {d : S | Φ d z = z}
  eq : ∀ (u : V) (d : S), (d : E) = (u : π.ker) → Φ d = af (q u)

theorem tw_open (hπ : Continuous π) {S B : Subgroup E} (hS : IsClosed (S : Set E)) (hB : IsOpen (B : Set E))
    (ho : IsOpen ((S.map (Γ.subtype.comp π) : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p))) :
    IsOpen (((B ⊓ S).map (Γ.subtype.comp π) : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := by
  have hc : Continuous (Γ.subtype.comp π) := continuous_subtype_val.comp hπ
  have h1 : IsClosed (((B ⊓ S).map (Γ.subtype.comp π) : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := by
    rw [Subgroup.coe_map]
    exact (((B.isClosed_of_isOpen hB).inter hS).isCompact.image hc).isClosed
  have : Finite (E ⧸ B) := B.quotient_finite_of_isOpen hB
  have : Finite (padicAbsGaloisGroup p ⧸ S.map (Γ.subtype.comp π)) := Subgroup.quotient_finite_of_isOpen _ ho
  have h3 : (B ⊓ S).relIndex S ≠ 0 := by
    rw [Subgroup.inf_relIndex_right]
    exact fun h => B.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero h)
  have h4 : ((B ⊓ S).map (Γ.subtype.comp π)).relIndex (S.map (Γ.subtype.comp π)) ≠ 0 := by
    have h5 := Subgroup.index_map_dvd (H := (B ⊓ S).subgroupOf S) ((Γ.subtype.comp π).subgroupMap_surjective S)
    have h6 : ((B ⊓ S).subgroupOf S).map ((Γ.subtype.comp π).subgroupMap S) ≤
        ((B ⊓ S).map (Γ.subtype.comp π)).subgroupOf (S.map (Γ.subtype.comp π)) := by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩
    intro h
    exact h3 (Nat.eq_zero_of_zero_dvd (h ▸ (Subgroup.index_dvd_of_le h6).trans h5))
  have : ((B ⊓ S).map (Γ.subtype.comp π)).FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_mul_index (Subgroup.map_mono (inf_le_right : B ⊓ S ≤ S))]
    exact mul_ne_zero h4 Subgroup.index_ne_zero_of_finite⟩
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ h1

theorem tw_NE_closed {V : Subgroup π.ker} (hV : IsClosed (V : Set π.ker)) : IsClosed (MarkedGraphOfGroups.ExtensionNormaliser π V : Set E) := by
  have hc : ∀ v : π.ker, Continuous fun e : E => (MulAut.conjNormal e v : π.ker) := fun v =>
    Continuous.subtype_mk (f := fun e : E => e * v * e⁻¹) (by fun_prop) _
  have : (MarkedGraphOfGroups.ExtensionNormaliser π V : Set E) = ⋂ v ∈ V, ((fun e : E => (MulAut.conjNormal e v : π.ker)) ⁻¹' V ∩
      (fun e : E => (MulAut.conjNormal e⁻¹ v : π.ker)) ⁻¹' V) := by
    ext e
    simp only [SetLike.mem_coe, mem_extNormaliser_iff_conj_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun h v hv => ⟨h ▸ (conjNormal_mem_cE_iff π e).2 hv, (mem_cE_iff π).1 (h.symm ▸ hv)⟩, fun h => le_antisymm ?_ ?_⟩
    · rintro _ ⟨v, hv, rfl⟩; exact (h v hv).1
    · exact fun v hv => (mem_cE_iff π).2 (h v hv).2
  rw [this]
  exact isClosed_biInter fun v _ => (hV.preimage (hc v)).inter (hV.preimage ((hc v).comp continuous_inv))

variable {N V : Subgroup π.ker} {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D] {q : V →* D} {g1 n1 : ℕ} {y : Fin n1 → D}
  {X : Fin n1 → Subgroup π.ker} {EU : Subgroup E} {KK : Type} [Field KK] [Algebra (Qb p) KK]
variable {N2 V2 : Subgroup π.ker} {D2 : Type} [Group D2] [TopologicalSpace D2] [IsTopologicalGroup D2] [CompactSpace D2] [T2Space D2]
  [TotallyDisconnectedSpace D2] {q2 : V2 →* D2} {g2 n2 : ℕ} {y2 : Fin n2 → D2}
  {X2 : Fin n2 → Subgroup π.ker} {EU2 : Subgroup E} {KK2 : Type} [Field KK2] [Algebra (Qb p) KK2]

def vertexConjHom {e : E} (h : V2 = cE π e V) : V →* V2 :=
  ((MulAut.conjNormal e : MulAut π.ker).toMonoidHom.comp V.subtype).codRestrict V2 fun u => h ▸ (conjNormal_mem_cE_iff π e).2 u.2
theorem eq_vertexConjHom_of_coe_eq {e : E} (h : V2 = cE π e V) {u : V} {u2 : V2} (h2 : (u2 : π.ker) = MulAut.conjNormal e (u : π.ker)) :
    u2 = vertexConjHom h u := Subtype.ext h2
theorem vertexConjHom_surjective {e : E} (h : V2 = cE π e V) : Function.Surjective (vertexConjHom h) := by
  subst h
  rintro ⟨_, u, hu, rfl⟩
  exact ⟨⟨u, hu⟩, rfl⟩
theorem vertexMarkedQuotient.cpt (H : vertexMarkedQuotient x N V q g1 y X EU) : CompactSpace V :=
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p H.pc
  isCompact_iff_compactSpace.1 H.cl.isCompact
theorem vertexMarkedQuotient.isClosed_levelVertexStabiliser (H : vertexMarkedQuotient x N V q g1 y X EU) : IsClosed (Sv π N V : Set E) :=
  ((MarkedGraphOfGroups.ExtensionNormaliser π N).isClosed_of_isOpen H.no).inter (tw_NE_closed H.cl)

theorem tw_phi (H : vertexMarkedQuotient x N V q g1 y X EU) (H2 : vertexMarkedQuotient x N2 V2 q2 g2 y2 X2 EU2) {e : E} (hN : N2 = cE π e N)
    (hV : V2 = cE π e V) : ∃ φ : D ≃* D2, Continuous φ ∧ ∀ u : V, φ (q u) = q2 (vertexConjHom hV u) := by
  have := H.cpt
  have hk : ∀ u : V, q u = 1 ↔ q2 (vertexConjHom hV u) = 1 := fun u => by
    rw [H.ker, H2.ker, hN, ← cE_Op_comm]; exact (conjNormal_mem_cE_iff π e).symm
  obtain ⟨ψ, hψ⟩ := tw_lift H.qs (q2.comp (vertexConjHom hV)) fun u => (hk u).1
  have hb : Function.Bijective ψ := by
    refine ⟨(injective_iff_map_eq_one ψ).2 fun d hd => ?_, fun w => ?_⟩
    · obtain ⟨u, rfl⟩ := H.qs d
      exact (hk u).2 ((hψ u).symm.trans hd)
    · obtain ⟨u2, rfl⟩ := H2.qs w
      obtain ⟨u, rfl⟩ := vertexConjHom_surjective hV u2
      exact ⟨q u, hψ u⟩
  refine ⟨MulEquiv.ofBijective ψ hb, ?_, hψ⟩
  rw [(H.qc.isClosedMap.isQuotientMap H.qc H.qs).continuous_iff]
  have : (MulEquiv.ofBijective ψ hb) ∘ q = q2 ∘ vertexConjHom hV := funext hψ
  rw [this]
  exact H2.qc.comp (((continuous_conjNormal_ker₂ π e).comp continuous_subtype_val).subtype_mk _)

end
end AbsoluteGrothendieck.LevelTreeComparison.Tw
