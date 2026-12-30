import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Coverings.CuspTuples
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open Topology Filter AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (cu PreAll)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups yG)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (procyclic_le_of_isClosed₄ self_mem_procyclic procyclic_map_of_continuous)
noncomputable section

variable {F Q : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group Q]

theorem vertexGroup_covering_cyc_eq [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {k n : ℕ} {G : CuspidalGraphOfGroups F k n} {x : Fin n → F}
    (hS : HasHyperbolicVertexGroups G x) (π : F →* Q) (hπ : IsLocallyConstant π) (N : Subgroup F) (hN : ∀ g : F, g ∈ N ↔ π g = 1)
    (v : Fin (G.r + 1)) (hv : 1 ≤ G.nv v) :
    ∃ (n1 g1 : ℕ) (cf : Fin n1 → GraphFlag k n) (tb : Fin n1 → F), (∀ c : Fin n1, G.vx (cf c) = v ∧ tb c ∈ G.D v) ∧
      (∀ b : GraphFlag k n, G.vx b = v → ∀ d ∈ G.D v, ∃! c : Fin n1, cf c = b ∧ ∃ u ∈ N, ∃ z ∈ Cyc (G.y b), d = u * tb c * z) ∧
      3 ≤ 2 * g1 + n1 ∧ ∀ (D' : Subgroup N) (f : F), (∀ d : N, d ∈ D' ↔ f⁻¹ * d * f ∈ G.D v) →
        ∃ (α β : Fin g1 → D') (z : Fin n1 → D'), PreAll α β z ∧ ∀ y : Fin n1 → D',
          (∀ c : Fin n1, ((y c : N) : F) = f * tb c * G.y (cf c) ^ orderOf (π (G.y (cf c))) * (f * tb c)⁻¹) →
          Cyc y = Cyc z := by
  obtain ⟨s1, s2, s3, s4⟩ := hS.1 v
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 s1.isCompact
  have hπ' : IsLocallyConstant (π.comp (G.D v).subtype) := hπ.comp_continuous continuous_subtype_val
  have hU : IsOpen ((π.comp (G.D v).subtype).ker : Set (G.D v)) := hπ'.isOpen_fiber 1
  have hF := Subgroup.quotient_finite_of_isOpen _ hU
  obtain ⟨n1, cb, t0, hL⟩ := exists_double_coset_representatives (fun c => Cyc (G.z v c)) (π.comp (G.D v).subtype).ker
  obtain ⟨g1, α, β, z, hC, hP, hg⟩ := CurveGroupType.openSubgroupHasType_holds (G.D v) _ _ _ _ _ _ n1 cb t0 hv s3 hU hL
  choose u hu using hC
  have a1 : yG G v ∈ Cyc (G.z v) := by rw [← s4]; exact self_mem_procyclic _
  have a2 : G.z v ∈ Cyc (yG G v) := by rw [s4]; exact self_mem_procyclic _
  have b1 : ∀ c, yG G v c ∈ Cyc (G.z v c) := tuple_apply_mem_procyclic a1
  have b2 : ∀ c, G.z v c ∈ Cyc (yG G v c) := tuple_apply_mem_procyclic a2
  have b3 : ∀ c, Cyc (G.y (G.ev v c).1) = (Cyc (G.z v c)).map (G.D v).subtype := fun c => by
    rw [cyc_eq_of_mem_of_mem (b1 c) (b2 c), procyclic_map_of_continuous _ continuous_subtype_val]; rfl
  refine ⟨n1, g1, fun c => (G.ev v (cb c)).1, fun c => ((u c : G.D v) * t0 c : G.D v),
    fun c => ⟨(G.ev v (cb c)).2, SetLike.coe_mem _⟩, fun b hb d hd => ?_, ?_, fun D' f hD => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, (G.ev v j).1 = b := ⟨(G.ev v).symm ⟨b, hb⟩, by simp⟩
    refine (existsUnique_congr fun c => and_congr ⟨fun e => by rw [e], fun e => (G.ev v).injective (Subtype.ext e)⟩
      ⟨?_, ?_⟩).1 (hL j ⟨d, hd⟩)
    · rintro ⟨a, ha, w, hw, e⟩
      exact ⟨(a * (u c : G.D v)⁻¹ : G.D v), (hN _).2 (mul_mem ha (inv_mem (u c).2)), w, by rw [b3]; exact ⟨w, hw, rfl⟩,
        by simpa [mul_assoc] using congrArg Subtype.val e⟩
    · rintro ⟨a, ha, w, hw, e⟩
      rw [b3] at hw
      obtain ⟨w, hw, rfl⟩ := hw
      have ea : a = ((⟨d, hd⟩ * w⁻¹ * ((u c : G.D v) * t0 c)⁻¹ : G.D v) : F) := by simp [e, mul_assoc]
      refine ⟨⟨d, hd⟩ * w⁻¹ * ((u c : G.D v) * t0 c)⁻¹ * u c, mul_mem ?_ (u c).2, w, hw, by group⟩
      rw [ea] at ha
      exact (hN _).1 ha
  · have i1 : 1 ≤ (π.comp (G.D v).subtype).ker.index := Nat.one_le_iff_ne_zero.2 Subgroup.index_ne_zero_of_finite
    have i2 : (1 : ℤ) ≤ 2 * (G.gv v : ℤ) - 2 + G.nv v := by omega
    have i3 := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 i1 : (1 : ℤ) ≤ _) i2
    omega
  · obtain ⟨κ, k1, k2, k3⟩ := exists_conj_mulEquiv_ker_comp_subtype π N (G.D v) hN D' f hD
    refine ⟨_, _, _, presentation_map_of_continuous_equiv κ k1 k2 hP, fun y hy => ?_⟩
    have hj : IsInducing (N.subtype.comp D'.subtype) := IsInducing.subtypeVal.comp IsInducing.subtypeVal
    have e2 : ∀ c : Fin n1, (N.subtype.comp D'.subtype) (κ (z c)) = f * ((u c : G.D v) * t0 c : G.D v) *
        (G.D v).subtype (G.z v (cb c)) ^ orderOf (π (G.y (G.ev v (cb c)).1)) *
        (f * ((u c : G.D v) * t0 c : G.D v))⁻¹ := fun c => by
      change ((κ (z c) : N) : F) = _
      rw [k3, hu, cu_ker_eq_conj_pow_orderOf, orderOf_map_eq_of_mem_cyc _ hπ' (b1 (cb c)) (b2 (cb c))]
      simp [yG, mul_assoc]
    have e1 : ∀ c : Fin n1, (N.subtype.comp D'.subtype) (y c) = f * ((u c : G.D v) * t0 c : G.D v) *
        (G.D v).subtype (yG G v (cb c)) ^ orderOf (π (G.y (G.ev v (cb c)).1)) *
        (f * ((u c : G.D v) * t0 c : G.D v))⁻¹ := hy
    exact cyc_eq_of_mem_of_mem (cusp_tuple_mem_procyclic_of_pow (G.D v).subtype continuous_subtype_val _ hj cb _ _ a2 e2 e1)
      (cusp_tuple_mem_procyclic_of_pow (G.D v).subtype continuous_subtype_val _ hj cb _ _ a1 e1 e2)

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
