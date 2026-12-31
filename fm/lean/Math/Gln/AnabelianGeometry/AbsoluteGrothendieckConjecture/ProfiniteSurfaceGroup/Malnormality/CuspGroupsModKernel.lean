import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.TowerChain.Chain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.MarkingAndOrbits

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers.CP

theorem self_mem_procyclic {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (a : G) : a ∈ Cyc a :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers a)

theorem procyclic_le_of_isClosed₄ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {a : G} {W : Subgroup G}
    (hW : IsClosed (W : Set G)) (ha : a ∈ W) : Cyc a ≤ W :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 ha) hW

theorem procyclic_map_of_continuous {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (φ : G →* H) (hφ : Continuous φ) (a : G) :
    (Cyc a).map φ = Cyc (φ a) := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    exact procyclic_le_of_isClosed₄ ((Subgroup.isClosed_topologicalClosure _).preimage hφ) (self_mem_procyclic (φ a))
  · refine procyclic_le_of_isClosed₄ ?_ ⟨a, self_mem_procyclic a, rfl⟩
    rw [Subgroup.coe_map]
    exact (((Subgroup.isClosed_topologicalClosure _).isCompact).image hφ).isClosed

theorem mem_sup_iff_mulAut_mem_sup {G : Type} [Group G] (ψ : MulAut G) (A A' N : Subgroup G) [N.Normal]
    (hA : ∀ z : G, z ∈ A ↔ ψ z ∈ A') (hN : ∀ z : G, z ∈ N ↔ ψ z ∈ N) (w : G) : w ∈ A ⊔ N ↔ ψ w ∈ A' ⊔ N := by
  rw [Subgroup.mem_sup_of_normal_right, Subgroup.mem_sup_of_normal_right]
  constructor
  · rintro ⟨a, ha, m, hm, rfl⟩
    exact ⟨_, (hA a).1 ha, _, (hN m).1 hm, (map_mul ψ a m).symm⟩
  · rintro ⟨a, ha, m, hm, h⟩
    refine ⟨ψ.symm a, (hA _).2 (by simpa using ha), ψ.symm m, (hN _).2 (by simpa using hm), ?_⟩
    rw [← map_mul, h, MulEquiv.symm_apply_apply]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1]
  [T2Space F1] [TotallyDisconnectedSpace F1] {U : Subgroup F} {q : U →* F1}

theorem mem_procyclic_conj_sup_iff (N : Subgroup F) [hN : N.Normal] (s a w : F) :
    w ∈ Cyc (s * a * s⁻¹) ⊔ N ↔ s⁻¹ * w * s ∈ Cyc a ⊔ N := by
  have h := mem_sup_iff_mulAut_mem_sup (MulAut.conj s⁻¹) (Cyc (s * a * s⁻¹)) (Cyc a) N (fun z => by simpa using mem_cyc_conj_iff_conj_mem_cyc s a z)
    (fun z => ⟨fun hz => hN.conj_mem z hz s⁻¹, fun hz => by simpa [mul_assoc] using hN.conj_mem _ hz s⟩) w
  simpa using h

omit [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1] [TotallyDisconnectedSpace F1] in
theorem coe_mem_quotientKernel_iff (u : U) : (u : F) ∈ QuotientKernel q ↔ q u = 1 :=
  ⟨fun ⟨v, hv, h⟩ => by rw [← show v = u from Subtype.ext h]; exact hv, fun h => ⟨u, h, rfl⟩⟩

omit [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1] [TotallyDisconnectedSpace F1] in
theorem quotientKernel_le : QuotientKernel q ≤ U := Subgroup.map_subtype_le _

omit [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1] [TotallyDisconnectedSpace F1] in
theorem mem_quotientKernel_iff_mulAut_mem (ψ : MulAut F) (κ : MulAut F1) (h1 : ∀ f : F, ψ f ∈ U ↔ f ∈ U)
    (h2 : ∀ u u' : U, (u' : F) = ψ u → q u' = κ (q u)) (z : F) : z ∈ QuotientKernel q ↔ ψ z ∈ QuotientKernel q := by
  constructor
  · intro hz
    have hU := quotientKernel_le hz
    refine (coe_mem_quotientKernel_iff ⟨_, (h1 z).2 hU⟩).2 ?_
    rw [h2 ⟨z, hU⟩ _ rfl, (coe_mem_quotientKernel_iff ⟨z, hU⟩).1 hz, map_one]
  · intro hz
    have hU := quotientKernel_le hz
    refine (coe_mem_quotientKernel_iff ⟨_, (h1 z).1 hU⟩).2 (κ.injective ?_)
    rw [← h2 ⟨z, (h1 z).1 hU⟩ ⟨_, hU⟩ rfl, map_one]
    exact (coe_mem_quotientKernel_iff ⟨_, hU⟩).1 hz

theorem procyclic_cuspElement_eq_inf (hU : IsOpen (U : Set F)) (t z : F) : Cyc (cu U t z) = Cyc (t * z * t⁻¹) ⊓ U := by
  have : Finite (F ⧸ U) := U.quotient_finite_of_isOpen hU
  rw [cu, ← relIndex_cyc_eq_relIndex_zpowers _ U hU]
  exact cyc_pow_relIndex_eq_cyc_inf U hU _

theorem cu_mem_of_isOpen (hU : IsOpen (U : Set F)) (t z : F) : cu U t z ∈ U := ((procyclic_cuspElement_eq_inf hU t z).le (self_mem_procyclic _)).2

theorem map_mem_procyclic_cuspElement_iff [(QuotientKernel q).Normal] (hU : IsOpen (U : Set F)) (hq : Continuous q) (t z : F) (u : U) :
    q u ∈ Cyc (q ⟨cu U t z, cu_mem_of_isOpen hU t z⟩) ↔ (u : F) ∈ Cyc (t * z * t⁻¹) ⊔ QuotientKernel q := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  have h1 := procyclic_map_of_continuous U.subtype continuous_subtype_val ⟨cu U t z, cu_mem_of_isOpen hU t z⟩
  have h2 : (Cyc (⟨cu U t z, cu_mem_of_isOpen hU t z⟩ : U)).map U.subtype = Cyc (t * z * t⁻¹) ⊓ U := h1.trans (procyclic_cuspElement_eq_inf hU t z)
  rw [← procyclic_map_of_continuous q hq, Subgroup.mem_sup_of_normal_right]
  constructor
  · rintro ⟨d, hd, h⟩
    refine ⟨d, (h2.le ⟨d, hd, rfl⟩).1, ((d⁻¹ * u : U) : F), (coe_mem_quotientKernel_iff _).2 ?_, by simp⟩
    rw [map_mul, map_inv, h, inv_mul_cancel]
  · rintro ⟨w, hw, m, hm, h⟩
    have hmU := quotientKernel_le hm
    have hwU : w ∈ U := by
      rw [eq_mul_inv_of_mul_eq h]
      exact U.mul_mem u.2 (U.inv_mem hmU)
    obtain ⟨d, hd, rfl⟩ := h2.ge ⟨hw, hwU⟩
    refine ⟨d, hd, ?_⟩
    rw [show u = d * ⟨m, hmU⟩ from Subtype.ext h.symm, map_mul, (coe_mem_quotientKernel_iff ⟨m, hmU⟩).1 hm, mul_one]

variable {n n1 : ℕ} {x : Fin n → F} {y : Fin n1 → F1} {cb : Fin n1 → Fin n} {tb : Fin n1 → F}

theorem map_mem_procyclic_image_iff [(QuotientKernel q).Normal] (hU : IsOpen (U : Set F)) (hq : Continuous q) (hI : Img x q cb tb y) (b : Fin n1) (u : U) :
    q u ∈ Cyc (y b) ↔ (u : F) ∈ Cyc (tb b * x (cb b) * (tb b)⁻¹) ⊔ QuotientKernel q := by
  rw [← hI b ⟨_, cu_mem_of_isOpen hU _ _⟩ rfl]
  exact map_mem_procyclic_cuspElement_iff hU hq _ _ u

theorem map_mem_procyclic_conj_image_iff [(QuotientKernel q).Normal] (hU : IsOpen (U : Set F)) (hq : Continuous q) (hI : Img x q cb tb y) (b : Fin n1) (u : U)
    {z : F} (hz : z ∈ Cyc (x (cb b))) (v : U) : q v ∈ Cyc (q u * y b * (q u)⁻¹) ↔
      (v : F) ∈ Cyc ((u * tb b * z) * x (cb b) * (u * tb b * z)⁻¹) ⊔ QuotientKernel q := by
  have hc := mul_comm_of_mem_cyc₃ (x (cb b)) hz (self_mem_procyclic _)
  have e1 : (u * tb b * z) * x (cb b) * (u * tb b * z)⁻¹ = u * (tb b * x (cb b) * (tb b)⁻¹) * (u : F)⁻¹ := by
    calc (u * tb b * z) * x (cb b) * (u * tb b * z)⁻¹ = u * tb b * (z * x (cb b)) * (u * tb b * z)⁻¹ := by group
      _ = _ := by rw [hc]; group
  rw [e1, mem_procyclic_conj_sup_iff, mem_cyc_conj_iff_conj_mem_cyc, ← map_inv, ← map_mul, ← map_mul, map_mem_procyclic_image_iff hU hq hI]
  rfl

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
