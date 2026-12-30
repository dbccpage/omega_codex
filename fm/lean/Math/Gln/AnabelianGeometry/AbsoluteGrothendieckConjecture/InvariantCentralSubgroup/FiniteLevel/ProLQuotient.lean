import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.FiniteLevelStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.FiniteLevel.CentralSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.FiniteLevel.ActionKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.VertexKernelTriviality
noncomputable section
variable (l : ℕ) [Fact l.Prime]

theorem isOpen_map_subtype_comap {F G : Type} [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G]
    (A : OpenSubgroup F) (q : (A : Subgroup F) →* G) (hq : Continuous q) (M : Subgroup G)
    (hM : IsOpen (M : Set G)) :
    IsOpen (((M.comap q).map (A : Subgroup F).subtype : Subgroup F) : Set F) := by
  rw [Subgroup.coe_map]
  exact A.isOpen.isOpenMap_subtype_val _ (hM.preimage hq)

theorem mem_map_subtype_comap_iff {F G : Type} [Group F] [Group G] (A : Subgroup F) (q : A →* G) (M : Subgroup G) (f : F) :
    f ∈ (M.comap q).map A.subtype ↔ ∃ h : f ∈ A, q ⟨f, h⟩ ∈ M := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.2, hu⟩
  · rintro ⟨h, hu⟩
    exact ⟨⟨f, h⟩, hu, rfl⟩

theorem FormC_of (p : ℕ) [Fact p.Prime] (hH : SurfaceGroupHnnPresentation l) (hO : InvariantCentralNonProcyclic l) (hUp : ProfiniteSurfaceGroupLocal.Up_Cut)
    (hS : ProfiniteSurfaceLocalTheorem.Sur_Cut l) : CentralFormStatement p l := by
  intro F _ _ _ _ _ _ g α β hg hP hlp A Φ hΦ hΦp s B M0 hB hN0 hP0 hBn
  obtain ⟨⟨G, _, _, _, _, _, _, q, hq⟩, h2⟩ := hUp l F A A.isOpen
  obtain ⟨hpro, -, hfac, haut, -⟩ := h2 G q hq
  obtain ⟨a, b, hab⟩ := hS F g α β A G q hg hP A.isOpen hq
  have hs : Surf l (⊤ : Subgroup G) := ⟨_, a, b, hab⟩
  have hk : ∀ (φ : Φ) (u : (A : Subgroup F)), φ.1 u.1 ∈ (A : Subgroup F) :=
    fun φ u => ((hΦ φ.1 φ.2).2 u.1).2 u.2
  choose κ hκc hκ using fun φ : Φ => haut φ.1 (hΦ φ.1 φ.2).1 (hΦ φ.1 φ.2).2
  have hκ' : ∀ (φ : Φ) (u : (A : Subgroup F)), κ φ (q u) = q ⟨φ.1 u.1, hk φ u⟩ :=
    fun φ u => (hκ φ u ⟨φ.1 u.1, hk φ u⟩ rfl).symm
  let act : Φ →* MulAut G := MonoidHom.mk' κ fun φ ψ => MulEquiv.ext fun x => by
    obtain ⟨u, rfl⟩ := hq.2.1 x
    rw [MulAut.mul_apply, hκ', hκ', hκ']
    rfl
  have hact : ∀ (φ : Φ) (u : (A : Subgroup F)), act φ (q u) = q ⟨φ.1 u.1, hk φ u⟩ := hκ'
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_normal_not_dvd_index_acts_trivially l p hlp act (topologicallyFG_of_proP_surface l hH G hpro hs) hκc (by
    intro π t ht
    have ho : IsOpen ((t.ker : Subgroup G) : Set G) := ht.isOpen_fiber 1
    obtain ⟨j, c, hc, h⟩ := hΦp π.1 π.2 ⟨_, isOpen_map_subtype_comap A q hq.1 t.ker ho⟩ (by
      intro f hf
      exact ((mem_map_subtype_comap_iff (A : Subgroup F) q t.ker f).1 hf).1)
    refine ⟨j, fun x => ?_⟩
    obtain ⟨u, rfl⟩ := hq.2.1 x
    obtain ⟨h1, h3⟩ := (mem_map_subtype_comap_iff (A : Subgroup F) q t.ker ((π.1 ^ p ^ j) u.1 * (c * u.1 * c⁻¹)⁻¹)).1 (h u.1 u.2)
    have e : (⟨_, h1⟩ : (A : Subgroup F)) =
        ⟨(π ^ p ^ j).1 u.1, hk _ u⟩ * ((⟨c, hc⟩ : (A : Subgroup F)) * u * ⟨c, hc⟩⁻¹)⁻¹ := rfl
    rw [e, MonoidHom.mem_ker] at h3
    rw [hact]
    simp only [map_mul, map_inv] at h3
    rw [mul_inv_eq_one, mul_comm (t (q ⟨c, hc⟩)), mul_inv_cancel_right] at h3
    exact h3)
  let M' : Subgroup (A : Subgroup F) := (M0 : Subgroup F).subgroupOf A
  have hM' : M'.Normal := Subgroup.normal_subgroupOf_of_le_normalizer hN0.2
  have hM'o : IsOpen (M' : Set (A : Subgroup F)) := M0.isOpen.preimage continuous_subtype_val
  obtain ⟨e0, he0⟩ := hP0
  have hc0 : Nat.card ((A : Subgroup F) ⧸ M') = l ^ e0 := he0
  have : Finite ((A : Subgroup F) ⧸ M') :=
    Nat.finite_of_card_ne_zero (by rw [hc0]; exact pow_ne_zero _ (Fact.out : l.Prime).ne_zero)
  have : DiscreteTopology ((A : Subgroup F) ⧸ M') := QuotientGroup.discreteTopology hM'o
  obtain ⟨t, ht, htq⟩ := hfac _ (QuotientGroup.mk' M') (IsPGroup.of_card hc0)
    ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk)
  have hAc : CompactSpace (A : Subgroup F) := isCompact_iff_compactSpace.1 A.isClosed.isCompact
  obtain ⟨M1, C1, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hO G Φ act N (Fin s)
    (fun i => ((B i).subgroupOf A).map q) t.ker hpro hs hN1 hN2 hN3 hκc (by
      intro i
      constructor
      · rw [Subgroup.coe_map]
        exact (((hB i).2.preimage continuous_subtype_val).isCompact.image hq.1).isClosed
      · rintro ⟨x, hx⟩
        obtain ⟨z, rfl⟩ := hq.2.1 x
        refine hBn i ⟨z.1, z.2, fun y hy => ?_⟩
        have h1 : q ⟨y, (hB i).1 hy⟩ ∈ (Subgroup.zpowers (q z)).topologicalClosure := by
          rw [← hx]
          exact ⟨⟨y, (hB i).1 hy⟩, hy, rfl⟩
        have h3 : IsClosed (((Subgroup.zpowers (t (q z))).comap t : Subgroup G) : Set G) := by
          have h4 := ht ((Subgroup.zpowers (t (q z)) : Set _))ᶜ
          rw [Set.preimage_compl, isOpen_compl_iff] at h4
          exact h4
        have h5 := Subgroup.topologicalClosure_minimal (Subgroup.zpowers (q z))
          (Subgroup.zpowers_le.2 (Subgroup.mem_zpowers (t (q z)))) h3 h1
        obtain ⟨k, hk'⟩ := h5
        simp only [htq] at hk'
        rw [← map_zpow] at hk'
        have h6 : (z ^ k)⁻¹ * ⟨y, (hB i).1 hy⟩ ∈ M' := QuotientGroup.eq.1 hk'
        have h7 : (z.1 ^ k)⁻¹ * y ∈ (M0 : Subgroup F) := h6
        have e : y = z.1 ^ k * ((z.1 ^ k)⁻¹ * y) := by group
        rw [e]
        exact Subgroup.mul_mem_sup ⟨k, rfl⟩ h7) (ht.isOpen_fiber 1)
  have hl1 : ¬ C1 ≤ M1 := by
    intro h
    rw [Subgroup.relIndex_eq_one.2 h] at c5
    exact (Fact.out : l.Prime).one_lt.ne c5
  obtain ⟨y, hyC, hyM⟩ := SetLike.not_le_iff_exists.1 hl1
  obtain ⟨c, rfl⟩ := hq.2.1 y
  have hfw : ∀ (φ : Φ) (f : F), f ∈ (M1.comap q).map (A : Subgroup F).subtype →
      φ.1 f ∈ (M1.comap q).map (A : Subgroup F).subtype := by
    rintro φ _ ⟨u, hu, rfl⟩
    exact ⟨⟨φ.1 u.1, hk φ u⟩, by rw [SetLike.mem_coe, Subgroup.mem_comap, ← hact]; exact c7 φ _ hu, rfl⟩
  refine ⟨⟨_, isOpen_map_subtype_comap A q hq.1 M1 c1⟩, c.1, ⟨?_, ?_⟩, ?_, ?_, ?_, c.2, ?_, ?_, ?_, ?_, ?_⟩
  · exact Subgroup.map_subtype_le _
  · refine (Subgroup.normal_subgroupOf_iff_le_normalizer (Subgroup.map_subtype_le _)).1 ?_
    show (((M1.comap q).map (A : Subgroup F).subtype).comap (A : Subgroup F).subtype).Normal
    rw [Subgroup.comap_map_eq_self_of_injective (A : Subgroup F).subtype_injective]
    exact c2.comap q
  · obtain ⟨n, hn⟩ := hpro M1 c1 c2
    refine ⟨n, ?_⟩
    show (((M1.comap q).map (A : Subgroup F).subtype).comap (A : Subgroup F).subtype).index = _
    rw [Subgroup.comap_map_eq_self_of_injective (A : Subgroup F).subtype_injective,
      Subgroup.index_comap_of_surjective _ hq.2.1, hn]
  · rintro _ ⟨u, hu, rfl⟩
    have h1 : t (q u) = 1 := c4 (c3 hu)
    rw [htq] at h1
    exact (QuotientGroup.eq_one_iff u).1 h1
  · intro φ hφ f
    refine ⟨fun h => ?_, hfw ⟨φ, hφ⟩ f⟩
    have h1 := hfw ⟨φ, hφ⟩⁻¹ _ h
    have e : (⟨φ, hφ⟩⁻¹ : Φ).1 (φ f) = f := φ.symm_apply_apply f
    rw [e] at h1
    exact h1
  · intro h
    exact hyM ((mem_map_subtype_comap_iff (A : Subgroup F) q M1 c.1).1 h).2
  · refine ⟨c ^ l, ?_, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, map_pow, ← c5]
    exact Subgroup.pow_relIndex_mem M1 hyC
  · intro f hf
    refine ⟨⟨f, hf⟩ * c * ⟨f, hf⟩⁻¹ * c⁻¹, ?_, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap]
    simp only [map_mul, map_inv]
    exact c6 _ hyC _
  · intro φ hφ
    refine ⟨⟨φ c.1, hk ⟨φ, hφ⟩ c⟩ * c⁻¹, ?_, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, map_mul, map_inv, ← hact ⟨φ, hφ⟩ c]
    exact c8 _ _ hyC
  · intro i
    obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := c9 i 1 _ hyC
    have h1 : (c⁻¹ * u).1 ∈ (M1.comap q).map (A : Subgroup F).subtype :=
      ⟨c⁻¹ * u, by rw [SetLike.mem_coe, Subgroup.mem_comap]; simpa using h, rfl⟩
    have e : c.1 = u.1 * ((c⁻¹ * u).1)⁻¹ := by simp
    rw [e]
    exact Subgroup.mul_mem_sup hu (inv_mem h1)

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
