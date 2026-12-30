import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.CompactGroupQuotient

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem gr_up_ex (l : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] :
    ∃ (F1 : Type) (_ : Group F1) (_ : TopologicalSpace F1) (_ : IsTopologicalGroup F1) (_ : CompactSpace F1)
    (_ : T2Space F1) (_ : TotallyDisconnectedSpace F1) (q : G →* F1), gr_UP l q := by
  classical
  let S := {V : Subgroup G // V.Normal ∧ IsOpen (V : Set G) ∧ ∃ a : ℕ, V.index = l ^ a}
  have hN : ∀ V : S, (V.1).Normal := fun V => V.2.1
  have hD : ∀ V : S, DiscreteTopology (G ⧸ V.1) := fun V => QuotientGroup.discreteTopology V.2.2.1
  let Φ : G →* ((V : S) → G ⧸ V.1) := MonoidHom.pi fun V => QuotientGroup.mk' V.1
  have hΦ : Continuous Φ := continuous_pi fun V => QuotientGroup.continuous_mk
  haveI : CompactSpace Φ.range :=
    isCompact_iff_compactSpace.1 (by rw [MonoidHom.coe_range]; exact isCompact_range hΦ)
  refine ⟨Φ.range, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Φ.rangeRestrict, ⟨continuous_induced_rng.2 hΦ, Φ.rangeRestrict_surjective, fun u => ?_⟩⟩
  rw [← MonoidHom.mem_ker, MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker]
  constructor
  · intro h V hV ho ha
    have := congrFun h ⟨V, hV, ho, ha⟩
    change (QuotientGroup.mk' V u : G ⧸ V) = 1 at this
    exact (QuotientGroup.eq_one_iff u).1 this
  · intro h
    funext V
    show (QuotientGroup.mk' V.1 u : G ⧸ V.1) = 1
    exact (QuotientGroup.eq_one_iff u).2 (h V.1 V.2.1 V.2.2.1 V.2.2.2)

theorem gr_up_fac {l : ℕ} [Fact l.Prime] {G F1 : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Group F1] [TopologicalSpace F1] [T2Space F1] (q : G →* F1) (hq : gr_UP l q)
    (P : Type) [Group P] [Finite P] (t : G →* P) (hP : IsPGroup l P) (ht : IsLocallyConstant t) :
    ∃ t' : F1 →* P, IsLocallyConstant t' ∧ ∀ u : G, t' (q u) = t u := by
  have hk : ∀ u : G, q u = 1 → t u = 1 := by
    intro u hu
    have h1 := (hq.2.2 u).1 hu t.ker inferInstance (by
      have : ((t.ker : Subgroup G) : Set G) = t ⁻¹' {1} := by ext; simp
      rw [this]; exact ht.isOpen_fiber 1)
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 (hP.to_subgroup t.range)
    exact h1 ⟨n, by rw [Subgroup.index_ker, hn]⟩
  obtain ⟨t', ht'⟩ := gr_lift q hq.2.1 t hk
  refine ⟨t', fun s => ?_, ht'⟩
  have hcl : IsClosed (t ⁻¹' sᶜ) := by rw [Set.preimage_compl]; exact (ht s).isClosed_compl
  have he : t' ⁻¹' s = (q '' (t ⁻¹' sᶜ))ᶜ := by
    ext y
    obtain ⟨x, rfl⟩ := hq.2.1 y
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image]
    constructor
    · rintro h ⟨z, hz, hzx⟩
      exact hz (by rw [← ht' z, hzx]; exact h)
    · intro h
      by_contra h'
      exact h ⟨x, by rw [← ht' x]; exact h', rfl⟩
  rw [he]
  exact ((hcl.isCompact.image hq.1).isClosed).isOpen_compl

theorem gr_up_ker {l : ℕ} {G F1 : Type} [Group G] [TopologicalSpace G] [Group F1] [TopologicalSpace F1]
    (q : G →* F1) (hq : gr_UP l q) (φ : G →* G) (hφ : Continuous φ) (hs : Function.Surjective φ) (u : G)
    (hu : q u = 1) : q (φ u) = 1 := by
  refine (hq.2.2 _).2 fun V hV ho ⟨a, ha⟩ => ?_
  have := (hq.2.2 u).1 hu (V.comap φ) (hV.comap φ) (ho.preimage hφ)
    ⟨a, by rw [Subgroup.index_comap_of_surjective V hs, ha]⟩
  exact this

theorem gr_up_aut {l : ℕ} {G F1 : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [Group F1] [TopologicalSpace F1] [CompactSpace F1] [T2Space F1]
    (q : G →* F1) (hq : gr_UP l q) (φ : G ≃* G) (hφ : Continuous φ) :
    ∃ κ : MulAut F1, Continuous κ ∧ ∀ u : G, q (φ u) = κ (q u) := by
  let h0 : G ≃ₜ G := Continuous.homeoOfEquivCompactToT2 (f := φ.toEquiv) hφ
  have hφ' : Continuous φ.symm := h0.symm.continuous
  obtain ⟨a, ha⟩ := gr_lift q hq.2.1 (q.comp φ.toMonoidHom)
    fun u hu => gr_up_ker q hq φ.toMonoidHom hφ φ.surjective u hu
  obtain ⟨b, hb⟩ := gr_lift q hq.2.1 (q.comp φ.symm.toMonoidHom)
    fun u hu => gr_up_ker q hq φ.symm.toMonoidHom hφ' φ.symm.surjective u hu
  have hab : ∀ y : F1, a (b y) = y := by
    intro y; obtain ⟨x, rfl⟩ := hq.2.1 y
    rw [hb x]; simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
    rw [ha]; simp
  have hba : ∀ y : F1, b (a y) = y := by
    intro y; obtain ⟨x, rfl⟩ := hq.2.1 y
    rw [ha x]; simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
    rw [hb]; simp
  have hQ : Topology.IsQuotientMap q := (hq.1.isClosedMap).isQuotientMap hq.1 hq.2.1
  refine ⟨{ toFun := a, invFun := b, left_inv := hba, right_inv := hab, map_mul' := a.map_mul }, ?_, fun u => ?_⟩
  · show Continuous a
    rw [hQ.continuous_iff]
    have : (a ∘ q) = q ∘ φ := funext fun u => by simpa using ha u
    rw [this]; exact hq.1.comp hφ
  · show q (φ u) = a (q u)
    rw [ha]; rfl

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
