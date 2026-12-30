import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.NodalSurfaceGroup (nl IsInertiaCyclotomicSurfaceExtension IsCyclotomicSurfaceExtension HasNode Circ)
noncomputable section

theorem exists_continuous_section₂ {E G R : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [Group G] [TopologicalSpace G] [T2Space G] [Ring R] [TopologicalSpace R] [T2Space R]
    (pr : E →* G) (hpr : Continuous pr) (B : Subgroup E) (hB : IsClosed (B : Set E)) (κ : B → R) (χ : B → R)
    (hκ : Continuous κ) (h1 : ∀ b b' : B, κ (b * b') = κ b + χ b * κ b') (h2 : ∀ d : B, pr d = 1 → χ d = 1)
    (h3 : ∀ a : R, ∃ d : B, pr d = 1 ∧ κ d = a) (h4 : ∀ d : B, pr d = 1 → κ d = 0 → d = 1) :
    ∃ s : B.map pr →* E, Continuous s ∧ ∀ σ : B.map pr, pr (s σ) = σ ∧ s σ ∈ B := by
  have h0 : κ 1 = 0 := by
    have := h1 1 1
    rw [mul_one, h2 1 (map_one pr), one_mul] at this
    simpa using this
  let K : Subgroup B :=
    { carrier := {b | κ b = 0}
      one_mem' := h0
      mul_mem' := fun {a b} (ha : κ a = 0) (hb : κ b = 0) => by
        show κ (a * b) = 0
        rw [h1, ha, hb, mul_zero, add_zero]
      inv_mem' := fun {a} (ha : κ a = 0) => by
        have := h1 a⁻¹ a
        rw [inv_mul_cancel, h0, ha, mul_zero, add_zero] at this
        exact this.symm }
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isClosed_eq hκ continuous_const).isCompact
  let j : K →* E := B.subtype.comp K.subtype
  have hj : Continuous j := continuous_subtype_val.comp continuous_subtype_val
  let f : K →* B.map pr := (pr.comp j).codRestrict _ fun x => ⟨x.1.1, x.1.2, rfl⟩
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_one f).2 fun x hx => Subtype.ext (h4 x.1 (congrArg Subtype.val hx) x.2), ?_⟩
    rintro ⟨_, b, hb, rfl⟩
    obtain ⟨d, d1, d2⟩ := h3 (-κ ⟨b, hb⟩)
    refine ⟨⟨d * ⟨b, hb⟩, ?_⟩, Subtype.ext ?_⟩
    · show κ (d * ⟨b, hb⟩) = 0
      rw [h1, h2 d d1, d2, one_mul, neg_add_cancel]
    · show pr (d * b) = pr b
      rw [map_mul, d1, one_mul]
  let φ := MulEquiv.ofBijective f hf
  have hc : Continuous φ.toEquiv := (hpr.comp hj).subtype_mk _
  refine ⟨j.comp φ.symm.toMonoidHom, hj.comp hc.continuous_symm_of_equiv_compact_to_t2, fun σ =>
    ⟨congrArg Subtype.val (φ.apply_symm_apply σ), (φ.symm σ).1.2⟩⟩

variable (p : ℕ) [Fact p.Prime]

theorem nodeGivesCircleWithSection_of_hypotheses (hN : NodalTheoremClosed p) (hS : Stab_Cut p) (hK : KummerCocycleProperties p) : NodeGivesCircleWithSection p := by
  intro hp Γ E _ _ _ _ _ _ π g a b hH hn
  refine ⟨inertiaHypotheses_of_closedHypotheses hH, ?_⟩
  obtain ⟨ε, hε⟩ := CurveSurfaceGroup.exists_compatible_primitiveRoots p (AbsoluteGrothendieck.L0.Qb p)
  obtain ⟨k, G, hk, hG, -, hNo, -, -, -, -, C, h, hC⟩ := hN hp Γ E π g a b ε hH hn hε
  obtain ⟨-, -, s1, -, -, s2, s3, -⟩ := hS hp Γ E π g a b k G hH hG hNo
  let c : GraphFlag k 0 := Sum.inl (⟨0, hk⟩, true)
  obtain ⟨t1, t2, t3, t4, t5, t6, -⟩ := s3 c
  obtain ⟨⟨s, hs⟩, ⟨O, o, -⟩, K⟩ := flag_kummer_cocycle hK hS hp hH hG hNo hε hC (v := G.vx c) ⟨c, rfl⟩
  obtain ⟨k1, K⟩ := K O o
  obtain ⟨⟨κ, hκ⟩, K⟩ := K s hs
  obtain ⟨k2, k3, k4, -⟩ := K κ hκ
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have := compactSpace_vertexGroup hH hG (G.vx c)
  have hP := ProPTreeDecomposition.VertexGroupAction.proP_subgroup_of_proP p hH.2.2.2.1 (G.D (G.vx c))
  obtain ⟨σ, hσ, hσ'⟩ := exists_continuous_section₂ (Γ.subtype.comp π) (continuous_subtype_val.comp hH.2.1) (St G c) t1
    (fun e => κ ⟨e, t2 e.2⟩) (fun e => chE π e)
    (k2.comp_continuous (continuous_subtype_val.subtype_mk _) fun e => (k1 _).2 e.2)
    (fun e e' => k3 ⟨e, t2 e.2⟩ ⟨e', t2 e'.2⟩ ((k1 _).2 e.2) ((k1 _).2 e'.2))
    (fun d hd => by
      have : ((π d : Γ) : padicAbsGaloisGroup p) = 1 := hd
      simp only [chE, this, map_one, Units.val_one])
    (fun u => by
      obtain ⟨w, hw⟩ := exists_padicPower hP (yAt G _ ⟨c, rfl⟩) (h (G.vx c) * u)
      have hm : ((w : π.ker) : E) ∈ St G c ⊓ π.ker := t4 ▸ ⟨w, (as_cyc_D hH hG ⟨c, rfl⟩ w).1 (power_mem_aux hw), rfl⟩
      exact ⟨⟨_, hm.1⟩, congrArg Subtype.val hm.2, (h (G.vx c)).mul_right_inj.1 (k4 _ w hw)⟩)
    (fun d hd h0 => by
      have hd' : (d : E) ∈ π.ker := Subtype.ext hd
      obtain ⟨w, hw, e⟩ : (d : E) ∈ (G.D (G.vx c)).map π.ker.subtype := (s2 _).2.2 ▸ ⟨t2 d.2, hd'⟩
      obtain ⟨w', hw', e'⟩ : (d : E) ∈ (Cyc (G.y c)).map π.ker.subtype := t4 ▸ ⟨d.2, hd'⟩
      obtain rfl : w' = w := Subtype.ext (e'.trans e.symm)
      obtain ⟨u, hu⟩ := exists_padicPower_of_mem_cyc hP ((as_cyc_D hH hG ⟨c, rfl⟩ ⟨w', hw⟩).2 hw')
      have h5 := k4 u _ hu
      rw [show inc G _ ⟨w', hw⟩ = ⟨d, t2 d.2⟩ from Subtype.ext e, h0, mul_zero] at h5
      subst h5
      obtain ⟨f, -, -, hf⟩ := hu
      rw [ofAdd_zero, map_one] at hf
      exact Subtype.ext (e.symm.trans (congrArg (fun z : G.D (G.vx c) => ((z : π.ker) : E)) hf.symm)))
  refine ⟨G.y c, _, σ, t5, ?_, hσ, fun τ => ⟨(hσ' τ).1, ?_⟩⟩
  · rw [← Subgroup.map_map, t3, Subgroup.coe_map]
    refine hH.1.isOpenMap_subtype_val _ ?_
    have := Subgroup.quotient_finite_of_isOpen _ s1
    have : ((E1 G).map π).FiniteIndex := ⟨fun h => Subgroup.index_ne_zero_of_finite (H := E1 G)
      (eq_zero_of_zero_dvd (h.symm.dvd.trans (Subgroup.index_map_dvd (E1 G) hH.2.2.1)))⟩
    refine Subgroup.isOpen_of_isClosed_of_finiteIndex (G := Γ) ((E1 G).map π) ?_
    exact (((E1 G).isClosed_of_isOpen s1).isCompact.image hH.2.1).isClosed
  · have e : chG p τ = chE π (σ τ) := by rw [← (hσ' τ).1]; rfl
    rw [e]
    exact t6 _ (hσ' τ).2

end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal
