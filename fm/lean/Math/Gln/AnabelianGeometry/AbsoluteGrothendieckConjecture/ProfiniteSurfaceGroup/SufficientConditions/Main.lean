import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.SufficientConditions.QuotientMarking
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.SufficientConditions.OpenSubgroup

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
variable (p : ℕ) [Fact p.Prime]

theorem weakHypothesesSuffice_of_quotientType (hUp : Up_Cut) (hT : OpenSubgroupProPQuotientType p) (hZ : PuncturedLineInertia.ProPPadicPowers p) :
    WeakStatement p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x U _ hπ _ h1 h3 hP hMk hN hH
  obtain ⟨EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, n1, y0, cb, tb0, hQ, hL0, hI0, hW, hS0⟩ := hH
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := hQ
  have := TowerChain.as_cpt p hπ
  have := TowerChain.as_cpt p q4
  obtain ⟨hpro, g1, α1, β1, y, u, hL, hI, hM, -⟩ := (hT π.ker g n α β x U h1 h3 hP hN.1).2.2 π1.ker q n1 cb tb0 q10 hL0
  obtain ⟨-, -, -, u4, -⟩ := (hUp p π.ker U hN.1).2 π1.ker q q10
  have hNn : (QuotientKernel q).Normal := ⟨fun m hm f => by
    obtain ⟨κ, -, hκ⟩ := u4 (MulAut.conjNormal (f : E)) (TowerChain.as_cont p π _) (TowerChain.as_iff p hN _)
    have h := (mem_quotientKernel_iff_mulAut_mem _ κ (TowerChain.as_iff p hN _) hκ m).1 hm
    rwa [show MulAut.conjNormal (f : E) m = f * m * f⁻¹ from Subtype.ext (by simp)] at h⟩
  have hcy : ∀ (b : Fin n1) (w : π1.ker), w ∈ Cyc (y b) ↔ w ∈ Cyc (q (u b) * y0 b * (q (u b))⁻¹) := fun b w => by
    obtain ⟨v, rfl⟩ := q10.2.1 w
    rw [map_mem_procyclic_image_iff hN.1 q10.1 hI, map_mem_procyclic_conj_image_iff hN.1 q10.1 hI0 b (u b) (one_mem _), mul_one]
  have hS : ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π1 y := fun c hc hn => hS0 c hc fun ⟨b, t, ht⟩ => hn ⟨b, t * (q (u b))⁻¹, by
    rw [mem_cyc_conj_iff_conj_mem_cyc, hcy, mem_cyc_conj_iff_conj_mem_cyc]
    simpa [mul_assoc] using (mem_cyc_conj_iff_conj_mem_cyc _ _ _).1 ht⟩
  have hy : ∀ b : Fin n1, y b ≠ 1 := fun b => (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max p hp hpro hM b).1
  let C : Set E1 := ⋃ b : Fin n1, ⋃ b' : Fin n1, ⋃ _ : b' ≠ b,
    {e : E1 | ∃ t : π1.ker, MulAut.conjNormal e (y b) ∈ Cyc (t * y b' * t⁻¹)}
  have hC : IsClosed C := by
    refine isClosed_iUnion_of_finite fun b => isClosed_iUnion_of_finite fun b' => isClosed_iUnion_of_finite fun _ => ?_
    have k1 : IsCompact ((fun a : π1.ker × π1.ker => a.1 * a.2 * a.1⁻¹) '' (Set.univ ×ˢ (Cyc (y b') : Set π1.ker))) :=
      (isCompact_univ.prod (Subgroup.isClosed_topologicalClosure _).isCompact).image (by fun_prop)
    have k2 : Continuous fun e : E1 => (MulAut.conjNormal e (y b) : π1.ker) := by
      refine continuous_induced_rng.2 ?_
      change Continuous fun e : E1 => e * (y b : E1) * e⁻¹
      fun_prop
    convert k1.isClosed.preimage k2 using 1
    ext e
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨(t, _), ⟨trivial, (mem_cyc_conj_iff_conj_mem_cyc _ _ _).1 ht⟩, by simp [mul_assoc]⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, h⟩
      refine ⟨t, (mem_cyc_conj_iff_conj_mem_cyc _ _ _).2 ?_⟩
      rw [← show t * w * t⁻¹ = MulAut.conjNormal e (y b) from h]
      simpa [mul_assoc] using hw
  let pr : E1 →* padicAbsGaloisGroup p := Γ1.subtype.comp π1
  have hpr : Continuous pr := continuous_subtype_val.comp q4
  obtain ⟨W0, hW0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hC.isCompact.image hpr).isClosed.isOpen_compl (by
      rintro ⟨e, he, h⟩
      simp only [C, Set.mem_iUnion] at he
      obtain ⟨b, b', hb, t, ht⟩ := he
      let f : π1.ker := ⟨e, Subtype.ext h⟩
      rw [show MulAut.conjNormal e (y b) = f * y b * f⁻¹ from Subtype.ext (by simp [f])] at ht
      exact hb (cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p hp hpro hM b' b t f _ (by simpa using hy b) ht (self_mem_procyclic _)).1)
  let W : Subgroup (padicAbsGaloisGroup p) := W0.toSubgroup
  have hWo : IsOpen (W : Set (padicAbsGaloisGroup p)) := W0.isOpen
  let H : Subgroup E1 := W.comap pr
  have hHo : IsOpen (H : Set E1) := hWo.preimage hpr
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hHo).isCompact
  let π2 : H →* (Γ1 ⊓ W : Subgroup (padicAbsGaloisGroup p)) :=
    (pr.comp H.subtype).codRestrict _ fun e => ⟨(π1 e).2, e.2⟩
  have hπ2 : Continuous π2 := (hpr.comp continuous_subtype_val).subtype_mk _
  have := TowerChain.as_cpt p hπ2
  let φ : π2.ker ≃* π1.ker :=
    { toFun := fun v => ⟨(v : H), Subtype.ext (show pr (v : H) = 1 from congrArg Subtype.val (show π2 v = 1 from v.2))⟩
      invFun := fun v => ⟨⟨v, by
        change ((π1 v : Γ1) : padicAbsGaloisGroup p) ∈ W
        rw [show π1 v = 1 from v.2]
        exact W.one_mem⟩, Subtype.ext (show pr v = 1 from congrArg Subtype.val (show π1 v = 1 from v.2))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  have hφ : Continuous φ := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hφ' : Continuous φ.symm := (continuous_subtype_val.subtype_mk _).subtype_mk _
  let EV : Subgroup E := EU ⊓ W.comap (Γ.subtype.comp π)
  let Q2 : EV →* H := (Q.comp (Subgroup.inclusion inf_le_left)).codRestrict _ fun e => by
    change ((π1 (Q _) : Γ1) : padicAbsGaloisGroup p) ∈ W
    rw [q8]
    exact e.2.2
  have hQ2 : Function.Surjective Q2 := fun h => by
    obtain ⟨e, he⟩ := q7 (h : E1)
    refine ⟨⟨e, e.2, ?_⟩, Subtype.ext he⟩
    change ((π e : Γ) : padicAbsGaloisGroup p) ∈ W
    rw [← q8, he]
    exact h.2
  refine ⟨EV, Γ1 ⊓ W, H, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π2, Q2,
    φ.symm.toMonoidHom.comp q, g1, n1, _, _, fun b => φ.symm (y b), cb, _,
    ⟨q1.inter (hWo.preimage (continuous_subtype_val.comp hπ)), fun f => ⟨fun h => (q2 f).1 h.1, fun h => ⟨(q2 f).2 h, ?_⟩⟩,
      q3.inter hWo, hπ2, fun σ => ?_, (q6.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _, hQ2,
      fun e => q8 _, fun v e he => Subtype.ext (q9 v _ he), hφ'.comp q10.1, φ.symm.surjective.comp q10.2.1,
      fun v => (map_eq_one_iff _ φ.symm.injective).trans (q10.2.2 v)⟩, hL, fun b v hv => congrArg φ.symm (hI b v hv),
    markedSystem_map_symm p φ hφ hφ' hM, fun b => ?_, we_of_kernel_equiv p H.subtype φ continuous_subtype_val (fun _ => rfl) hφ hφ' (fun _ => rfl) hW,
    noStableNoncuspidalClass_map_symm p H.subtype φ (by simpa using hHo) hφ hφ' (fun _ => rfl) Subtype.val_injective hS⟩
  · change ((π f : Γ) : padicAbsGaloisGroup p) ∈ W
    rw [show π f = 1 from f.2]
    exact W.one_mem
  · obtain ⟨e, he⟩ := q5 ⟨σ, σ.2.1⟩
    refine ⟨⟨e, ?_⟩, Subtype.ext (show pr e = σ from congrArg Subtype.val he)⟩
    change ((π1 e : Γ1) : padicAbsGaloisGroup p) ∈ W
    rw [he]
    exact σ.2.2
  · obtain ⟨uu, hu1, hu2⟩ := hZ π1.ker (y b) hpro
    refine ⟨φ.symm.toMonoidHom.comp uu, hφ'.comp hu1, congrArg φ.symm hu2, fun h => ?_⟩
    obtain ⟨e, rfl⟩ := hQ2 h
    obtain ⟨t, ht⟩ := exists_conj_padicCyclotomicChar_power p hpro hMk hN.1 q10.1 hL hI (e : E) (MulAut.conjNormal ((Q2 e : H) : E1))
      (fun v v' hv => Subtype.ext (by
        let e0 : EU := ⟨e, e.2.1⟩
        let v0 : EU := ⟨((v : π.ker) : E), (q2 _).2 v.2⟩
        rw [← q9 v' (e0 * v0 * e0⁻¹) (by rw [hv]; rfl), MulAut.conjNormal_apply, ← q9 v v0 rfl, map_mul, map_mul, map_inv]
        rfl)) (hN.2 _) b
      (fun b' t ht => by
        by_contra hb
        refine hW0 (Q2 e).2 ⟨(Q2 e : H), ?_, rfl⟩
        simp only [C, Set.mem_iUnion]
        exact ⟨b, b', hb, t, ht⟩) uu hu1 hu2
    refine ⟨φ.symm t, Subtype.ext ?_⟩
    have h2 := congrArg Subtype.val ht
    rw [← show ((π2 (Q2 e) : (Γ1 ⊓ W : Subgroup (padicAbsGaloisGroup p))) : padicAbsGaloisGroup p) = π e from q8 _] at h2
    exact h2

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
