import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.RelatorObstruction.ExtensionCriterion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FreeCover.Kernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FreeCover.Coboundary
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.TransferModP

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem srf_top_of_surfSys {G : Type} [Group G] [TopologicalSpace G] {W : Subgroup G} {g : ℕ} {a b : Fin g → W}
    (h : SurfSys p W g a b) : UniformWeights.IsProPSurfacePresentation p g (fun i => (⟨a i, Subgroup.mem_top _⟩ : (⊤ : Subgroup W)))
      fun i => ⟨b i, Subgroup.mem_top _⟩ := by
  let e := (Subgroup.topEquiv (G := W)).symm
  refine ⟨?_, fun P _ _ hP α β hr => ?_⟩
  · have h0 := congrArg e h.2.1
    rw [map_list_prod, List.map_ofFn, map_one] at h0
    exact h0
  · obtain ⟨t, ⟨k1, k2, k3⟩, k4⟩ := h.2.2 P hP α β hr
    refine ⟨t.comp (⊤ : Subgroup W).subtype, ⟨k1.comp_continuous continuous_subtype_val, k2, k3⟩, ?_⟩
    rintro t' ⟨j1, j2, j3⟩
    have := k4 (t'.comp e.toMonoidHom) ⟨j1.comp_continuous (continuous_id.subtype_mk _), j2, j3⟩
    rw [← this]
    rfl

theorem relator_obstruction : CorestrictedCupProductUnitMulForm p := by
  intro G _ _ _ _ _ _ Φ _ _ _ _ _ _ g s x pr W g' a' b' hP hC hW hS
  classical
  obtain ⟨hPΦ, ⟨e, hF⟩, hc, hs, hx, hker⟩ := hC
  set V := W.comap pr with hV
  have hVo : IsOpen (V : Set Φ) := hW.preimage hc
  have : Finite (Φ ⧸ V) := Subgroup.quotient_finite_of_isOpen V hVo
  let _ : Fintype (Φ ⧸ V) := Fintype.ofFinite _
  have : CompactSpace W := isCompact_iff_compactSpace.1 (W.isClosed_of_isOpen hW).isCompact
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hVo).isCompact
  have hRV : pr.ker ≤ V := fun y hy => by
    rw [hV, Subgroup.mem_comap, MonoidHom.mem_ker.1 hy]; exact W.one_mem
  have hRc : IsClosed (pr.ker : Set Φ) := hker ▸ Subgroup.isClosed_topologicalClosure _
  have hxR : ProPSurfaceGroupDuality.surfaceRelator₄ x ∈ pr.ker := hker ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl)
  have hcj : ∀ y : Φ, y⁻¹ * ProPSurfaceGroupDuality.surfaceRelator₄ x * y ∈ pr.ker := fun y => (MonoidHom.normal_ker pr).conj_mem' _ hxR y
  let s' : ProPSurfaceGroupDuality.Gen g' 0 → W := Sum.elim a' (Sum.elim b' Fin.elim0)
  have hPW := GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP hW
  have hPV := GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hPΦ hVo
  obtain ⟨Ψ, _, _, _, _, _, _, x', pr', hP', ⟨e', hF'⟩, hc', hs', hx', hker'⟩ := surfaceGroupFreeCoverExists_holds p W g' s' hPW (srf_top_of_surfSys p hS)
  choose y hy using fun j => hs (s' j : G)
  obtain ⟨θ, θc, θx⟩ := exists_continuous_hom_lift_of_freeSystem p _ hF' Φ hPΦ fun i => y (e' i)
  have θx' : ∀ j, θ (x' j) = y j := fun j => by simpa using θx (e'.symm j)
  have comm : ∀ z : Ψ, pr (θ z) = pr' z := by
    let K : Subgroup Ψ := (pr.comp θ).eqLocus (W.subtype.comp pr')
    have hK : IsClosed (K : Set Ψ) := isClosed_eq (hc.comp θc) (continuous_subtype_val.comp hc')
    have : K = ⊤ := by
      rw [eq_top_iff]
      intro z _
      by_contra hz
      obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
        (U := {u : Ψ | ∀ k ∈ K, k * u ≠ z}) (by
          have e1 : {u : Ψ | ∀ k ∈ K, k * u ≠ z} = (fun u => z * u⁻¹) ⁻¹' (K : Set Ψ)ᶜ := by
            ext u
            exact ⟨fun h hk => h _ hk (by simp), fun h k hk e2 => h (by rw [← e2]; simpa using hk)⟩
          rw [e1]
          exact hK.isOpen_compl.preimage (by fun_prop)) (fun k hk e2 => hz (by rw [← e2]; simpa using hk))
      have hOn : (O : Subgroup Ψ).Normal := O.isNormal'
      have := d2_top p hP' hF' (O : Subgroup Ψ) (K ⊔ (O : Subgroup Ψ)) O.isOpen' le_sup_right fun i =>
        (le_sup_left : K ≤ _) (show pr (θ (x' (e' i))) = (pr' (x' (e' i)) : G) by rw [θx', hy, hx'])
      obtain ⟨k, hk, o, ho, e2⟩ := Subgroup.mem_sup_of_normal_right.1 (this ▸ Subgroup.mem_top z)
      exact hO ho k hk e2
    exact fun z => (this ▸ Subgroup.mem_top z : z ∈ K)
  have θV : ∀ z : Ψ, θ z ∈ V := fun z => by rw [hV, Subgroup.mem_comap, comm]; exact (pr' z).2
  have kc : pr.ker.comap θ = pr'.ker := by
    ext z
    rw [Subgroup.mem_comap, MonoidHom.mem_ker, MonoidHom.mem_ker, comm, OneMemClass.coe_eq_one]
  have on : ∀ v ∈ V, ∃ z : Ψ, v * (θ z)⁻¹ ∈ pr.ker := fun v hv => by
    obtain ⟨z, hz⟩ := hs' ⟨pr v, hv⟩
    exact ⟨z, by rw [MonoidHom.mem_ker, map_mul, map_inv, comm, hz, mul_inv_cancel]⟩
  have ext0 : ∀ β : Φ → ℤ_[p], Inv pr.ker V β → β (θ (ProPSurfaceGroupDuality.surfaceRelator₄ x')) = 0 → Ext pr.ker V β := fun β hβ h0 => by
    refine as_h2 Φ Ψ ℤ_[p] _ _ θ β inferInstance hRc hRV θc θV on hβ ⟨fun _ => 0,
      ⟨continuousOn_const, fun _ _ _ _ => (add_zero _).symm⟩, fun r hr => ?_⟩
    refine (d2_van (pr.ker.comap θ) (ProPSurfaceGroupDuality.surfaceRelator₄ x') (by rw [kc, hker']) (fun z => β (θ z))
      ⟨⟨hβ.1.1.comp θc.continuousOn fun _ h => h, fun a ha b hb => ?_⟩, fun u _ r hr => ?_⟩ h0 r hr).symm
    · beta_reduce; rw [map_mul]; exact hβ.1.2 _ ha _ hb
    · beta_reduce; rw [map_mul, map_mul, map_inv]; exact hβ.2 _ (θV u) _ hr
  have zz : ∀ (l l' : G → ℤ_[p]) (z : Φ → ℤ_[p]), IsHom p W l → IsHom p W l' → ContinuousOn z V →
      (∀ y ∈ V, ∀ y' ∈ V, z (y * y') = z y + z y' + l (pr y) * l' (pr y')) →
      Inv pr.ker V z ∧ z (θ (ProPSurfaceGroupDuality.surfaceRelator₄ x')) = om p a' b' l l' := by
    intro l l' z hl hl' z1 z2
    have l1 : l 1 = 0 := by
      have := hl.2 1 W.one_mem 1 W.one_mem; rw [mul_one] at this; linear_combination -this
    have l1' : l' 1 = 0 := by
      have := hl'.2 1 W.one_mem 1 W.one_mem; rw [mul_one] at this; linear_combination -this
    have hz0 : z 1 = 0 := by
      have := z2 1 V.one_mem 1 V.one_mem
      rw [mul_one, map_one, l1] at this
      linear_combination -this
    refine ⟨⟨⟨z1.mono hRV, fun y hy y' hy' => ?_⟩, fun v hv r hr => ?_⟩, ?_⟩
    · rw [z2 y (hRV hy) y' (hRV hy'), MonoidHom.mem_ker.1 hy, l1]; ring
    · have e1 := z2 (v * r) (V.mul_mem hv (hRV hr)) v⁻¹ (V.inv_mem hv)
      have e2 := z2 v hv r (hRV hr)
      have e3 := z2 v hv v⁻¹ (V.inv_mem hv)
      rw [mul_inv_cancel, hz0] at e3
      rw [MonoidHom.mem_ker.1 hr, l1'] at e2
      rw [e1, e2, map_mul, MonoidHom.mem_ker.1 hr, mul_one]
      linear_combination -e3
    · rw [d2_z (fun u => z (θ u)) (fun u => l (pr (θ u))) (fun u => l' (pr (θ u)))
        (fun a b => by rw [map_mul, map_mul]; exact hl.2 _ (θV a) _ (θV b))
        (fun a b => by rw [map_mul, map_mul]; exact hl'.2 _ (θV a) _ (θV b))
        (fun a b => by rw [map_mul]; exact z2 _ (θV a) _ (θV b)) x']
      simp only [θx', hy]
      rfl
  have zex : ∀ l l' : G → ℤ_[p], IsHom p W l → IsHom p W l' → ∃ z : Φ → ℤ_[p], ContinuousOn z V ∧
      ∀ y ∈ V, ∀ y' ∈ V, z (y * y') = z y + z y' + l (pr y) * l' (pr y') := by
    intro l l' hl hl'
    obtain ⟨n, w, hw⟩ := OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p Φ hPΦ ⟨_, _, hF⟩ V hVo
    have fr : IsFreeProP p (⊤ : Subgroup V) := ⟨n, fun i => ⟨w i, Subgroup.mem_top _⟩, fun P _ _ hP α => by
      obtain ⟨t, ⟨k1, k2⟩, k4⟩ := hw P hP α
      refine ⟨t.comp (⊤ : Subgroup V).subtype, ⟨k1.comp_continuous continuous_subtype_val, k2⟩, ?_⟩
      rintro t' ⟨j1, j2⟩
      have := k4 (t'.comp (Subgroup.topEquiv (G := V)).symm.toMonoidHom)
        ⟨j1.comp_continuous (continuous_id.subtype_mk _), j2⟩
      rw [← this]
      rfl⟩
    have hm : ∀ l : G → ℤ_[p], IsHom p W l → IsHom p (⊤ : Subgroup V) fun v : V => l (pr v) := fun l hl =>
      ⟨hl.1.comp (hc.comp continuous_subtype_val).continuousOn fun v _ => v.2, fun a _ b _ => by
        beta_reduce; rw [Subgroup.coe_mul, map_mul]; exact hl.2 _ a.2 _ b.2⟩
    obtain ⟨z, z1, z2⟩ := exists_coboundary_eq_mul_of_free_proP p hPV fr _ _ (hm l hl) (hm l' hl')
    refine ⟨fun y => if h : y ∈ V then z ⟨y, h⟩ else 0, ?_, fun y hy y' hy' => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact z1.congr fun v => by simp [Set.domRestrict, v.2]
    · simp only [dif_pos hy, dif_pos hy', dif_pos (V.mul_mem hy hy')]
      exact z2 ⟨y, hy⟩ ⟨y', hy'⟩
  have tau : ∀ β : Φ → ℤ_[p], Inv pr.ker V β →
      cor ⊤ V β (ProPSurfaceGroupDuality.surfaceRelator₄ x) = ∑ q : Φ ⧸ V, β (q.out⁻¹ * ProPSurfaceGroupDuality.surfaceRelator₄ x * q.out) := fun β hβ =>
    d2_cor V β _ fun y w hw => by
      rw [← hβ.2 w⁻¹ (V.inv_mem hw) _ (hcj y)]
      congr 1
      group
  obtain ⟨l0, l0', hl0, hl0', h1⟩ := OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p hS
  obtain ⟨z0, z01, z02⟩ := zex l0 l0' hl0 hl0'
  obtain ⟨i0, n0⟩ := zz l0 l0' z0 hl0 hl0' z01 z02
  rw [h1] at n0
  have hu : IsUnit (∑ q : Φ ⧸ V, z0 (q.out⁻¹ * ProPSurfaceGroupDuality.surfaceRelator₄ x * q.out)) := by
    by_contra hu
    have k0 : PadicInt.toZMod (∑ q : Φ ⧸ V, z0 (q.out⁻¹ * ProPSurfaceGroupDuality.surfaceRelator₄ x * q.out)) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod]; exact hu
    rw [map_sum] at k0
    obtain ⟨χ, c1, c2⟩ := d2_ker p hPΦ x e hF pr.ker V hker.symm hVo hRV (fun y => PadicInt.toZMod (z0 y))
      ⟨⟨(ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.isLocallyConstant_toZMod₂ p).continuous.comp_continuousOn i0.1.1, fun a ha b hb => by beta_reduce; rw [i0.1.2 a ha b hb, map_add]⟩,
        fun u hu r hr => by beta_reduce; rw [i0.2 u hu r hr]⟩ k0
    let t : Ψ →* Multiplicative (ZMod p) := MonoidHom.mk' (fun u => Multiplicative.ofAdd (χ (θ u))) fun a b => by
      rw [map_mul, c1.2 _ (θV a) _ (θV b), ofAdd_add]
    have k1 : χ (θ (ProPSurfaceGroupDuality.surfaceRelator₄ x')) = 0 := as_hom_rel x' t
    have k2 : θ (ProPSurfaceGroupDuality.surfaceRelator₄ x') ∈ pr.ker := by
      rw [← Subgroup.mem_comap, kc, hker']
      exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl)
    rw [c2 _ k2] at k1
    beta_reduce at k1
    rw [n0, map_one] at k1
    exact one_ne_zero k1
  refine ⟨hu.unit, fun l l' hl hl' => ⟨zex l l' hl hl', fun z z1 z2 => ?_⟩⟩
  obtain ⟨i1, n1⟩ := zz l l' z hl hl' z1 z2
  obtain ⟨χ, c1, c2⟩ := ext0 (fun y => z y - om p a' b' l l' * z0 y)
    ⟨⟨i1.1.1.sub (continuousOn_const.mul i0.1.1), fun a ha b hb => by
      beta_reduce; rw [i1.1.2 a ha b hb, i0.1.2 a ha b hb]; ring⟩, fun u hu r hr => by beta_reduce; rw [i1.2 u hu r hr, i0.2 u hu r hr]⟩
    (by beta_reduce; rw [n1, n0]; ring)
  have k := d2_tr V χ c1 x fun y => hRV (hcj y)
  simp only [c2 _ (hcj _), Finset.sum_sub_distrib, ← Finset.mul_sum] at k
  rw [tau z i1, IsUnit.unit_spec]
  linear_combination k

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
