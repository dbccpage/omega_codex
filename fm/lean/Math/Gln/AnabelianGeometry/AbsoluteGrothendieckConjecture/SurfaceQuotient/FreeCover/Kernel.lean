import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FreeCover.Generators

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ]
  [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ] {g : ℕ}
  (s : ProPSurfaceGroupDuality.Gen g 0 → G) (x : ProPSurfaceGroupDuality.Gen g 0 → Φ) (pr : Φ →* G)

theorem freeCover_eq_one_iff_mem_closure_normalClosure_relator (hP : ProP p Φ) (hU : oneRelatorUniversal p Φ x (1 : FreeGroup (ProPSurfaceGroupDuality.Gen g 0)))
    (hS : UniformWeights.IsProPSurfacePresentation p g (fun i : Fin g => ⟨s (ProPSurfaceGroupDuality.ga i), Subgroup.mem_top _⟩)
    (fun i : Fin g => ⟨s (ProPSurfaceGroupDuality.gb i), Subgroup.mem_top _⟩)) (hprc : Continuous pr)
    (hpx : ∀ j : ProPSurfaceGroupDuality.Gen g 0, pr (x j) = s j) (v : Φ) :
    pr v = 1 ↔ v ∈ (Subgroup.normalClosure ({ProPSurfaceGroupDuality.surfaceRelator₄ x} : Set Φ)).topologicalClosure := by
  have hx1 : pr (ProPSurfaceGroupDuality.surfaceRelator₄ x) = 1 := by
    rw [map_surfaceRelator₆]
    simp only [hpx]
    exact surfaceRelator_eq_one_of_surfaceSystem p s hS
  set R := (Subgroup.normalClosure ({ProPSurfaceGroupDuality.surfaceRelator₄ x} : Set Φ)).topologicalClosure with hR
  have hRn : R.Normal := Subgroup.is_normal_topologicalClosure _
  have hRc : IsClosed ((R : Subgroup Φ) : Set Φ) := Subgroup.isClosed_topologicalClosure _
  constructor
  · intro hv
    by_contra hvR
    have hUo : IsOpen {u : Φ | v * u ∉ ((R : Subgroup Φ) : Set Φ)} :=
      hRc.isOpen_compl.preimage (continuous_const.mul continuous_id)
    have h1U : (1 : Φ) ∈ {u : Φ | v * u ∉ ((R : Subgroup Φ) : Set Φ)} := by
      simpa using hvR
    obtain ⟨N, hNo, hNn, hNU⟩ := exists_open_normal_subset_of_mem_nhds _ (hUo.mem_nhds h1U)
    have := hNn
    let L : Subgroup Φ := R ⊔ N
    have hLo : IsOpen (L : Set Φ) := Subgroup.isOpen_mono le_sup_right hNo
    have hvL : v ∉ L := by
      intro hvL
      have h2 : v ∈ ((R ⊔ N : Subgroup Φ) : Set Φ) := hvL
      rw [Subgroup.mul_normal] at h2
      obtain ⟨r, hr, n, hn, hrn⟩ := Set.mem_mul.1 h2
      have h3 : v * n⁻¹ ∉ ((R : Subgroup Φ) : Set Φ) := hNU (N.inv_mem hn)
      apply h3
      rw [← hrn, mul_inv_cancel_right]
      exact hr
    obtain ⟨hfin, hpg⟩ := proP_quotient_finite_and_isPGroup p hP L hLo
    have hxL : ProPSurfaceGroupDuality.surfaceRelator₄ x ∈ L := (le_sup_left : R ≤ L)
      (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_singleton _)))
    have hrel : (List.ofFn fun i : Fin g => (QuotientGroup.mk' L (x (ProPSurfaceGroupDuality.ga i))) *
        (QuotientGroup.mk' L (x (ProPSurfaceGroupDuality.gb i))) * (QuotientGroup.mk' L (x (ProPSurfaceGroupDuality.ga i)))⁻¹ *
        (QuotientGroup.mk' L (x (ProPSurfaceGroupDuality.gb i)))⁻¹).prod = 1 := by
      have h4 : QuotientGroup.mk' L (ProPSurfaceGroupDuality.surfaceRelator₄ x) = 1 := (QuotientGroup.eq_one_iff _).2 hxL
      rw [map_surfaceRelator₆] at h4
      simp only [ProPSurfaceGroupDuality.surfaceRelator₄, List.ofFn_zero, List.prod_nil, mul_one] at h4
      exact h4
    obtain ⟨t, ⟨htl, hta, htb⟩, -⟩ := hS.2 (Φ ⧸ L) hpg
      (fun i => QuotientGroup.mk' L (x (ProPSurfaceGroupDuality.ga i))) (fun i => QuotientGroup.mk' L (x (ProPSurfaceGroupDuality.gb i))) hrel
    have hu := (hU (Φ ⧸ L) hpg (fun k => QuotientGroup.mk' L (x k)) (map_one _)).unique
      (y₁ := t.comp ((toTopSubgroupHom G).comp pr)) (y₂ := QuotientGroup.mk' L)
      ⟨htl.comp_continuous ((toTopSubgroupHom_cont G).comp hprc), by
        rintro (i | i | c)
        · have e1 : (toTopSubgroupHom G) (pr (x (ProPSurfaceGroupDuality.ga i))) = ⟨s (ProPSurfaceGroupDuality.ga i), Subgroup.mem_top _⟩ :=
            Subtype.ext (hpx _)
          exact (congrArg t e1).trans (hta i)
        · have e1 : (toTopSubgroupHom G) (pr (x (ProPSurfaceGroupDuality.gb i))) = ⟨s (ProPSurfaceGroupDuality.gb i), Subgroup.mem_top _⟩ :=
            Subtype.ext (hpx _)
          exact (congrArg t e1).trans (htb i)
        · exact c.elim0⟩
      ⟨isLocallyConstant_quotientGroup_mk L hLo, fun _ => rfl⟩
    have h5 := DFunLike.congr_fun hu v
    have h6 : t ((toTopSubgroupHom G) (pr v)) = QuotientGroup.mk' L v := h5
    rw [hv, map_one, map_one] at h6
    exact hvL ((QuotientGroup.eq_one_iff _).1 h6.symm)
  · intro hv
    have hKc : IsClosed ((pr.ker : Subgroup Φ) : Set Φ) := by
      rw [MonoidHom.coe_ker]
      exact isClosed_singleton.preimage hprc
    have hle : R ≤ pr.ker :=
      Subgroup.topologicalClosure_minimal _
        (Subgroup.normalClosure_le_normal (by
          intro z hz
          rw [Set.mem_singleton_iff] at hz
          rw [hz]
          exact hx1)) hKc
    exact hle hv
end

theorem surfaceGroupFreeCoverExists_holds : SurfaceGroupFreeCoverExists p := by
  intro G _ _ _ _ _ _ g s hPF hS
  obtain ⟨Φ, i1, i2, i3, i4, i5, i6, xb, hP, hx⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.ProPCompletion₂.freeProPGroupExists_holds p (2 * g)
  let e : Fin (2 * g) ≃ ProPSurfaceGroupDuality.Gen g 0 := finTwoMulEquivGenerators g
  let x : ProPSurfaceGroupDuality.Gen g 0 → Φ := fun j => (xb (e.symm j) : Φ)
  have hF : FreeSys p (⊤ : Subgroup Φ) (2 * g)
      (fun i : Fin (2 * g) => ⟨x (e i), Subgroup.mem_top _⟩) := by
    have h : (fun i : Fin (2 * g) => (⟨x (e i), Subgroup.mem_top _⟩ : (⊤ : Subgroup Φ))) = xb := by
      funext i
      apply Subtype.ext
      show (xb (e.symm (e i)) : Φ) = xb i
      rw [Equiv.symm_apply_apply]
    rw [h]
    exact hx
  have hU := universalProperty_of_freeSys_equiv p e x hF
  obtain ⟨pr, hprc, hpx⟩ := dbl_lim p x 1 hU G hPF s (map_one _)
  refine ⟨Φ, i1, i2, i3, i4, i5, i6, x, pr, hP, ⟨e, hF⟩, hprc, freeCover_surjective p s x pr hPF hS hprc hpx,
    hpx, ?_⟩
  ext v
  rw [MonoidHom.mem_ker]
  exact freeCover_eq_one_iff_mem_closure_normalClosure_relator p s x pr hP hU hS hprc hpx v

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
