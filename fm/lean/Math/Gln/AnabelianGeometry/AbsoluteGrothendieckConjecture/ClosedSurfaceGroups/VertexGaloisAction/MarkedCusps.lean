import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.TwistRestriction

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition
  AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem vertex_cusp_marked_of_twist {H0 H2 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) (hA : isJointlyContinuousAction p H0 F ρ) (hP : ProP p F) {g : ℕ}
    {a b : Fin g → (⊤ : Subgroup F)} (hS : SurfSys p ⊤ g a b) (D : Subgroup F)
    (hD : IsClosed (D : Set F)) {h2 : H2 ≤ H0} {f2 : H2 → F} {ρ2 : H2 →* MulAut D}
    (hT : TwistOn p ρ D H2 h2 f2 ρ2) (y : D) (zs u : F) (hzs : MaxCyc zs)
    (hsu : Cyc (y : F) = Cyc (u * zs * u⁻¹)) (es : Multiplicative ℤ_[p] →* F) (hes : Continuous es)
    (hes1 : es (Multiplicative.ofAdd 1) = zs)
    (hχ : ∀ σ : H2, ∃ s' : F, ρ ⟨σ, h2 σ.2⟩ zs =
      s' * es (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * s'⁻¹)
    (hK : ∀ σ : H2, ConjCyc y (ρ2 σ y)) :
    ∃ e : Multiplicative ℤ_[p] →* D, Continuous e ∧ e (Multiplicative.ofAdd 1) = y ∧
      ∀ σ : H2, ∃ t : D, ρ2 σ y = t * e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * t⁻¹ := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  have h1 : (y : F) ∈ Cyc (u * es (Multiplicative.ofAdd 1) * u⁻¹) := by
    rw [hes1, ← hsu]
    exact grp_self _
  obtain ⟨a0, ha⟩ := CuspWeights.cyc_range p es hes u _ h1
  let ey : Multiplicative ℤ_[p] →* F := ((MulAut.conj u).toMonoidHom.comp es).comp (padicMulHom p a0)
  have hey : Continuous ey := (continuous_const.mul (hes.comp (padicMulHom_cont p a0))).mul continuous_const
  have heyv : ∀ b : ℤ_[p], ey (Multiplicative.ofAdd b) = u * es (Multiplicative.ofAdd (a0 * b)) * u⁻¹ := by
    intro b
    show u * es (padicMulHom p a0 (Multiplicative.ofAdd b)) * u⁻¹ = _
    rw [padicMulHom_apply₂, toAdd_ofAdd]
  have hey1 : ey (Multiplicative.ofAdd 1) = y := by rw [heyv, mul_one, ha]
  have hCD : Cyc (y : F) ≤ D :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 y.2) hD
  have heyD : ∀ b, ey b ∈ D := fun b => hCD (hey1 ▸ padicInt_hom_mem_cyc p ey hey b)
  have hmax : MaxCyc (y : F) := max_cyc hsu (maxCyc_conj_of_maxCyc u hzs)
  refine ⟨ey.codRestrict D heyD, hey.subtype_mk _, Subtype.ext hey1, fun σ => ?_⟩
  obtain ⟨s', hs'⟩ := hχ σ
  have hext := grp_loc_ext p (ρ ⟨σ, h2 σ.2⟩) (hA.comp (continuous_const.prodMk continuous_id)) es hes
    (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) s' (by rw [hes1]; exact hs') a0
  obtain ⟨T, hTdef⟩ : ∃ T : F, T = f2 σ * ρ ⟨σ, h2 σ.2⟩ u * s' * u⁻¹ := ⟨_, rfl⟩
  have hval : ((ρ2 σ y : D) : F) = T * ey (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * T⁻¹ := by
    rw [hT.2.2 σ y, ha, heyv, hTdef]
    simp only [map_mul, map_inv]
    rw [hext, mul_comm a0]
    group
  obtain ⟨t, ht⟩ := hK σ
  have htF : Cyc ((ρ2 σ y : D) : F) = Cyc ((t : F) * y * (t : F)⁻¹) := by
    have e1 := grp_cyc_map D.subtype continuous_subtype_val (ρ2 σ y)
    have e2 := grp_cyc_map D.subtype continuous_subtype_val (t * y * t⁻¹)
    rw [ht, ← e2] at e1
    simpa using e1
  have hcu : Cyc (ey (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)))) = Cyc (y : F) := by
    rw [cyc_padic_unit_pow_eq p ey hey _ (inertiaCyclotomicChar p (σ : padicInertiaSubgroup p)).isUnit, hey1]
  have h3 : Cyc (T * (y : F) * T⁻¹) = Cyc ((t : F) * y * (t : F)⁻¹) := by
    rw [← htF, hval]
    exact (cyc_conj_eq_cyc_conj T hcu).symm
  have h4 := cyc_conj_eq_cyc_conj (t : F)⁻¹ h3
  have e4 : (t : F)⁻¹ * (T * y * T⁻¹) * (t : F)⁻¹⁻¹ = ((t : F)⁻¹ * T) * y * ((t : F)⁻¹ * T)⁻¹ := by
    group
  have e5 : (t : F)⁻¹ * ((t : F) * y * (t : F)⁻¹) * (t : F)⁻¹⁻¹ = y := by group
  rw [e4, e5] at h4
  have hr : (t : F)⁻¹ * T ∈ Cyc (y : F) :=
    (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.procyclicSubgroupProperties_holds p).2.2.2.1 F g a b hP hS (y : F) _ hmax h4.le
  have hTD : T ∈ D := by
    have := D.mul_mem t.2 (hCD hr)
    rwa [mul_inv_cancel_left] at this
  refine ⟨⟨T, hTD⟩, Subtype.ext ?_⟩
  rw [hval]
  rfl

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
