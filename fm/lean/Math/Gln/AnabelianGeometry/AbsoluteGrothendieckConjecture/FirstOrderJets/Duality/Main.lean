import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.Duality.EigenvectorPairing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Cusps.FreeBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.GaloisStability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.MagnusExpansion.Density

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.JetDuality₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isFreeProPBasis_of_markSys_one_cusp {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {g n : ℕ} {α β : Fin g → F}
    {x : Fin n → F} (hn : n = 1) (hM : MarkSys p α β x) :
    IsFreeProPBasis p ⊤ (g * 2) (surfaceBasisTop (gn α β)) ∧ ∃ i : Fin n, rel α β ![x i] = 1 := by
  subst hn
  refine ⟨?_, 0, ?_⟩
  · have e : bs (m := 0) α β x = surfaceBasisTop (gn α β) := funext fun i => Fin.append_left _ _ i
    rw [← e]
    exact SenBoundCusps.isFreeProPBasis_surface_generators p (m := 0) α β x hM
  · rw [show ![x 0] = x from funext fun i => by rw [Subsingleton.elim i 0]; rfl]
    exact hM.2.2.1

theorem nilpotentPartMapsToPrincipal_of_cupProductPerfect (hCR : PrescribedDifferencesExist p) (hN : RelatorCupProductPerfect) (hZ : JetSpacesBasicFacts p) (hC : CuspProperties p) (hF : PolyDifferenceFiniteDim p) :
    NilpotentPartMapsToPrincipal p := by
  intro B c hn hx T hT hCt W hW n hPP Φ hΦ la hg
  obtain ⟨⟨p2, hH0, hP, -, hAct, -⟩, hM, -⟩ := c.hyp
  obtain ⟨hb, i0, hrel⟩ := isFreeProPBasis_of_markSys_one_cusp hn hM
  have hden := MagnusCoordinates.eq_univ_of_isClosed_of_mul_right_mem p hP hb
  have hcr := hCR c.F _ _ hP hb
  obtain ⟨⟨S, -, hS⟩, hE, hZZ, -⟩ := hZ B.H0 c.F c.ρ hCt T hT W hW
  obtain ⟨V, j, hVn, hVo, hV⟩ := hW.pol
  have hPol := fun j => (hF B.H0 c.F c.ρ hCt T hT V hVn hVo j).1
  have hΨ := sub_smul_mem_ZZ (hZZ Φ hΦ).2 hΦ la
  obtain ⟨e, he, he1, hσe⟩ := hx i0
  have hci : c.x i0 ∈ ClosedSurfaceGroupGalois.Up.L0.Rad c.x :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i0, rfl⟩)
  have heN : ∀ a : ℤ_[p], e (Multiplicative.ofAdd a) ∈ ClosedSurfaceGroupGalois.Up.L0.Rad c.x := fun a =>
    PadicInt.denseRange_natCast.induction_on a
      ((Subgroup.isClosed_topologicalClosure _).preimage (he.comp continuous_ofAdd)) fun m => by
      rw [← nsmul_one, ofAdd_nsmul, map_pow, he1]; exact pow_mem hci m
  let SK : Submodule ℂ_[p] (c.F → ℂ_[p]) :=
    { carrier := {f | f ∈ S ∧ FactorsThroughCuspQuotient f}
      add_mem' := fun h1 h2 => ⟨S.add_mem h1.1 h2.1, fun y r hr => by
        simp only [Pi.add_apply, h1.2 y r hr, h2.2 y r hr]⟩
      zero_mem' := ⟨S.zero_mem, fun _ _ _ => rfl⟩
      smul_mem' := fun a _ h1 => ⟨S.smul_mem a h1.1, fun y r hr => by simp only [Pi.smul_apply, h1.2 y r hr]⟩ }
  have hst : ∀ f ∈ SK, T f ∈ SK := fun f hf =>
    ⟨hS.ge (hE f (hS.le hf.1)).2.1, (hE f (hS.le hf.1)).2.2 (ClosedSurfaceGroupGalois.ModuleJets.rad_keep c) hf.2⟩
  have key : ∀ f ∈ SK, ∃ h, coboundaryEqCupProduct (adT T W hW.st Φ - la • Φ) f h ∧ h (c.x i0) = 0 := fun f hf => by
    refine exists_cupProduct_vanishing_of_mem_span _ (fun f hf => inverseDifference_mem hW (hS.le ((Submodule.span_le (p := SK)).2 (fun _ h => h.1) hf).1))
      _ _ ?_ f (Top.mem_integerEigenvectorSpan_of_fallingFactorial_eq_zero T SK hst n f hf (hPP f (hS.le hf.1) hf.2))
    rintro f ⟨⟨hf, hK⟩, k, hk⟩
    have hf : f ∈ DifferencesInSpace p W := hS.le hf
    obtain ⟨h, hh⟩ := exists_cupProduct_solution hden hcr hW hΦ hf
    refine exists_cupProduct_sub_smul_vanishing_at_cusp (T := T) _ (fun Φ hΦ => (hZZ Φ hΦ).2) f _ k la (fun Φ hΦ h hh => ?_)
      (fun h hh => additive_hom_cusp_eq_zero hrel fun y z => by simpa using hh.2 y z ⟨_, inverseDifference_mem hW hf y⟩ rfl) hΦ hg hh
    obtain ⟨h1, h2, -⟩ := hPol _ h (sol_pol hV (hZZ Φ hΦ).1 (inverseDifference_mem hW hf) hh)
    refine ⟨⟨h2.1.sub (hh.1.const_smul _), fun y z m hm => ?_⟩, ?_⟩
    · have e1 := operator_cupProduct_mul p2 hT hW (fun f hf => (hE f hf).1) (fun m hm => (hPol j m (hV m hm)).1) (hZZ Φ hΦ).1
        hf hh h1 y z m ((k : ℂ_[p]) • m) hm (by
          rw [hk, Submodule.coe_smul, hm]
          funext w
          simp only [inverseDifference, Pi.smul_apply, smul_eq_mul]
          ring)
      rw [map_smul] at e1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 ⊢
      linear_combination e1 - k * hh.2 y z m hm
    · rw [← he1]
      refine operator_eq_self_at_cusp_of_additive p2 hT hH0 hAct e he (fun σ => by rw [he1, hσe]) hh.1 h1 fun s t => ?_
      have e1 := hh.2 (e s) (e t) 0 (funext fun w => by
        have := hK w⁻¹ _ (inv_mem (heN s.toAdd))
        simp only [inverseDifference, mul_inv_rev]
        exact (sub_eq_zero.2 this).symm)
      simpa using e1
  obtain ⟨l, hl⟩ := hN c.F ℂ_[p] c.g c.α c.β (c.x i0) W _ hW.fin hW.lft hrel hΨ.2 fun a b => by
    obtain ⟨f, hf, hs⟩ := exists_inverseDifference_eq_on_basis hden hcr hW fun r => gn a b (finProdFinEquiv.symm r)
    have hh : ∃ h, coboundaryEqCupProduct (adT T W hW.st Φ - la • Φ) f h ∧ (inverseDifference f (c.x i0) = 0 → h (c.x i0) = 0) := by
      by_cases h0 : inverseDifference f (c.x i0) = 0
      · obtain ⟨h, h1, h2⟩ := key f ⟨hS.ge hf, (hC B c hn hx T hT hCt W hW f hf i0).2 fun w => by
          have := congrFun h0 (w * c.x i0)⁻¹
          simp only [inverseDifference, mul_inv_rev, inv_inv, mul_inv_cancel_right, Pi.zero_apply] at this
          exact (sub_eq_zero.1 this).symm⟩
        exact ⟨h, h1, fun _ => h2⟩
      · obtain ⟨h, h1⟩ := exists_cupProduct_solution hden hcr hW hΨ hf
        exact ⟨h, h1, fun h => absurd h h0⟩
    obtain ⟨h, h1, h2⟩ := hh
    refine ⟨fun y => ⟨_, inverseDifference_mem hW hf y⟩, h, inverseDifference_mul f, fun i => ⟨Subtype.ext ?_, Subtype.ext ?_⟩,
      fun y z => h1.2 y z _ rfl, fun h0 => h2 (congrArg Subtype.val h0)⟩
    · simpa [surfaceBasisTop, gn] using hs (finProdFinEquiv (i, 0))
    · simpa [surfaceBasisTop, gn] using hs (finProdFinEquiv (i, 1))
  refine ⟨l, coboundary_of_coboundary_on_generators hden hW hΨ l fun r => ?_⟩
  obtain ⟨⟨i, t⟩, rfl⟩ := finProdFinEquiv.surjective r
  fin_cases t
  · simpa [surfaceBasisTop, gn] using (hl i).1
  · simpa [surfaceBasisTop, gn] using (hl i).2

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.JetDuality₂
