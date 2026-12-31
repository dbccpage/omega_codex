import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Curves.ProPTower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.SurfaceGroupCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedLine.Statement

namespace AbsoluteGrothendieck.PuncturedLineGroup.Cv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section

theorem proP_tower_is_curve_tower_atEveryPrime (p : ℕ) [Fact p.Prime] : ProPTowerIsCurveTowerAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x KK _ _ ac hΓ hπ hs hP hM hKp hAT
  have := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have malnormal_quotientKernel := mal_bot_of_markSys_atEveryPrime hp hP hM
  obtain ⟨hSemi, hOpen, hGT⟩ := hAT
  obtain ⟨M, _, _, _, _, _, j, O, b, S, ρ, θ, hFix, hPl, hO, hg, hb, hS, hc, hsρ, -, hA, hθ1, hθ2, hI⟩ :=
    curve_group_quotient_holds (Qb p) π.ker g n x KK (ac.comp π.ker.subtype) hGT malnormal_quotientKernel
  obtain ⟨ε, hε, hν⟩ := exists_compatible_primitiveRoots_of_generators hM hb hc (fun V O' δ hV hδ => hA V O' δ (fun h => by
    obtain ⟨d, hd⟩ := (hS V).1 h
    exact hV d hd) hδ) hI
  obtain ⟨a, ha⟩ := exists_quotient_action_on_fixedField hs hFix
  have h9 : ∀ z : CrossedProductExtension.Fx ρ, IsOpen {e : E | trΦ θ ac e z = z} := fun z => by
    have : {e : E | trΦ θ ac e z = z} = {e : E | ac e (θ.symm z) = θ.symm z} := Set.ext fun e => by
      show θ (ac e (θ.symm z)) = z ↔ ac e (θ.symm z) = θ.symm z
      exact (RingEquiv.eq_symm_apply θ).symm
    rw [this]
    exact hOpen _
  have h11 : ∀ (e : E) (z : M), trΦ θ ac e (algebraMap M (CrossedProductExtension.Fx ρ) z) = algebraMap M (CrossedProductExtension.Fx ρ) (a (π e) z) :=
    fun e z => by
      show θ (ac e (θ.symm (algebraMap M _ z))) = _
      rw [tr_sym hθ1, ha, hθ1]
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, S, ρ, a, ε, trΦ θ ac,
    hg, hb, hS, hc, hsρ,
    tr_ker (ClassGroupPTorsion.unramifiedQuotientGenusBound_holds₃ p (Qb p) M) hP hM hg hb hS hc hsρ hA, fun σ => ?_, ?_, h9, fun γ z => ?_, h11, fun T hT => ?_, hε, hν⟩
  · obtain ⟨e, rfl⟩ := hs σ
    refine ⟨fun s => (j : M →+* KK).injective ?_, fun c z => ?_⟩
    · show j (a (π e) (algebraMap (Qb p) M s)) = j (algebraMap (Qb p) M ((π e : padicAbsGaloisGroup p) s))
      rw [← ha, j.commutes, j.commutes, hSemi e s]
    · rw [← hO c]
      show j z ∈ (O c).1 ↔ j (a (π e) z) ∈ (O c).1
      rw [← ha]
      exact mem_cuspPlace_iff_action_mem hπ hFix hSemi hPl malnormal_quotientKernel hKp e c z
  · refine (injective_iff_map_eq_one _).2 fun e he => ?_
    have h1 : ∀ w : KK, ac e w = w := fun w => by
      have k : trΦ θ ac e (θ w) = θ w := by rw [he]; rfl
      rw [trΦ_apply, RingEquiv.symm_apply_apply] at k
      exact θ.injective k
    have h2 : π e = 1 := Subtype.ext (AlgEquiv.ext fun s => (algebraMap (Qb p) KK).injective (by
      rw [← hSemi e s, h1]
      rfl))
    have h3 : (⟨e, h2⟩ : π.ker) ∈ (⊥ : Subgroup π.ker) :=
      (hGT.2.1 ⟨e, h2⟩).1 (RingEquiv.ext fun w => h1 w)
    exact congrArg Subtype.val (Subgroup.mem_bot.1 h3)
  · show ((θ (ac (ρ γ : E) (θ.symm z)) : CrossedProductExtension.Fx ρ) : AlgebraicClosure M) = γ z
    have := hθ2 γ (θ.symm z)
    rw [RingEquiv.apply_symm_apply] at this
    exact this
  · refine tr_artin h9 T fun w hw => ?_
    have h1 : ∀ f : π.ker, (ac.comp π.ker.subtype) f (θ.symm w) = θ.symm w := fun f =>
      (RingEquiv.eq_symm_apply θ).2 (hw f)
    obtain ⟨z, hz⟩ := (hFix _).1 h1
    have hw' : w = algebraMap M (CrossedProductExtension.Fx ρ) z := by rw [← hθ1, hz, RingEquiv.apply_symm_apply]
    rw [hw']
    refine hT z fun σ => ?_
    obtain ⟨e, rfl⟩ := hs σ
    apply (algebraMap M (CrossedProductExtension.Fx ρ)).injective
    have := hw e
    rw [hw', h11] at this
    exact this

end

end AbsoluteGrothendieck.PuncturedLineGroup.Cv
