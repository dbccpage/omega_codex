import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Transport.TowerOfCompleteCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.ExtensionAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.FiniteExtensionRestriction

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.CompleteCurveGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up QuotientKernel IsOpenNormalInExtension Quo InAll IsCompatiblePrimitiveRootSystem₃ Lin IsGaloisTowerRamifiedAtCusps IsSemilinearTowerAction₂ IsArithmeticSemilinearAction IsQuotW IsQuotE)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.Tr
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ}

theorem exists_unramified_quotient_of_complete_curve (hCur : ProfiniteSurfaceGroupLocal.Cur_Cut) {g : ℕ} {KK : Type} [Field KK] [Algebra (Qb p) KK] {ac : E →* RingAut KK}
    (hπ : Continuous π) (hs : Function.Surjective π) (hAT : IsSemilinearTowerAction₂ p π ⊥ (nil π.ker) g ac) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra (RatFunc (Qb p)) M) (_ : FiniteDimensional (RatFunc (Qb p)) M)
      (_ : Algebra (Qb p) M) (_ : IsScalarTower (Qb p) (RatFunc (Qb p)) M) (b : Fin 0 → Place (Qb p) M)
      (ρ : GaM M →* π.ker) (a : Γ →* RingAut M) (Φ : E →* RingAut (CrossedProductExtension.Fx ρ)),
      (∀ (V : Place (Qb p) M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), CurveSurfaceGroup.Ine V O δ → ρ δ = 1) ∧
      ∀ ε : ℕ+ → Qb p, IsCompatiblePrimitiveRootSystem₃ ε → IsQuotW p π.ker.subtype π (nil π.ker) g M b ∅ ρ a ε Φ := by
  have := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  obtain ⟨hSemi, hOpen, hGT⟩ := hAT
  obtain ⟨M, _, _, _, _, _, j, O, b, S, ρ, θ, hFix, -, -, hg, hb, hS, hc, hsρ, hIn, hA, hθ1, hθ2, -⟩ :=
    hCur (Qb p) π.ker g 0 _ KK (ac.comp π.ker.subtype) hGT (malnormal_cusps_of_no_cusps _)
  obtain rfl := places_eq_empty_of_fin_zero hS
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
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, ρ, a, trΦ θ ac,
    fun V O δ h => hA V O δ (Finset.notMem_empty V) h, fun ε hε => ⟨hg, hb, hS, hc, hsρ, hIn, fun σ => ?_, ?_, h9,
      fun γ z => ?_, h11, fun T hT => ?_, hε, fun c => c.elim0⟩⟩
  · obtain ⟨e, rfl⟩ := hs σ
    refine ⟨fun s => (j : M →+* KK).injective ?_, fun c => c.elim0⟩
    show j (a (π e) (algebraMap (Qb p) M s)) = j (algebraMap (Qb p) M ((π e : padicAbsGaloisGroup p) s))
    rw [← ha, j.commutes, j.commutes, hSemi e s]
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
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.CompleteCurveGroup
