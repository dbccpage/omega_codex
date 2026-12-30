import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.UnramifiedSurfaceGroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPCurveGroup.LocalEquivalence

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.L0 (Qb HasHodgeTateHomology)
open AbsoluteGrothendieck.L1 (IsCurve1)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

variable (p) in
theorem unramifiedQuotientGenusBound_holds_atEveryPrime : QuotientBoundByGenusAtEveryPrime p := by
  intro hp M _ _ _ _ _ F _ _ _ _ _ _ g a b π _ hS hc hs hin
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  obtain ⟨⟨ε, hε⟩, ⟨E, _, _, _, _, _, _, π0, hπ⟩, -⟩ := curveGroupExists_holds p (Qb p) M (AlgebraicClosure M) ∅
  obtain ⟨-, α, β, x, -, h', -⟩ := curveGroupMarkedType_holds_atEveryPrime p hp M (AlgebraicClosure M) E π0 ∅ ε 0 Fin.elim0 (nil E) hπ hε
    ⟨fun c => c.elim0, fun V => by simp, fun c => c.elim0⟩
  obtain rfl : x = nil E := Subsingleton.elim _ _
  obtain ⟨q, hq, hqπ⟩ := as_lift π0 π hπ.1 hπ.2.1 hc fun γ h => hin γ ((fixesMaxProPUnramifiedOutside_iff₂ _ γ).2 ((hπ.2.2 γ).1 h))
  have hqs : Function.Surjective q := fun y => by
    obtain ⟨δ, rfl⟩ := hs y
    exact ⟨π0 δ, hqπ δ⟩
  have hle : g ≤ FunctionFieldAdelesRiemannRoch.gen (Qb p) M := by
    obtain ⟨u, hu, -⟩ := exists_injective_surfaceRelationSolutions (pre_of_surfSys hS) h' q hq hqs _ as_zmodp
    have h1 := Nat.card_le_card_of_injective u hu
    rw [card_surfaceRelationSolutions, card_surfaceRelationSolutions, ← pow_add, ← pow_add, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt] at h1
    omega
  refine ⟨hle, fun hge γ hγ N hN hO he hI => ?_⟩
  obtain rfl : g = FunctionFieldAdelesRiemannRoch.gen (Qb p) M := le_antisymm hle hge
  have : Finite (GaM M ⧸ N) := N.quotient_finite_of_isOpen hO
  have : DiscreteTopology (GaM M ⧸ N) := QuotientGroup.discreteTopology hO
  have hP : IsPGroup p (GaM M ⧸ N) := by
    obtain ⟨e, he⟩ := he
    exact IsPGroup.of_card (n := e) he
  obtain ⟨t0, ht0, ht0π⟩ := as_lift π0 (QuotientGroup.mk' N) hπ.1 hπ.2.1 QuotientGroup.continuous_mk fun δ h =>
    (QuotientGroup.eq_one_iff δ).2 ((fixesMaxProPUnramifiedOutside_iff₂ _ δ).2 ((hπ.2.2 δ).1 h) N hN hO he hI)
  obtain ⟨u, hu, hut⟩ := exists_injective_surfaceRelationSolutions (pre_of_surfSys hS) h' q hq hqs _ hP
  obtain ⟨r, hr⟩ := Finite.injective_iff_surjective.1 hu ⟨(fun i => t0 (α i), fun i => t0 (β i)), by
    have := as_rel_map t0 α β (nil E)
    rw [h'.1, map_one, rel_nil_eq_prod_commutators] at this
    rw [rel_nil_eq_prod_commutators]
    exact this.symm⟩
  obtain ⟨t, k0, ka, kb⟩ := hut r
  rw [hr] at ka kb
  have e := locallyConstant_hom_ext_of_generators h' hP (t.comp q) t0 (k0.comp_continuous hq) ((IsLocallyConstant.iff_continuous _).2 ht0) ka kb
    (fun c => c.elim0)
  have h1 := ht0π γ
  rw [← e, MonoidHom.comp_apply, hqπ, hγ, map_one] at h1
  exact (QuotientGroup.eq_one_iff γ).1 h1.symm

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
