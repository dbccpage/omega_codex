import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Statement

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem as_full (hG : CurveFundamentalGroupGenerators.PuncturedCurveGeneratorBound) (hC : CurveFundamentalGroupGenerators.PadicAlgClCardContinuum) : Full_Cut p := by
  classical
  intro M _ _ _ _ _ F _ _ _ _ _ _ S ρ m e hS hc hs hin he hm γ hγ N hN hO hI
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have : Finite (GaM M ⧸ N) := N.quotient_finite_of_isOpen hO
  have : DiscreteTopology (GaM M ⧸ N) := QuotientGroup.discreteTopology hO
  let φ : GaM M →* (GaM M ⧸ N) × F := (QuotientGroup.mk' N).prod ρ
  have hφ : Continuous φ := QuotientGroup.continuous_mk.prodMk hc
  have : CompactSpace φ.range := isCompact_iff_compactSpace.1 (isCompact_range hφ)
  obtain ⟨y, hy⟩ := hG (Qb p) M (AlgebraicClosure M) φ.range φ.rangeRestrict S (hC p) hS
    (hφ.subtype_mk _) φ.rangeRestrict_surjective fun δ hδ =>
      Subtype.ext (Prod.ext ((QuotientGroup.eq_one_iff δ).2 (hδ N hN hO hI)) (hin δ hδ))
  let r : φ.range →* F := (MonoidHom.snd _ _).comp φ.range.subtype
  have hr : Continuous r := continuous_snd.comp continuous_subtype_val
  have hrs : Function.Surjective r := fun f => by
    obtain ⟨δ, rfl⟩ := hs f
    exact ⟨⟨φ δ, δ, rfl⟩, rfl⟩
  let A : Type := {t : φ.range →* GaM M ⧸ N // IsLocallyConstant t}
  let ev : A → Fin (2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M + S.card - 1) → GaM M ⧸ N := fun t i => t.1 (y i)
  have hev : Function.Injective ev := fun t t' h => by
    refine Subtype.ext (MonoidHom.ext fun z => ?_)
    have h1 : (Subgroup.closure (Set.range y)).topologicalClosure ≤ t.1.eqLocus t'.1 :=
      Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (by
        rintro _ ⟨i, rfl⟩
        exact congrFun h i)) (isClosed_eq t.2.continuous t'.2.continuous)
    exact h1 (hy ▸ Subgroup.mem_top z)
  have : Finite A := Finite.of_injective ev hev
  choose T hT using fun a : Fin m → GaM M ⧸ N => (he (GaM M ⧸ N) a).exists
  let u : (Fin m → GaM M ⧸ N) → A := fun a => ⟨(T a).comp r, (hT a).1.comp_continuous hr⟩
  have hu : Function.Injective u := fun a a' h => funext fun i => by
    obtain ⟨z, hz⟩ := hrs (e i)
    have h1 : T a (r z) = T a' (r z) := DFunLike.congr_fun (congrArg Subtype.val h) z
    rwa [hz, (hT a).2, (hT a').2] at h1
  have hb : Function.Bijective u := hu.bijective_of_nat_card_le (by
    refine (Nat.card_le_card_of_injective ev hev).trans (le_of_eq ?_)
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, ← hm, Nat.add_sub_cancel])
  obtain ⟨a, ha⟩ := hb.2 ⟨(MonoidHom.fst _ _).comp φ.range.subtype,
    (IsLocallyConstant.iff_continuous _).2 (continuous_fst.comp continuous_subtype_val)⟩
  have h1 : T a (ρ γ) = (γ : GaM M ⧸ N) := DFunLike.congr_fun (congrArg Subtype.val ha) ⟨φ γ, γ, rfl⟩
  rw [hγ, map_one] at h1
  exact (QuotientGroup.eq_one_iff γ).1 h1.symm

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain
