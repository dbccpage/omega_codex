import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CurveQuotient.QuotientAlgebraicallyClosed
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverStatement

namespace AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped IntermediateField
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem curve_quotient_is_line : AbsoluteGrothendieck.LocalLinesDensityOne.Quo_Cut p := by
  intro Mf _ _ _ _ _ Γ _ pg am m n' b cb hpg hsemi hfin hb hc hcl0 hcl20 hg
  have hsem : ∀ e : Γ, ∀ s : AbsoluteGrothendieck.L0.Qb p, am e (algebraMap (AbsoluteGrothendieck.L0.Qb p) Mf s) ∈
      Set.range (algebraMap (AbsoluteGrothendieck.L0.Qb p) Mf) := fun e s => ⟨pg e s, (hsemi e s).symm⟩
  have hK : ∀ e ∈ pg.ker, ∀ s, am e (algebraMap (AbsoluteGrothendieck.L0.Qb p) Mf s) = algebraMap (AbsoluteGrothendieck.L0.Qb p) Mf s :=
    fun e he s => by rw [hsemi e s, (MonoidHom.mem_ker).1 he]; rfl
  obtain ⟨t, a, ha, htr, hfd, hinv, hfix, hzero, hpole, hstab, hgal⟩ :=
    exists_quotient_coordinate_algClosed am pg.ker b cb hsem hK hb hc hcl0 hcl20 hg
  have hQ : ∀ c, a c ∈ Set.range (algebraMap ℚ_[p] (AbsoluteGrothendieck.L0.Qb p)) := fun c =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (a c)).2 fun σ => by
      obtain ⟨e, rfl⟩ := hpg σ
      exact hgal e c _ (hsemi e (a c))
  choose y hy using hQ
  refine ⟨t, y, fun c c' h => ha (by rw [← hy c, ← hy c', h]), htr, hfd, hinv, hfix, fun V c => ?_, hpole,
    hstab⟩
  rw [ValuationSubring.mem_nonunits_iff, hy c]
  exact hzero V c

end
end AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
