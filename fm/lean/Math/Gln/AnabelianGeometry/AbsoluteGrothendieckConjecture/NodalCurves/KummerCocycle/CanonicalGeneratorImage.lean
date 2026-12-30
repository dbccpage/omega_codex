import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.FractionalValuation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.IntermediateStatements

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

omit [T2Space F] in
theorem canonical_generator_image_eq (hPow : AbsoluteGrothendieck.CurveSurfaceGroup.Pow_Cut p) (hF : ProP p F) (π : GaM M →* F) (hc : Continuous π)
    {ε : ℕ → Qb p} (hε : AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε) {V : Place (Qb p) M} {O : ValuationSubring (AlgebraicClosure M)}
    {γ1 γ2 : GaM M} (h1 : AbsoluteGrothendieck.CurveSurfaceGroup.NuO p ε V O γ1) (h2 : AbsoluteGrothendieck.CurveSurfaceGroup.NuO p ε V O γ2) : π γ1 = π γ2 := by
  have hp : p.Prime := Fact.out
  by_contra hne
  have hx : (π γ1)⁻¹ * π γ2 ≠ 1 := fun h => hne (inv_mul_eq_one.1 h)
  obtain ⟨N, hNo, hNn, hN⟩ := exists_open_normal_not_mem hx
  obtain ⟨b, hb⟩ := hF N hNo hNn
  have : N.Normal := hNn
  have : N.FiniteIndex := ⟨by rw [hb]; exact pow_ne_zero _ hp.ne_zero⟩
  let φ : GaM M →* F ⧸ N := (QuotientGroup.mk' N).comp π
  have hφ : IsLocallyConstant φ := AbsoluteGrothendieck.CurveSurfaceGroup.isLocallyConstant_of_eq_one_on_open φ (π ⁻¹' N) (hNo.preimage hc) (by simp [N.one_mem])
    fun u hu => (QuotientGroup.eq_one_iff _).2 hu
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M (AlgebraicClosure M) t)
    (pow_pos hp.pos b)
  have hcard : Nat.card (F ⧸ N) ∣ p ^ b := by rw [← hb]; rfl
  have key := (hPow (Qb p) M (AlgebraicClosure M) ε V hε).2.2 O γ1 γ2 t b 1 r (F ⧸ N) φ h1 h2.1 ht hcard hφ hr
    (by rw [pow_one]; exact h2.2 t b r ht hr)
  rw [pow_one] at key
  exact hN (QuotientGroup.eq.1 key.symm)

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
