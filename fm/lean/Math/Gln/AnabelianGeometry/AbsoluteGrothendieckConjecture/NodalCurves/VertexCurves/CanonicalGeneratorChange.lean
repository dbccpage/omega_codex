import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.PowersFiniteQuotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.Rank
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Valuation

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {π : (Ω ≃ₐ[M] Ω) →* F}

theorem nu_change (hPow : Pow_Cut p) (hc : Continuous π) (hF : ProP p F) {ε ε0 : ℕ → k}
    (hε : Eps p ε) {b : ℤ_[p]} (hb : ∀ e : ℕ, ε0 e = ε e ^ (PadicInt.toZModPow e b).val) {V : Place k M}
    {O : ValuationSubring Ω} {γ γ0 : Ω ≃ₐ[M] Ω} (hγ : NuO p ε V O γ) (hγ0 : NuO p ε0 V O γ0) :
    IsPadicPower₄ p (π γ) b (π γ0) := by
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_isUnif_thm V
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed M
  apply padic_pow_of_finite_quotients hF b
  intro N _ hNo e he
  have hq : NeZero (p ^ e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : Finite (F ⧸ N) := Nat.finite_of_card_ne_zero (by
    rw [← Subgroup.index_eq_card, he]; exact hq.ne)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω t) (Nat.pos_of_ne_zero hq.ne)
  have h5 := (hPow k M Ω ε V hε).2.2 O γ γ0 t e (PadicInt.toZModPow e b).val r (F ⧸ N)
    ((QuotientGroup.mk' N).comp π) hγ hγ0.1 ht (by rw [← Subgroup.index_eq_card, he])
    (as_lc_of_ker _ (N.comap π) (hNo.preimage hc) fun v hv => (QuotientGroup.eq_one_iff _).2 hv) hr
    (by rw [hγ0.2 t e r ht hr, hb e, map_pow, map_pow])
  exact h5

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
