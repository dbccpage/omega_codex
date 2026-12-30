import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafTheoremInstance.Instance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.MaximalUnramifiedNorm.Norm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ResidueField.FiniteResidues

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Top

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

structure inertiaGaloisHypotheses (p : ℕ) [Fact p.Prime] : Prop where
  red : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0.integralSpanReduction p
  KPrimeExtensionsTotallyRamified : ∀ E : IntermediateField (completedMaxUnramified p) ℂ_[p], FiniteDimensional (completedMaxUnramified p) E →
    ∃ vp ∈ E, 0 < ‖vp‖ ∧ ‖vp‖ < 1 ∧ (∃ π ∈ completedMaxUnramified p, ‖π‖ = ‖vp‖ ^ Module.finrank (completedMaxUnramified p) E) ∧
      (∀ x ∈ completedMaxUnramified p, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖vp‖ ^ ((Module.finrank (completedMaxUnramified p) E : ℤ) * k)) ∧
      (∀ z ∈ E, ∃ a : Fin (Module.finrank (completedMaxUnramified p) E) → ℂ_[p], (∀ i, a i ∈ completedMaxUnramified p) ∧
        z = ∑ i, a i * vp ^ (i : ℕ))
  galK : ∀ (L : IntermediateField (completedMaxUnramified p) ℂ_[p]), FiniteDimensional (completedMaxUnramified p) L →
    IsGalois (completedMaxUnramified p) L →
    ∀ e : L ≃ₐ[completedMaxUnramified p] L, ∃ σ : padicInertiaSubgroup p, ∀ y : L, σ • (y : ℂ_[p]) = (e y : ℂ_[p])

theorem inertiaGaloisHypotheses.toTail2 {p : ℕ} [Fact p.Prime] (T : inertiaGaloisHypotheses p) : unramifiedDiscreteProps p :=
  AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0.unramifiedGaloisData_of_integralSpanReduction T.red (fun P hP hn hc => AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res.completedMaxUnramified_exists_norm_aeval_lt_one (p := p) P hP hn hc)
    T.KPrimeExtensionsTotallyRamified T.galK

theorem exists_leafBundleDecomposes_of_inertiaGaloisHypotheses {p : ℕ} [Fact p.Prime] (T : inertiaGaloisHypotheses p) (hp3 : 3 ≤ p)
    (hD : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Tate.AxAndTateNormalizedTraces (galoisDataOfUnramifiedDiscrete T.toTail2)) :
    ∃ (S : W4Base p ℂ_[p] (padicInertiaSubgroup p)) (L : LeafData S) (Y : leafFunctionData S L)
      (N : leafBundle S L Y), N.B.m = 2 ∧ leafBundleDecomposes N :=
  exists_rank_two_leafBundleDecomposes T.toTail2 hp3 hD

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Top
