import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestDefs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.CapCommutation
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Bounded
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.CoefficientModuleNaturality
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.TwistedCoefficientModule
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.TwistedBound
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.TwistedModule
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open Ch _root_.ArtinAllFields.Cx Sh ArtinAllFields.Zeta
variable {p n M Q q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']

theorem NeatLevel.exists_hyp (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) (pos : n ≠ 0) (s : ℕ) : ∃ Bd, ∀ (R F : Type) [CommRing R] [Algebra ℤ_[p] R] [IsSt p R]
    [AddCommGroup F] [Module R F] [Module.Free R F] (S T) (w : GA K n → Rˣ) (χ : (Af K)ˣ →* Rˣ), (p : R) = 0 → IsLev p S → IsLev p T → S ⊆ T → T.ncard ≤ s → IsClassFn T χ →
    (∀ a ∈ 𝔫.fine X S, ∀ b ∈ 𝔫.fine X S, w (a * b) = w a * w b) → (∃ U ∈ nhds 1, ∀ a ∈ 𝔫.fine X S, part S a ∈ U → w a = 1) →
    let π₀ := indSub {b : _ × Unit × R | b.1 ∈ 𝔫.fine X S ∧ b.2.2 = w b.1} (.trivial R Unit F)
    ∃ π : Submodule R (GA K n → F), (T = S → χ = 1 → π = π₀) ∧ (∀ f, X.twist (fun z => (χ z : R)) f ∈ coef T (cong p K n) π ↔ f ∈ coef S (cong p K n) π₀) ∧
      let H : Hyp n R X T := ⟨F, π, ∅, ∅⟩
      ExactAbove H.low.Ch Bd ∧ (∃ b, ExactAbove (H.high 1 {true}).Ch b) ∧ ∀ (q e : ℕ) [NeZero q], q = p ^ (e + 1) → FrameConstruction.Deforms q H ∧ FrameConstruction.Deforms q (H.ext q) := by
  obtain ⟨Bd, hBd⟩ := ArtinAllFieldsProofs.FineGroupModule.exists_bound_low_tw X 𝔫 s
  refine ⟨Bd, fun R F _ _ _ _ _ _ S T w χ hp lS lT le hs c mul sm => ?_⟩
  intro π₀
  refine ⟨ArtinAllFieldsProofs.FineGroupModule.piTw X S T χ π₀, fun e h1 => ?_, ArtinAllFieldsProofs.FineGroupModule.twist_mem_piTw X le c π₀, ?_⟩
  · subst e h1
    rw [ArtinAllFieldsProofs.FineGroupModule.piTw_one]
    exact ArtinAllFieldsProofs.FineGroupModule.pi_piZero_self X 𝔫 sm
  · exact ⟨hBd R F S T w χ hp lS lT le hs c, ArtinAllFieldsProofs.FineGroupModule.exists_bound_high_tw X 𝔫 pos R F S T w χ hp lS lT le c,
      fun q e _ hq => ⟨ArtinAllFieldsProofs.FineGroupModule.deforms_tw X 𝔫 R F χ c lS lT le mul sm q,
        ArtinAllFieldsProofs.FineGroupModule.deforms_ext_tw X 𝔫 R F χ c lS lT le mul sm q⟩⟩

end ArtinAllFields.EF.BlockStep₂
