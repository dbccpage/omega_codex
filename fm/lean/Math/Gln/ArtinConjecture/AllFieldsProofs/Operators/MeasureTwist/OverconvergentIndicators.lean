import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.TwoMaps
import Gln.ArtinConjecture.AllFieldsProofs.Operators.OverconvergentIndicators.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.CentralActionTwist
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ}
  [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)


variable (N) in
theorem over_maps (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [PComplete p O]
    [Algebra (Z2 p) O] [Module.Finite (Z2 p) O] (η : G →* Oˣ) (hη : ∀ g, (η g : O) - 1 ∈ maximalIdeal O) (hfin : ∃ n, 0 < n ∧ ∀ g, η g ^ n = 1)
    (V : Set (GL (Fin N) K)) (hV : IsTest .univ V) (z : (Z2 p)ˣ) (α : Pole p (F.Idx N)) :
    (mE F s N S O η hη (fun x => if cen N F z * x ∈ V then (1 : E.𝔸 O) else 0) α).IsOver ∧
      (mT F s N S O η hη (fun x => if cen N F z * x ∈ V then (1 : E.𝔸 O) else 0) α).IsOver := by
  set U : Set (GL (Fin N) K) := (fun x => cen N F z * x) ⁻¹' V with hUdef
  have hU : IsTest .univ U := by
    have t := LocalMeasure.test_pre hV (cen N F z) 1
    simpa only [LocalMeasure.pre, mul_one, Set.preimage_univ] using t
  constructor
  · have e : (fun g : GL (Fin N) K => (η (S.π g.det))⁻¹.val • E.twist η hη (if cen N F z * g ∈ V then (1 : E.𝔸 O) else 0)) =
        fun g => algebraMap O (E.𝔸 O) (if g ∈ U then (η (S.π g.det))⁻¹.val else 0) := funext fun g => by
      by_cases h : cen N F z * g ∈ V
      · have hg : g ∈ U := h
        rw [if_pos h, if_pos hg, map_one, Algebra.smul_def, mul_one]
      · have hg : g ∉ U := h
        rw [if_neg h, if_neg hg, map_zero, smul_zero, map_zero]
    unfold mE
    rw [e]
    exact ArtinAllFieldsProofs.FiniteOrderDeterminantChar.isOver_mu_schwartz F s S O (ArtinAllFieldsProofs.FiniteOrderDeterminantChar.isSch_ite hU (ArtinAllFieldsProofs.FiniteOrderDeterminantChar.isLocallyConstant_char S η hη hfin)) α
  · have e : (fun g : GL (Fin N) K => if cen N F z * g ∈ V then (1 : E.𝔸 O) else 0) =
        fun g => algebraMap O (E.𝔸 O) (if g ∈ U then (1 : O) else 0) := funext fun g => by
      by_cases h : cen N F z * g ∈ V
      · have hg : g ∈ U := h
        rw [if_pos h, if_pos hg, map_one]
      · have hg : g ∉ U := h
        rw [if_neg h, if_neg hg, map_zero]
    unfold mT
    rw [e]
    obtain ⟨c, m, h⟩ := ArtinAllFieldsProofs.FiniteOrderDeterminantChar.isOver_mu_schwartz F s S O (ArtinAllFieldsProofs.FiniteOrderDeterminantChar.isSch_ite hU (IsLocallyConstant.const (1 : O))) α
    obtain ⟨n, hn⟩ := (Edge.extends_twist E η hη).exists_over
    exact ⟨_, _, hn c m _ h⟩

end ArtinAllFieldsProofs.CentralActionTwist
