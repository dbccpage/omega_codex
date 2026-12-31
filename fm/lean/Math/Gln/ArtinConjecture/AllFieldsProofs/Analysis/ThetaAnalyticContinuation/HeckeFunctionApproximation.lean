import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Measures
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.ZetaMeasureAdditivity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ThetaMeasures.MeasureCoefficientBound
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
  {B : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B] {P : Par N} {ρ : GL (Fin N) K → B} {Z : (G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] Λ}
  {θ : E.𝔸 Λ} {z : Kˣ} {ω : Λ}

theorem exists_compactSupport_approx_heckeFunction (hρ : P.IsSub ρ) (e : ℕ) : ∃ g : GL (Fin N) K → B, ArtinSoluble.L.Loc.IsCc g ∧ ∀ x, (p : B) ^ e ∣ P.hk ρ 1 x - g x := by
  classical
  obtain ⟨c, hc⟩ := zm.pow_dvd_heckeFunction_mul_sub₂ (P := P) hρ
  let L := lev K N (c + e)
  let g : GL (Fin N) K → B := fun x => P.hk ρ 1 (QuotientGroup.mk (s := L) x).out
  have rep (x : GL (Fin N) K) : ∃ u ∈ L, (QuotientGroup.mk (s := L) x).out = x * u := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul L x
    exact ⟨h, h.2, hh⟩
  refine ⟨g, ⟨?_, ?_⟩, fun x => ?_⟩
  · refine (IsLocallyConstant.iff_eventually_eq g).2 fun x => (Overconvergence.ev_lev x (c + e)).mono ?_
    rintro _ ⟨u, hu, rfl⟩
    have q : (QuotientGroup.mk (s := L) (x * u)) = QuotientGroup.mk (s := L) x :=
      (QuotientGroup.eq (s := L)).2 (by rw [mul_inv_rev, inv_mul_cancel_right]; exact inv_mem hu)
    show P.hk ρ 1 (QuotientGroup.mk (s := L) (x * u)).out = P.hk ρ 1 (QuotientGroup.mk (s := L) x).out
    rw [q]
  · refine HasCompactSupport.intro Vec.RationalInterpolation.isCompact_cpt fun x hx => ?_
    obtain ⟨u, hu, e'⟩ := rep x
    show P.hk ρ 1 _ = 0
    rw [e']
    refine zm.hk_eq_zero_of_notMem_cpt fun h => hx ?_
    have hu' : u ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N := Circ.iw_le_cptG (lev_le hu)
    have := mul_mem (show x * u ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N from h) (inv_mem hu')
    rwa [mul_inv_cancel_right] at this
  · obtain ⟨u, hu, e'⟩ := rep x
    show _ ∣ P.hk ρ 1 x - P.hk ρ 1 _
    rw [e', ← neg_sub]
    exact (hc e x u hu).neg_right

end ThetaMeasures.MeasureCoefficientBound
