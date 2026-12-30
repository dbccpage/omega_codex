import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.TransportFromSymmetry
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCocycleStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.TwistCocycle

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem context_two_le_prime_atEveryPrime (X : CtxAtEveryPrime p) : 2 ≤ p := by
  have h2 : 2 ≤ p := X.hyp.1.1
  have h3 := (Fact.out : p.Prime).two_le
  omega

theorem exists_transport_of_latticeMatrix₂_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hEm : EmbeddingStatement p) (hH1 : GaussFieldAbelConverse.TateTwistH1VanishingCpAtEveryPrime) (X X1 : CtxAtEveryPrime p) (M : ModAtEveryPrime X)
    (M1 : ModAtEveryPrime X1) (z : PtAtEveryPrime M) (z1 : PtAtEveryPrime M1) (y : SymAtEveryPrime M M1) (N : Matrix (Fin (M1.d + 1)) (Fin (M.d + 1)) ℂ_[p])
    (hL : y.Lat z z1 N) : ∃ t : TrAtEveryPrime z z1, t.y = y ∧ t.N = N := by
  obtain ⟨H, hHo, hHle, hHc, hH'⟩ := y.tw
  obtain ⟨-, -, act, c, up, U, hP, hFx, -⟩ := M.ex
  have hR : 2 ≤ M.R := ((hEx.2.2.2 X).2.2 M).1
  have hw : ∀ j, ∃ K : Subgroup (padicInertiaSubgroup p), IsOpen (K : Set (padicInertiaSubgroup p)) ∧ K ≤ X.H0 ∧
      isCyclotomicEigenHom p X.ρ M.V K 1 (fun w : M.V => form (z.c j) (M.ab w)) := fun j => z.c_wt j
  choose Kj hKo hKle hE using hw
  set W : Subgroup (padicInertiaSubgroup p) := H ⊓ act.G ⊓ ⨅ j, Kj j with hW
  have hWo : IsOpen (W : Set (padicInertiaSubgroup p)) := by
    rw [hW, Subgroup.coe_inf, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (hHo.inter act.G_open).inter (isOpen_iInter_of_finite hKo)
  have hmem : ∀ {τ : padicInertiaSubgroup p}, τ ∈ W → τ ∈ H ∧ τ ∈ act.G ∧ ∀ j, τ ∈ Kj j := fun hτ =>
    ⟨(Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hτ).1).1, (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hτ).1).2,
      fun j => Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hτ).2 j⟩
  have hab := hP.2.2.1
  have hcoc : ∀ j, ∃ a : ℂ_[p], ∀ τ ∈ W, form (z.c j) (M.ab (y.u τ)) =
      GaussFieldAbelConverse.zc p ((inertiaCyclotomicChar p τ ^ (1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) * τ • a - a := by
    intro j
    refine hH1 p W 1 (fun τ => form (z.c j) (M.ab (y.u τ))) (context_two_le_prime_atEveryPrime X) hWo one_ne_zero ?_ ?_
    · have hc1 : ContinuousOn (fun τ => M.ab (y.u τ)) W :=
        (continuousOn_pi.2 fun i => (hab i).1).comp (hHc.mono fun τ hτ => (hmem hτ).1)
          fun τ hτ => (hH' ⟨τ, hHle (hmem hτ).1⟩ (hmem hτ).1).1
      exact (continuous_form_right (z.c j)).comp_continuousOn hc1
    · intro τ hτ τ' hτ'
      obtain ⟨hτH, hτG, hτK⟩ := hmem hτ
      obtain ⟨hτH', hτG', -⟩ := hmem hτ'
      have h0 : τ ∈ X.H0 := hHle hτH
      have h0' : τ' ∈ X.H0 := hHle hτH'
      have e := symmetry_twist_cocycle_atEveryPrime y act hP U hFx hR H hH' ⟨τ, h0⟩ ⟨τ', h0'⟩ hτH hτH' hτG hτG'
      have hu' : y.u τ' ∈ M.V := (hH' ⟨τ', h0'⟩ hτH').1
      have hρ : X.ρ ⟨τ, h0⟩ (y.u τ') ∈ M.V := (hP.2.1 ⟨τ, h0⟩ hτG _).2 hu'
      show form (z.c j) (M.ab (y.u (τ * τ'))) = _
      rw [show τ * τ' = ((⟨τ, h0⟩ * ⟨τ', h0'⟩ : X.H0) : padicInertiaSubgroup p) from rfl, e, form_map_add]
      have hE' := (hE j).2 ⟨τ, h0⟩ (hτK j) ⟨y.u τ', hu'⟩ hρ
      simp only at hE'
      rw [hE']
      rfl
  choose a ha using hcoc
  obtain ⟨N', hN'n, hNN', hN'N⟩ := hL.2.1
  obtain ⟨φ, hφn, hφio, hφθ, hφs⟩ := (hEm _ _ z.G z1.G y.σ N N' hL.1 hN'n hN'N).1
  refine ⟨⟨y, N, hL, RingEquiv.ofBijective φ ⟨φ.injective, hφs hNN'⟩, hφn, hφio, hφθ, a,
    ⟨W, hWo, fun τ hτ j => ?_⟩⟩, rfl, rfl⟩
  rw [ha j τ hτ, zpow_one]
  rfl

end

end AbsoluteGrothendieck.TransportRankOne.Pair
