import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.TwistingCoboundary
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.CohomologyVanishing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.TwistingClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.TransportFromSymmetry

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Pair

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem twistingClass_eq_coboundary_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M') {k' : ℕ}
    (π : M'.B →ₗ[ℤ_[p]] M.B) (hV : M.IsModPowerKernel k' M'.V) (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w))
    (ι : Fin (M.d + 1) ↪ Fin (M'.d + 1)) (hι : ∀ j a, form (z'.c (ι j)) a = form (z.c j) (π a))
    (y : SymAtEveryPrime M' M') {g : X.F} (hg : g ∈ M.V) (hy : y.Conj g) :
    ∃ (W : Subgroup (padicInertiaSubgroup p)) (a : Fin (M'.d + 1) → ℂ_[p]), IsOpen (W : Set (padicInertiaSubgroup p)) ∧
      (∀ τ ∈ W, ∀ l, form (z'.c l) (M'.ab (y.u τ)) = chi p (τ : padicAbsGaloisGroup p) * (τ : padicAbsGaloisGroup p) • a l - a l) ∧
      ∀ j, a (ι j) = form (z.c j) (M.ab g) := by
  obtain ⟨H, hHo, hHle, hHc, hH'⟩ := y.tw
  obtain ⟨-, -, act, c, up, U, hP, hFx, -⟩ := M'.ex
  obtain ⟨act0, -, -, -, -, -, -, -, hGo, -, hGk, hG⟩ := (((hEx.2.2.2 X).2.2 M).2.2.2.2 z).2
  have hR : 2 ≤ M'.R := ((hEx.2.2.2 X).2.2 M').1
  have hw : ∀ j, ∃ K : Subgroup (padicInertiaSubgroup p), IsOpen (K : Set (padicInertiaSubgroup p)) ∧ K ≤ X.H0 ∧
      isCyclotomicEigenHom p X.ρ M'.V K 1 (fun w : M'.V => form (z'.c j) (M'.ab w)) := fun j => z'.c_wt j
  choose Kj hKo hKle hE using hw
  set W : Subgroup (padicInertiaSubgroup p) := H ⊓ act.G ⊓ ⨅ j, Kj j with hW
  have hWo : IsOpen (W : Set (padicInertiaSubgroup p)) := by
    rw [hW, Subgroup.coe_inf, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (hHo.inter act.G_open).inter (isOpen_iInter_of_finite hKo)
  have hmem : ∀ {τ : padicInertiaSubgroup p}, τ ∈ W → τ ∈ H ∧ τ ∈ act.G ∧ ∀ j, τ ∈ Kj j := fun hτ =>
    ⟨(Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hτ).1).1, (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hτ).1).2,
      fun j => Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hτ).2 j⟩
  have hab := hP.2.2.1
  have hcoc : ∀ j, ∃ a : ℂ_[p], ∀ τ ∈ W, form (z'.c j) (M'.ab (y.u τ)) =
      GaussFieldAbelConverse.zc p ((inertiaCyclotomicChar p τ ^ (1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) * τ • a - a := by
    intro j
    refine GaussFieldAbelConverse.Ch.tate_twist_h1_cp_vanishes_atEveryPrime p W 1 (fun τ => form (z'.c j) (M'.ab (y.u τ))) (context_two_le_prime_atEveryPrime X) hWo one_ne_zero ?_ ?_
    · have hc1 : ContinuousOn (fun τ => M'.ab (y.u τ)) W :=
        (continuousOn_pi.2 fun i => (hab i).1).comp (hHc.mono fun τ hτ => (hmem hτ).1)
          fun τ hτ => (hH' ⟨τ, hHle (hmem hτ).1⟩ (hmem hτ).1).1
      exact (continuous_form_right (z'.c j)).comp_continuousOn hc1
    · intro τ hτ τ' hτ'
      obtain ⟨hτH, hτG, hτK⟩ := hmem hτ
      obtain ⟨hτH', hτG', -⟩ := hmem hτ'
      have h0 : τ ∈ X.H0 := hHle hτH
      have h0' : τ' ∈ X.H0 := hHle hτH'
      have e := symmetry_twist_cocycle_atEveryPrime y act hP U hFx hR H hH' ⟨τ, h0⟩ ⟨τ', h0'⟩ hτH hτH' hτG hτG'
      have hu' : y.u τ' ∈ M'.V := (hH' ⟨τ', h0'⟩ hτH').1
      have hρ : X.ρ ⟨τ, h0⟩ (y.u τ') ∈ M'.V := (hP.2.1 ⟨τ, h0⟩ hτG _).2 hu'
      show form (z'.c j) (M'.ab (y.u (τ * τ'))) = _
      rw [show τ * τ' = ((⟨τ, h0⟩ * ⟨τ', h0'⟩ : X.H0) : padicInertiaSubgroup p) from rfl, e, form_map_add]
      have hE' := (hE j).2 ⟨τ, h0⟩ (hτK j) ⟨y.u τ', hu'⟩ hρ
      simp only at hE'
      rw [hE']
      rfl
  choose a ha using hcoc
  refine ⟨W ⊓ act0.G, Function.extend ι (fun j => form (z.c j) (M.ab g)) a, ?_, fun τ hτ l => ?_,
    fun j => ι.injective.extend_apply _ _ j⟩
  · rw [Subgroup.coe_inf]
    exact hWo.inter hGo
  obtain ⟨hτW, hτ0⟩ := Subgroup.mem_inf.1 hτ
  by_cases hl : ∃ j, ι j = l
  · obtain ⟨j, rfl⟩ := hl
    obtain ⟨hτH, hτG, -⟩ := hmem hτW
    have h0 : τ ∈ X.H0 := hHle hτH
    obtain ⟨hu, τ1, h1, h2⟩ := hH' ⟨τ, h0⟩ hτH
    have h3 := u_ab_atEveryPrime hEx π hV hπ y hg hy ⟨τ, h0⟩ τ1 hu h1 h2 (hP.2.1 ⟨τ, h0⟩ hτG)
      ((hGk ⟨τ, h0⟩ hτ0 g).2 hg)
    rw [ι.injective.extend_apply, hι, ← hπ _ hu]
    refine (congrArg (form (z.c j)) h3).trans ?_
    rw [sub_eq_add_neg, form_map_add, form_map_neg, hG ⟨τ, h0⟩ hτ0 g hg j, ← sub_eq_add_neg]
  · rw [Function.extend_apply' _ _ _ hl, ha l τ hτW, zpow_one]
    rfl

end

end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
