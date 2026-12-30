import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.ConjugationCoboundary
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.LatticeMapPullback
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.CohomologyVanishing

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.S0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.FormDescentKernel AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace AbsoluteGrothendieck.TransportRankOne.Pair AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (p)

open Classical in
def r1_u_atEveryPrime (X : CtxAtEveryPrime p) (v : X.F) : padicInertiaSubgroup p → X.F := fun τ => if h : τ ∈ X.H0 then v⁻¹ * X.ρ ⟨τ, h⟩ v else 1

theorem r1_u_of_atEveryPrime (X : CtxAtEveryPrime p) (v : X.F) {τ : padicInertiaSubgroup p} (h : τ ∈ X.H0) : r1_u_atEveryPrime p X v τ = v⁻¹ * X.ρ ⟨τ, h⟩ v := by
  simp [r1_u_atEveryPrime, h]

theorem r1_rho_one_atEveryPrime (X : CtxAtEveryPrime p) (v : X.F) (h : (1 : padicInertiaSubgroup p) ∈ X.H0) : X.ρ ⟨1, h⟩ v = v := by
  rw [show (⟨1, h⟩ : X.H0) = 1 from rfl, map_one]
  rfl

theorem r1_u_cont_atEveryPrime (X : CtxAtEveryPrime p) (v : X.F) : ContinuousOn (r1_u_atEveryPrime p X v) X.H0 := by
  have hA : Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2 := X.hyp.1.2.2.2.2.1
  rw [continuousOn_iff_continuous_domRestrict]
  have he : Set.domRestrict (X.H0 : Set (padicInertiaSubgroup p)) (r1_u_atEveryPrime p X v) = fun τ : X.H0 => v⁻¹ * X.ρ τ v := by
    funext τ
    simp [Set.domRestrict, r1_u_atEveryPrime]
  rw [he]
  exact continuous_const.mul (hA.comp (continuous_id.prodMk continuous_const))

def cosetStabilizerSubgroupAtEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab) (v : X.F) :
    Subgroup (padicInertiaSubgroup p) where
  carrier := {τ | τ ∈ act.G ∧ ∃ h : τ ∈ X.H0, v⁻¹ * X.ρ ⟨τ, h⟩ v ∈ M.V}
  one_mem' := ⟨act.G.one_mem, X.H0.one_mem, by rw [r1_rho_one_atEveryPrime, inv_mul_cancel]; exact M.V.one_mem⟩
  mul_mem' := by
    rintro σ τ ⟨hσG, hσ, hσV⟩ ⟨hτG, hτ, hτV⟩
    refine ⟨act.G.mul_mem hσG hτG, X.H0.mul_mem hσ hτ, ?_⟩
    have e : X.ρ ⟨σ * τ, X.H0.mul_mem hσ hτ⟩ = X.ρ ⟨σ, hσ⟩ * X.ρ ⟨τ, hτ⟩ := by
      rw [← map_mul]; rfl
    rw [e, MulAut.mul_apply]
    have h2 : X.ρ ⟨σ, hσ⟩ (v⁻¹ * X.ρ ⟨τ, hτ⟩ v) ∈ M.V := (hP.2.1 ⟨σ, hσ⟩ hσG _).2 hτV
    have e2 : v⁻¹ * X.ρ ⟨σ, hσ⟩ (X.ρ ⟨τ, hτ⟩ v) =
        (v⁻¹ * X.ρ ⟨σ, hσ⟩ v) * X.ρ ⟨σ, hσ⟩ (v⁻¹ * X.ρ ⟨τ, hτ⟩ v) := by
      rw [map_mul, map_inv]; group
    rw [e2]
    exact M.V.mul_mem hσV h2
  inv_mem' := by
    rintro σ ⟨hσG, hσ, hσV⟩
    refine ⟨act.G.inv_mem hσG, X.H0.inv_mem hσ, ?_⟩
    have e : X.ρ ⟨σ⁻¹, X.H0.inv_mem hσ⟩ = (X.ρ ⟨σ, hσ⟩)⁻¹ := by rw [← map_inv]; rfl
    rw [e]
    refine (hP.2.1 ⟨σ, hσ⟩ hσG _).1 ?_
    have e2 : X.ρ ⟨σ, hσ⟩ (v⁻¹ * (X.ρ ⟨σ, hσ⟩)⁻¹ v) = (v⁻¹ * X.ρ ⟨σ, hσ⟩ v)⁻¹ := by
      rw [map_mul, map_inv, MulAut.inv_apply, MulEquiv.apply_symm_apply]; group
    rw [e2]
    exact M.V.inv_mem hσV

theorem isOpen_cosetStabilizerSubgroup_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (v : X.F) : IsOpen (cosetStabilizerSubgroupAtEveryPrime p X M act hP v : Set (padicInertiaSubgroup p)) := by
  have hS : IsOpen ((act.G : Set (padicInertiaSubgroup p)) ∩ ((X.H0 : Set (padicInertiaSubgroup p)) ∩ r1_u_atEveryPrime p X v ⁻¹' M.V)) :=
    act.G_open.inter ((r1_u_cont_atEveryPrime p X v).isOpen_inter_preimage X.hyp.1.2.1 M.ex.1)
  have h1 : r1_u_atEveryPrime p X v 1 ∈ M.V := by
    rw [r1_u_of_atEveryPrime p X v X.H0.one_mem, r1_rho_one_atEveryPrime, inv_mul_cancel]; exact M.V.one_mem
  refine Subgroup.isOpen_of_mem_nhds _
    (Filter.mem_of_superset (hS.mem_nhds ⟨act.G.one_mem, X.H0.one_mem, h1⟩) ?_)
  rintro τ ⟨hG, h0, hu⟩
  exact ⟨hG, h0, by rwa [Set.mem_preimage, r1_u_of_atEveryPrime p X v h0] at hu⟩

theorem cosetStabilizerSubgroup_le_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (v : X.F) : cosetStabilizerSubgroupAtEveryPrime p X M act hP v ≤ X.H0 := fun τ h => h.2.1
variable {p}

theorem r1_sym_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab) (v : X.F)
    (hN : ∀ w, w ∈ M.V ↔ v * w * v⁻¹ ∈ M.V) (q : M.B ≃ₗ[ℤ_[p]] M.B)
    (hq : ∀ w ∈ M.V, M.ab (v * w * v⁻¹) = q (M.ab w)) : ∃ y : SymAtEveryPrime M M, y.Conj v ∧ y.u = r1_u_atEveryPrime p X v := by
  refine ⟨⟨fun w => v * w * v⁻¹, ⟨fun w hw => (hN w).1 hw, fun w _ w' _ h => by simpa using h,
      fun w hw => ⟨v⁻¹ * w * v, (hN _).2 (by rwa [show v * (v⁻¹ * w * v) * v⁻¹ = w by group]), by group⟩⟩,
    fun w _ w' _ => by group, ((continuous_const.mul continuous_id).mul continuous_const).continuousOn,
    1, r1_u_atEveryPrime p X v, ⟨cosetStabilizerSubgroupAtEveryPrime p X M act hP v, isOpen_cosetStabilizerSubgroup_atEveryPrime p X M act hP v, cosetStabilizerSubgroup_le_atEveryPrime p X M act hP v,
      (r1_u_cont_atEveryPrime p X v).mono (cosetStabilizerSubgroup_le_atEveryPrime p X M act hP v), fun τ hτ => ?_⟩, q, hq⟩, ⟨rfl, fun w _ => rfl⟩, rfl⟩
  obtain ⟨-, h0, hV⟩ := hτ
  rw [Subtype.coe_eta] at hV
  rw [r1_u_of_atEveryPrime p X v τ.2, Subtype.coe_eta]
  refine ⟨hV, τ, by simp, fun w _ => ?_⟩
  simp only [map_mul, map_inv]
  group

theorem twisting_element_form_coboundary_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M') {k' : ℕ}
    (π : M'.B →ₗ[ℤ_[p]] M.B) (hV : M.IsModPowerKernel k' M'.V) (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w))
    (ι : Fin (M.d + 1) ↪ Fin (M'.d + 1)) (hι : ∀ j a, form (z'.c (ι j)) a = form (z.c j) (π a))
    {g : X.F} (hg : g ∈ M.V) :
    ∃ (W : Subgroup (padicInertiaSubgroup p)) (a : Fin (M'.d + 1) → ℂ_[p]), IsOpen (W : Set (padicInertiaSubgroup p)) ∧
      (∀ τ ∈ W, ∀ l, form (z'.c l) (M'.ab (r1_u_atEveryPrime p X g τ)) =
        chi p (τ : padicAbsGaloisGroup p) * (τ : padicAbsGaloisGroup p) • a l - a l) ∧
      ∀ j, a (ι j) = form (z.c j) (M.ab g) := by
  obtain ⟨-, -, act, c, up, U, hP, hFx, -⟩ := M'.ex
  obtain ⟨act0, -, -, -, -, -, -, -, hGo, -, hGk, hG⟩ := (((hEx.2.2.2 X).2.2 M).2.2.2.2 z).2
  have hw : ∀ j, ∃ K : Subgroup (padicInertiaSubgroup p), IsOpen (K : Set (padicInertiaSubgroup p)) ∧ K ≤ X.H0 ∧
      isCyclotomicEigenHom p X.ρ M'.V K 1 (fun w : M'.V => form (z'.c j) (M'.ab w)) := fun j => z'.c_wt j
  choose Kj hKo hKle hE using hw
  set W : Subgroup (padicInertiaSubgroup p) := cosetStabilizerSubgroupAtEveryPrime p X M' act hP g ⊓ ⨅ j, Kj j with hW
  have hWo : IsOpen (W : Set (padicInertiaSubgroup p)) := by
    rw [hW, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (isOpen_cosetStabilizerSubgroup_atEveryPrime p X M' act hP g).inter (isOpen_iInter_of_finite hKo)
  have hmem : ∀ {τ : padicInertiaSubgroup p}, τ ∈ W → τ ∈ X.H0 ∧ r1_u_atEveryPrime p X g τ ∈ M'.V ∧ τ ∈ act.G ∧ ∀ j, τ ∈ Kj j := fun hτ => by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := Subgroup.mem_inf.1 hτ
    exact ⟨h2, by rwa [r1_u_of_atEveryPrime p X g h2], h1, fun j => Subgroup.mem_iInf.1 h4 j⟩
  have hab := hP.2.2.1
  have hcoc : ∀ j, ∃ a : ℂ_[p], ∀ τ ∈ W, form (z'.c j) (M'.ab (r1_u_atEveryPrime p X g τ)) =
      GaussFieldAbelConverse.zc p ((inertiaCyclotomicChar p τ ^ (1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) * τ • a - a := by
    intro j
    refine GaussFieldAbelConverse.Ch.tate_twist_h1_cp_vanishes_atEveryPrime p W 1 (fun τ => form (z'.c j) (M'.ab (r1_u_atEveryPrime p X g τ))) (two_le_prime_periodMapRank_atEveryPrime X) hWo one_ne_zero ?_ ?_
    · have hc1 : ContinuousOn (fun τ => M'.ab (r1_u_atEveryPrime p X g τ)) W :=
        (continuousOn_pi.2 fun i => (hab i).1).comp ((r1_u_cont_atEveryPrime p X g).mono fun τ hτ => (hmem hτ).1)
          fun τ hτ => (hmem hτ).2.1
      exact (continuous_form_right (z'.c j)).comp_continuousOn hc1
    · intro τ hτ τ' hτ'
      obtain ⟨h0, hu, hτG, hτK⟩ := hmem hτ
      obtain ⟨h0', hu', -, -⟩ := hmem hτ'
      have hρ : X.ρ ⟨τ, h0⟩ (r1_u_atEveryPrime p X g τ') ∈ M'.V := (hP.2.1 ⟨τ, h0⟩ hτG _).2 hu'
      have e : r1_u_atEveryPrime p X g (τ * τ') = r1_u_atEveryPrime p X g τ * X.ρ ⟨τ, h0⟩ (r1_u_atEveryPrime p X g τ') := by
        rw [r1_u_of_atEveryPrime p X g (mul_mem h0 h0'), r1_u_of_atEveryPrime p X g h0, r1_u_of_atEveryPrime p X g h0',
          show (⟨τ * τ', mul_mem h0 h0'⟩ : X.H0) = ⟨τ, h0⟩ * ⟨τ', h0'⟩ from rfl, map_mul, MulAut.mul_apply,
          map_mul, map_inv]
        group
      show form (z'.c j) (M'.ab (r1_u_atEveryPrime p X g (τ * τ'))) = _
      rw [e, r1_ab_mul_atEveryPrime M' hu hρ, form_map_add]
      have hE' := (hE j).2 ⟨τ, h0⟩ (hτK j) ⟨_, hu'⟩ hρ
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
    obtain ⟨h0, hu, -⟩ := hmem hτW
    rw [ι.injective.extend_apply, hι, ← hπ _ hu, r1_u_of_atEveryPrime p X g h0,
      r1_ab_mul_atEveryPrime M (inv_mem hg) ((hGk ⟨τ, h0⟩ hτ0 g).2 hg), r1_ab_inv_atEveryPrime M hg, form_map_add, form_map_neg,
      hG ⟨τ, h0⟩ hτ0 g hg j, neg_add_eq_sub]
  · rw [Function.extend_apply' _ _ _ hl, ha l τ hτW, zpow_one]
    rfl

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
