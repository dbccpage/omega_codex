import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.Notation

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W71.Ch
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {M : Mod X}

theorem freeCover_beta_eq_sum (z : Pt M) (a : M.B) : z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1) := by
  simp only [Pt.β, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [form_eq_sum_form_single, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring

theorem freeCover_beta_mem_FF (z : Pt M) (a : M.B) : z.β a ∈ z.G.FF :=
  z.G.FF.sum_mem fun j _ => z.G.FF.mul_mem (theta_mem_baseField z.G j) (pointMap_io_mem_FF z.G _)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W71.Ch
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W71.Ch
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X}

theorem three_le_prime_of_ctx₂ (X : Ctx p) : 3 ≤ p := by
  have h1 := X.hyp.1.1
  have h2 := (Fact.out : p.Prime).two_le
  omega

theorem chi_mul_apply_beta_ab₂ (z : Pt M) {U : Subgroup (padicInertiaSubgroup p)} (hU : z.Grp U) {σ : RingAut z.G.CC} (u : X.H0)
    (hu : (u : padicInertiaSubgroup p) ∈ U) (h : z.G.IsIsometricAutomorphismOver σ (u : padicInertiaSubgroup p)) {v : X.F} (hv : v ∈ M.V) :
    z.G.io (chi p (u : padicInertiaSubgroup p)) * σ (z.β (M.ab v)) = z.β (M.ab (X.ρ u v)) := by
  simp only [Pt.β, map_sum, map_mul, h.2.1, h.2.2, hU.2.2.2 u hu v hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W71.Ch
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W71.Ch
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {M : Mod X}

theorem exists_arithmetic_form_torsor_cocycle₂ (hEx : MarkedGroupDataExist₂ p) (hAr : ArithmeticFormsExistDense p) (hR : GaussFieldAbelConverse.RestrictionStatement) (hX1 : GaussFieldAbelConverse.AxFixedFieldsTwistedInvariants) (z : Pt M)
    (hc : holomorphicClosureProperties z.β) (hi : ∀ a, z.β a = 0 → a = 0) {c0 : ℝ} (c00 : 0 < c0) (hl : ∀ a, c0 * ‖a‖ ≤ ‖z.β a‖)
    (y : z.G.CC) (U0 : Subgroup (padicInertiaSubgroup p)) (hU0 : IsOpen (U0 : Set (padicInertiaSubgroup p))) {ε : ℝ} (ε0 : 0 < ε)
    (hy : ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U0 → z.G.IsIsometricAutomorphismOver σ u → ‖z.G.io (chi p u) * σ y - y‖ < ε →
      Eqv z.β y (z.G.io (chi p u) * σ y)) :
    ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
      (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL)) (res : isometricAutFixing A.H →* A.U) (ρ : GaussFieldAbelConverse.Rep A.U M.h) (P : isometricAutFixing A.H → M.B),
      A.io = z.G.io ∧ A.U ≤ U0 ∧ A.U ≤ X.H0 ∧ GaussFieldAbelConverse.IsRes A res ∧ (∀ a, Continuous fun u : A.U => ρ u a) ∧ GaussFieldAbelConverse.Clean ρ ∧
      GaussFieldAbelConverse.Coc A res ρ P ∧ (∀ τ : isometricAutFixing L, P (GaussFieldAbelConverse.inc A τ) = z.P y (fixingAutInclusion₂ (baseField_le_of_genOver hL) τ)) ∧
      (∀ τ : isometricAutFixing L, Eqv z.β y (τ.1 y)) ∧
      ∀ (u : A.U) (u' : X.H0), (u' : padicInertiaSubgroup p) = u → ∀ v ∈ M.V, X.ρ u' v ∈ M.V ∧ ρ u (M.ab v) = M.ab (X.ρ u' v) := by
  obtain ⟨-, act, c, up, U, hP, -, hB, hcz, hG⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  obtain ⟨L, x0, F, hL, A, hio, hU, hn⟩ := hAr _ z.G (U0 ⊓ act.G ⊓ cyclotomicNearOneSubgroup (ε / (‖y‖ + 1)) (by positivity))
    ((hU0.inter act.G_open).inter (isOpen_cyclotomicNearOneSubgroup _ _)) {y} ε ε0
  obtain ⟨ya, hya, hyd⟩ := hn y (Finset.mem_singleton_self y)
  obtain ⟨⟨res, hres⟩, -, -, hden, hrs⟩ := hR p z.G.CC (z.G.ext hL) A
  obtain ⟨-, hker, -, -, hcont, -⟩ := hrs res hres
  have hm : ∀ u : A.U, (u : padicInertiaSubgroup p) ∈ U0 ⊓ act.G ⊓ cyclotomicNearOneSubgroup (ε / (‖y‖ + 1)) (by positivity) := fun u => hU ▸ u.2
  obtain ⟨ρ, hρ⟩ := exists_rep_toV_eq_act act hB.1.1 A.U fun u hu => (hm ⟨u, hu⟩).1.2
  have hov : ∀ σ : isometricAutFixing A.H, z.G.IsIsometricAutomorphismOver σ.1 (res σ : padicInertiaSubgroup p) := fun σ =>
    ⟨σ.2.1, fun a => by have := hres σ a; rwa [hio] at this,
      fun k => σ.2.2 _ (GaussFieldAbelConverse.GaloisRestriction.re_H0_le A (GaussFieldAbelConverse.GaloisRestriction.re_y_H0 A k))⟩
  have hab : ∀ (u : A.U) (u' : X.H0), (u' : padicInertiaSubgroup p) = u → ∀ v ∈ M.V,
      X.ρ u' v ∈ M.V ∧ ρ u (M.ab v) = M.ab (X.ρ u' v) := fun u u' e v hv =>
    ⟨(hP.2.1 u' (e ▸ (hm u).1.2) v).mpr hv, toV_inj (by
      rw [hρ, ← e]
      exact funext fun i => (hP.2.2.2.2 u' (e ▸ (hm u).1.2) v hv i).symm)⟩
  have hβ : ∀ (σ : isometricAutFixing A.H) a, z.β (ρ (res σ) a) = z.G.io (chi p (res σ : padicInertiaSubgroup p)) * σ.1 (z.β a) := by
    intro σ a
    obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
    rw [(hab (res σ) ⟨_, hP.1 (hm _).1.2⟩ rfl v hv).2]
    exact (chi_mul_apply_beta_ab₂ z hG ⟨_, hP.1 (hm _).1.2⟩ (hm _).1.2 (hov σ) hv).symm
  have hE : ∀ σ : isometricAutFixing A.H, ∃ a, z.β a = z.G.io (chi p (res σ : padicInertiaSubgroup p)) * σ.1 y - y := fun σ => by
    obtain ⟨a, ha⟩ := hy σ.1 _ (hm _).1.1 (hov σ) (norm_chi_mul_map_sub_lt σ.2.1 (σ.2.2 ya hya) ε0 hyd (hm _).2)
    exact ⟨a, by rw [ha]; ring⟩
  choose P hPP using hE
  have hcoc : ∀ σ τ : isometricAutFixing A.H, P (σ * τ) = P σ + ρ (res σ) (P τ) := fun σ τ => eq_of_beta_eq hc hi (by
    rw [hc.add, hβ, hPP, hPP, hPP, map_mul res, map_sub, map_mul σ.1, (hov σ).2.1, smul_chi_eq_chi]
    simp only [Subgroup.coe_mul, chi_map_mul, map_mul]
    change _ * σ.1 (τ.1 y) - y = _
    ring)
  have hinc : ∀ τ : isometricAutFixing L, z.β (P (GaussFieldAbelConverse.inc A τ)) = τ.1 y - y := fun τ => by
    rw [hPP, (hker (GaussFieldAbelConverse.inc A τ)).mpr τ.2.2]
    simp only [OneMemClass.coe_one, chi_map_one, map_one, one_mul]
    rfl
  have hEq : ∀ τ : isometricAutFixing L, Eqv z.β y (τ.1 y) := fun τ => ⟨_, by rw [hinc τ]; ring⟩
  refine ⟨L, x0, F, hL, A, res, ρ, P, hio, fun u hu => (hm ⟨u, hu⟩).1.1, fun u hu => hP.1 (hm ⟨u, hu⟩).1.2, hres,
    fun a => ?_, fun V hV a ha => ?_, ⟨hcoc, fun i k => ?_⟩,
    fun τ => eq_of_beta_eq hc hi ((hinc τ).trans (beta_PP_eq_sub (σ := fixingAutInclusion₂ (baseField_le_of_genOver hL) τ) (hEq τ)).symm), hEq, hab⟩
  · refine continuous_pi fun i => continuous_induced_rng.mpr ?_
    have h1 := (continuous_apply i).comp ((hB.1.2.1 (toV p a)).comp (continuous_subtype_val (p := (· ∈ A.U))))
    exact h1.congr fun u => (congrFun (hρ u a) i).symm
  · refine hi a (((hX1 p z.G.CC (z.G.ext hL) A res (three_le_prime_of_ctx₂ X) hres).2.2 V hV).1 1 _ one_ne_zero fun σ hσ => ?_)
    have h1 := hβ σ a
    rw [ha _ hσ] at h1
    rw [zpow_one]
    exact h1.symm
  · have p0 : (0 : ℝ) < c0 * (p : ℝ) ^ (-(k : ℤ)) :=
      mul_pos c00 (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
    obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.mp (hden ▸ Set.mem_univ y) _ p0
    obtain ⟨T, hT, e⟩ := hcont _ (isOpen_cyclotomicNearOneSubgroup (c0 * (p : ℝ) ^ (-(k : ℤ)) / (‖y‖ + 1)) (by positivity))
    classical
    refine ⟨insert a T, fun s hs => (Finset.mem_insert.mp hs).elim (fun e => e ▸ ha) (hT s), fun σ τ hστ => ?_⟩
    have h0 : ∀ s ∈ insert a T, (σ⁻¹ * τ).1 s = s := fun s hs => by
      change σ.1.symm (τ.1 s) = s
      rw [← hστ s hs, RingEquiv.symm_apply_apply]
    have h1 := norm_chi_mul_map_sub_lt (σ⁻¹ * τ).2.1 (h0 a (Finset.mem_insert_self _ _)) p0 (by rwa [← dist_eq_norm])
      (e _ fun s hs => h0 s (Finset.mem_insert_of_mem hs))
    rw [← hPP] at h1
    have h2 := pow_dvd_apply_of_norm_le (le_of_mul_le_mul_left ((hl _).trans h1.le) c00)
    choose t ht using h2
    have h3 := hcoc σ (σ⁻¹ * τ)
    rw [mul_inv_cancel_left, show P (σ⁻¹ * τ) = (p : ℤ_[p]) ^ k • t from funext ht, map_smul] at h3
    have h5 : PadicInt.toZModPow k ((p : ℤ_[p]) ^ k) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
      exact Ideal.mem_span_singleton_self _
    simp only [h3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, h5, zero_mul, add_zero]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W71.Ch
end
