import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.ClassStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem toV_inj {h : ℕ} {a b : Fin h → ℤ_[p]} (e : toV p a = toV p b) : a = b :=
  funext fun i => Subtype.ext (congrFun e i)

theorem exists_rep_toV_eq_act {h : ℕ} (act : OpenInertiaAction p h) (hint : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (U : Subgroup (padicInertiaSubgroup p)) (hU : U ≤ act.G) :
    ∃ ρ : GaussFieldAbelConverse.Rep U h, ∀ (u : U) a, toV p (ρ u a) = act u (toV p a) := by
  let f : padicInertiaSubgroup p → (Fin h → ℤ_[p]) → Fin h → ℤ_[p] := fun u a i => ⟨act u (toV p a) i, hint u _ (fun i => (a i).2) i⟩
  have hf : ∀ u a, toV p (f u a) = act u (toV p a) := fun _ _ => rfl
  have hm : ∀ u v : U, ∀ a, f (u * v : U) a = f u (f v a) := fun u v a => toV_inj (by
    rw [hf, hf, hf, Subgroup.coe_mul, act.fn_mul (hU u.2) (hU v.2)]
    rfl)
  have h1 : ∀ a, f (1 : U) a = a := fun a => toV_inj (by
    rw [hf, Subgroup.coe_one, act.fn_one]
    rfl)
  let e : U → ((Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p])) := fun u =>
    { toFun := f u
      invFun := f (u⁻¹ : U)
      map_add' := fun a b => toV_inj (by
        rw [hf, show toV p (a + b) = toV p a + toV p b from rfl, map_add]
        rfl)
      map_smul' := fun t a => toV_inj (by
        rw [hf, show toV p (t • a) = (t : ℚ_[p]) • toV p a from rfl, map_smul]
        rfl)
      left_inv := fun a => by rw [← hm, inv_mul_cancel, h1]
      right_inv := fun a => by rw [← hm, mul_inv_cancel, h1] }
  exact ⟨{ toFun := e, map_one' := LinearEquiv.ext h1, map_mul' := fun u v => LinearEquiv.ext (hm u v) }, fun u a => hf u a⟩

def cyclotomicNearOneSubgroup (δ : ℝ) (h0 : 0 < δ) : Subgroup (padicInertiaSubgroup p) where
  carrier := {u | ‖chi p (u : padicAbsGaloisGroup p) - 1‖ < δ}
  one_mem' := by simpa [chi_map_one] using h0
  mul_mem' := fun {u v} hu hv => by
    have e : chi p ((u * v : padicInertiaSubgroup p) : padicAbsGaloisGroup p) - 1 = chi p (u : padicAbsGaloisGroup p) * (chi p (v : padicAbsGaloisGroup p) - 1) +
        (chi p (u : padicAbsGaloisGroup p) - 1) := by rw [Subgroup.coe_mul, chi_map_mul]; ring
    show ‖_‖ < δ
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hu)
    rw [norm_mul, norm_chi_eq_one, one_mul]
    exact hv
  inv_mem' := fun {u} hu => by
    have e0 : chi p ((u⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * chi p (u : padicAbsGaloisGroup p) = 1 := by
      rw [← chi_map_mul, Subgroup.coe_inv, inv_mul_cancel, chi_map_one]
    have e : chi p ((u⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) - 1 =
        -(chi p ((u⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * (chi p (u : padicAbsGaloisGroup p) - 1)) := by linear_combination e0
    show ‖_‖ < δ
    rw [e, norm_neg, norm_mul, norm_chi_eq_one, one_mul]
    exact hu

theorem isOpen_cyclotomicNearOneSubgroup (δ : ℝ) (h0 : 0 < δ) : IsOpen (cyclotomicNearOneSubgroup (p := p) δ h0 : Set (padicInertiaSubgroup p)) := by
  have hz : Continuous (GaussFieldAbelConverse.zc p) := (AddMonoidHomClass.isometry_of_norm _ GaussFieldAbelConverse.GaloisRestriction.norm_zc₂).continuous
  exact isOpen_lt (((hz.comp inertiaCyclotomicChar_cont).sub continuous_const).norm) continuous_const

theorem norm_chi_mul_map_sub_lt {g : ℕ} {G : GaussField₂ p g} {σ : RingAut G.CC} (hσ : ∀ a, ‖σ a‖ = ‖a‖) {y a : G.CC} (ha : σ a = a)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ‖y - a‖ < ε) {u : padicInertiaSubgroup p} (hu : u ∈ cyclotomicNearOneSubgroup (ε / (‖y‖ + 1)) (by positivity)) :
    ‖G.io (chi p u) * σ y - y‖ < ε := by
  have e : G.io (chi p u) * σ y - y = G.io (chi p u - 1) * σ y + (σ y - y) := by rw [map_sub, map_one]; ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ((norm_map_sub_self_le_of_fixed hσ ha).trans_lt h1))
  rw [norm_mul, G.io_norm, hσ]
  have h2 : ‖chi p (u : padicAbsGaloisGroup p) - 1‖ * (‖y‖ + 1) < ε := (lt_div_iff₀ (by positivity)).mp hu
  nlinarith [norm_nonneg (chi p (u : padicAbsGaloisGroup p) - 1)]

variable {X : Ctx p} {M : Mod X}

theorem exists_arithmetic_form_torsor_cocycle₄ (hEx : GenusZeroDataExist p) (hAr : ArithmeticFormsExistDense p) (hR : GaussFieldAbelConverse.RestrictionStatement) (hX1 : GaussFieldAbelConverse.AxFixedFieldsTwistedInvariants) (z : Pt M)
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
    exact (chi_mul_map_beta_ab₂ z hG ⟨_, hP.1 (hm _).1.2⟩ (hm _).1.2 (hov σ) hv).symm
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
  · refine hi a (((hX1 p z.G.CC (z.G.ext hL) A res (three_le_prime_of_ctx₃ X) hres).2.2 V hV).1 1 _ one_ne_zero fun σ hσ => ?_)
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
end AbsoluteGrothendieck.W71.Ch
