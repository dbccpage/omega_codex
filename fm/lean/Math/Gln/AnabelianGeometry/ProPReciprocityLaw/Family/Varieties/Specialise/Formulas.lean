import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Endomorphisms.Theta
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.RingsAndSystems
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.SecondOrderJets

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties.Specialise
open Matrix Complex MumfordTateTateForms MumfordTateTateForms.LG LevelRing.Q Comparison.Endomorphisms

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {Z : LevelRing.Lin n g}
  {c : Fin g → ℕ} {z : Fin n → ℂ} {o : Φ.ι} {e : ℕ} {a : Mat ℂ g} {D : Mx g ℂ} {φ : Mx g ℤ}
  {H : Φ.ι → MvPolynomial Φ.ι ℂ} {N : Fin (g + g) → MvPolynomial Φ.ι ℂ}

def defect (f : Fn g) (a : Mat ℂ g) (D : Mx g ℂ) (i : Fin (g + g)) : Fn g := fun v =>
  f v * integrals f (a *ᵥ v) i - f (a *ᵥ v) * (D *ᵥ integrals f v) i

variable (Φ z o e a D H N) in
structure AreFormulas : Prop where
  theta_ne : Φ.θ o z 0 ≠ 0
  form_ne : LevelRing.frm Φ z (H o) 0 ≠ 0
  homogeneous : ∀ j, (H j).IsHomogeneous e
  homogeneous' : ∀ i, (N i).IsHomogeneous e
  point : ∀ j v, LevelRing.frm Φ z (H o) v * Φ.θ j z (a *ᵥ v) = LevelRing.frm Φ z (H j) v * Φ.θ o z (a *ᵥ v)
  integral : ∀ i v, LevelRing.frm Φ z (H o) v * defect (Φ.θ o z) a D i v =
    LevelRing.frm Φ z (N i) v * (Φ.θ o z v * Φ.θ o z (a *ᵥ v))

theorem append_periods (x : Fin (g + g) → ℂ) :
    Fin.append (Φ.P z *ᵥ x) (Φ.η z *ᵥ x) = (2 * Real.pi * I : ℂ) • Φ.per z *ᵥ x := by
  funext i
  induction i using Fin.addCases with
  | left i => exact (Fin.append_left _ _ _).trans (LevelRing.Q.P_eq z x i)
  | right i => exact (Fin.append_right _ _ _).trans (LevelRing.Q.η_eq z x i)

theorem analyticAt_theta (hF : Φ.Fam l) (hz : z ∈ Φ.T) (i v) : AnalyticAt ℂ (Φ.θ i z) v :=
  AnalyticAt.comp (f := fun v => (z, v)) (hF.an.2.2 i _ ⟨hz, trivial⟩)
    (analyticAt_const.prod analyticAt_id)

variable [Fact l.Prime] (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) (hz : z ∈ Φ.T)
include hS hF hz

theorem isUnit_det_per : IsUnit (Φ.per z).det := LevelRing.P.per_unit (LevelRing.preRow _ _ _ Φ Z c l hS hF).1 hz

theorem hasType_theta (i) : IsEntireWithFactor (Φ.P z) (Φ.η z) (Φ.θ i z) := by
  simpa using LevelRing.P.mem_thetaSpace_iff_automorphyType.1 ((PeriodBoundSiegelFamilies.heat _ _ _ Φ Z c l hS hF).1 z hz i)

theorem hasType_homogeneousForm {Q : MvPolynomial Φ.ι ℂ} (hQ : Q.IsHomogeneous e) :
    IsEntireWithFactor (Φ.P z) (e • Φ.η z) (LevelRing.frm Φ z Q) := by
  refine ⟨LevelRing.P.frm_d hF hz Q, fun m v => ?_⟩
  rw [smul_mulVec, smul_dotProduct, exp_nsmul, LevelRing.frm, LevelRing.frm, ← LevelRing.D.eval_smul hQ]
  exact congrArg (MvPolynomial.eval · Q) (funext fun i => (hasType_theta hS hF hz i).2 m v)

theorem exists_complement (hφ : Φ.P z * cm φ = a * Φ.P z) :
    ∃ (e : ℕ) (u : Fn g), u 0 ≠ 0 ∧ IsEntireWithFactor (Φ.P z) (e • Φ.η z - aᵀ * Φ.η z * cm φ) u := by
  obtain ⟨e, s, H, h₁, h₂⟩ := PeriodBoundSiegelFamilies.tup _ _ _ Φ Z c l hS hF z hz φ a hφ
  obtain ⟨t, i, h₀⟩ := h₂ 0
  have hθ := fun i => (hasType_theta hS hF hz i).pull hφ
  obtain ⟨u, hu, hH⟩ := LevelRing.B.quot (fun i => LevelRing.P.frm_d hF hz (H t i)) (fun i => (hθ i).1)
    (fun i => (h₁ t i).2.2) fun v => LevelRing.P.th_nz hF hz _
  refine ⟨e, u, fun h => h₀ (by simp [hH, h]), hu, fun m v => ?_⟩
  obtain ⟨j, hj⟩ := LevelRing.P.th_nz hF hz (a *ᵥ v)
  have h := (hasType_homogeneousForm hS hF hz (h₁ t j).1).2 m v
  have h' := (hθ j).2 m v
  simp only [hH] at h h'
  rw [h'] at h
  rw [sub_mulVec, sub_dotProduct, exp_sub, div_mul_eq_mul_div, eq_div_iff (exp_ne_zero _)]
  exact mul_right_cancel₀ hj (by linear_combination h)

theorem exists_formulas (hφ : Φ.P z * cm φ = a * Φ.P z) :
    ∃ o e H N, AreFormulas Φ z o e a (LevelRing.dRm Φ z φ) H N := by
  obtain ⟨o, ho⟩ := LevelRing.P.th_nz hF hz 0
  obtain ⟨e, u, h₀, hu⟩ := exists_complement hS hF hz hφ
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Nat.lt_two_pow_self (n := e))
  have hθ := hasType_theta hS hF hz
  have key : ∀ f, IsEntireWithFactor (Φ.P z) (aᵀ * Φ.η z * cm φ + Φ.η z) f → ∃ Q : MvPolynomial Φ.ι ℂ,
      Q.IsHomogeneous (2 ^ e) ∧ LevelRing.frm Φ z Q = u * Φ.θ o z ^ k * f := fun f hf => by
    have : u * Φ.θ o z ^ k * f ∈ LevelRing.Th Φ z (2 ^ e) := by
      rw [LevelRing.P.mem_thetaSpace_iff_automorphyType, hk]
      convert (hu.mul (LevelRing.P.isEntireWithFactor_pow (hθ o) k)).mul hf using 1
      module
    rwa [PeriodBoundSiegelFamilies.span _ _ _ Φ Z c l hS hF z hz] at this
  choose H hH eH using fun j => key _ (((hθ j).pull hφ).mul (hθ o))
  choose N hN eN using fun i => key (defect (Φ.θ o z) a (LevelRing.dRm Φ z φ) i)
    (hasType_pullback_integrals (hθ o) (analyticAt_theta hF hz o) hφ (fun x => by
      rw [append_periods, append_periods, mulVec_smul, mulVec_mulVec, mulVec_mulVec, LevelRing.dRm,
        nonsing_inv_mul_cancel_right _ _ (isUnit_det_per hS hF hz)]
      rfl) i)
  refine ⟨o, _, H, N, ho, by simp [eH, ho, h₀], hH, hN, fun j v => ?_, fun i v => ?_⟩ <;>
    simp only [eH, eN, Pi.mul_apply] <;> ring

theorem AreFormulas.exists_period (h : AreFormulas Φ z o e a D H N) (m : Fin (g + g) → ℤ) :
    ∃ m', a *ᵥ Φ.P z *ᵥ zc (4 • m) = Φ.P z *ᵥ zc (4 • m') := by
  obtain ⟨Θ, -, -, hP, -⟩ := hF.klein z hz
  obtain ⟨x, hx⟩ := Θ.onto (a *ᵥ Φ.P z *ᵥ zc (4 • m))
  rw [hP] at hx
  obtain ⟨m', hm⟩ := (LevelRing.P.kk_prop PeriodBoundSiegelFamilies.sup hS hz x 0).1
    ⟨LevelRing.P.kk Φ z (rc x) o / Φ.θ o z 0, funext fun j => by
      have h₁ := h.point j (0 + Φ.P z *ᵥ zc (4 • m))
      have h₂ := h.point j 0
      rw [(hasType_homogeneousForm hS hF hz (h.homogeneous o)).2, (hasType_homogeneousForm hS hF hz (h.homogeneous j)).2, mul_assoc,
        mul_assoc, mul_right_inj' (exp_ne_zero _), zero_add, ← hx] at h₁
      rw [mulVec_zero] at h₂
      rw [show rc (0 : Fin (g + g) → ℝ) = 0 from rfl, Pi.smul_apply, LevelRing.P.twistedTheta_zero, LevelRing.P.normalisedTheta_eq_factor_mul_theta,
        LevelRing.P.normalisedTheta_eq_factor_mul_theta, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h.theta_ne]
      refine mul_left_cancel₀ h.form_ne ?_
      linear_combination LevelRing.P.ex Φ z (rc x) * (Φ.θ o z 0 * h₁ - Φ.θ o z (Φ.P z *ᵥ rc x) * h₂)⟩
  rw [sub_zero] at hm
  exact ⟨m', by rw [← hx, hm]; rfl⟩

theorem AreFormulas.per_eq (h : AreFormulas Φ z o e a D H N) {m m' : Fin (g + g) → ℤ}
    (hm : a *ᵥ Φ.P z *ᵥ zc (4 • m) = Φ.P z *ᵥ zc (4 • m')) :
    D *ᵥ Φ.per z *ᵥ zc (4 • m) = Φ.per z *ᵥ zc (4 • m') := by
  funext i
  have hθ := hasType_theta hS hF hz o
  have h₁ := h.integral i (0 + Φ.P z *ᵥ zc (4 • m))
  have h₂ := h.integral i 0
  rw [(hasType_homogeneousForm hS hF hz (h.homogeneous o)).2, (hasType_homogeneousForm hS hF hz (h.homogeneous' i)).2, mul_assoc,
    mul_assoc, mul_right_inj' (exp_ne_zero _), defect, mulVec_add, mulVec_zero, hm, hθ.2, hθ.2,
    integrals_add hθ, integrals_add hθ, append_periods, append_periods] at h₁
  rw [defect, mulVec_zero] at h₂
  generalize Φ.η z *ᵥ zc (4 • m) ⬝ᵥ (0 + Φ.P z *ᵥ zc (2 • m)) = x,
    Φ.η z *ᵥ zc (4 • m') ⬝ᵥ (0 + Φ.P z *ᵥ zc (2 • m')) = y at h₁
  simp only [mulVec_smul, mulVec_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h₁
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (exp_ne_zero x) (exp_ne_zero y))
    (mul_ne_zero h.form_ne (pow_ne_zero 2 h.theta_ne))) two_pi_I_ne_zero) ?_
  linear_combination exp x * exp y * h₂ - h₁

theorem AreFormulas.exists_hom (h : AreFormulas Φ z o e a D H N) :
    ∃ φ : Mx g ℤ, Φ.P z * cm φ = a * Φ.P z ∧ LevelRing.dRm Φ z φ = D := by
  choose m hm using fun j => h.exists_period hS hF hz (Pi.single j 1)
  have key : ∀ {k} (A B : Matrix (Fin k) (Fin (g + g)) ℂ),
      (∀ j, A *ᵥ zc (4 • Pi.single j 1) = B *ᵥ zc (4 • m j)) → B * cm (of m)ᵀ = A := fun A B hAB => by
    ext i j
    have := congrFun (hAB j) i
    have h4 : ∀ x : Fin (g + g) → ℤ, zc (4 • x) = (4 : ℂ) • zc x := fun x => by ext; simp [zc]
    rw [h4, h4, mulVec_smul, mulVec_smul] at this
    simpa [mulVec, dotProduct, zc, Pi.single_apply, mul_apply] using this.symm
  refine ⟨(of m)ᵀ, key _ _ fun j => by rw [← mulVec_mulVec, hm], ?_⟩
  rw [← mul_nonsing_inv_cancel_right _ D (isUnit_det_per hS hF hz),
    ← key (D * Φ.per z) (Φ.per z) fun j => by rw [← mulVec_mulVec, h.per_eq hS hF hz (hm j)]]
  rfl

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties.Specialise
