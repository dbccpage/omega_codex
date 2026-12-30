import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Universal.Combination
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Dictionary
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.One

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Universal
open Matrix Topology MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing MumfordTateTateForms.LG.LevelRing.D
open MvPolynomial (aeval)

variable {K₀ : IntermediateField ℚ ℂ} {b g : ℕ} (C : Chart g (IntegersAwayFrom₂ K₀ b)) (Z : Lin (siegelDim g) g)
  {τ : Fin (siegelDim g) → ℂ}

structure IsCoordinates : Prop where
  injective : Function.Injective Z
  symm : ∀ τ, (Z τ).IsSymm
  surjective : ∀ M : Mat ℂ g, M.IsSymm → ∃ τ, Z τ = M

def scale (τ : Fin (siegelDim g) → ℂ) : ℂ := C.scale (thetaSeries 16 (Z τ) 0)

def point (τ : Fin (siegelDim g) → ℂ) : Level g 16 → ℂ := C.normalise (thetaSeries 16 (Z τ) 0)

def coordinates (τ : Fin (siegelDim g) → ℂ) (j : Fin (siegelDim g)) : ℂ := aeval (point C Z τ) (C.t j)

def thetas (i : Quarter g) (τ : Fin (siegelDim g) → ℂ) (z : Fin g → ℂ) : ℂ :=
  (scale C Z τ)⁻¹ * H.nu (Z τ) z i

abbrev family : Raw K₀ (siegelDim g) g where
  ι := Quarter g
  o := 0
  E := StandardAlternatingMatrix₂ ℤ g
  b := b
  d := C.d
  T := Z ⁻¹' C.domain
  y := coordinates C Z
  sec z := Classical.epsilon (LevelRing.I.IsLocalSectionAt (coordinates C Z) z)
  a τ := aeval (point C Z τ) C.a
  θ := thetas C Z
  P τ := AH.top (AH.O₀ (Z τ))
  η τ := AH.bot (AH.O₀ (Z τ))

def evaluate (B : Polynomial (MvPolynomial (Fin (siegelDim g)) (IntegersAwayFrom₂ K₀ b))) : Fn (siegelDim g) :=
  fun τ => B.eval₂ (MvPolynomial.eval₂Hom (IntegersAwayFrom₂ K₀ b).subtype (coordinates C Z τ))
    (aeval (point C Z τ) C.a)

theorem evaluate_regular (B) : evaluate C Z B ∈ RegularFunctionSubring (family C Z) := by
  unfold evaluate
  induction B using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add]; exact add_mem hp hq
  | monomial k c =>
    simp only [Polynomial.eval₂_monomial]
    exact mul_mem (mem_regularOnBase_of_regular (LevelRing.K.pol_reg (Φ := family C Z) c))
      (pow_mem (D.a_mem (Φ := family C Z)) k)

theorem scale_smul (c : ℂ) (θ : Level g 16 → ℂ) : C.scale (c • θ) = c * C.scale θ :=
  dotProduct_smul ..

theorem smul_per (τ) : (2 * Real.pi * Complex.I : ℂ) • (family C Z).per τ = AH.O₀ (Z τ) :=
  Matrix.ext (Fin.addCases (congrFun₂ (LevelRing.Z.top_per (family C Z) τ))
    (congrFun₂ (LevelRing.Z.bot_per (family C Z) τ)))

theorem analyticAt_entry (i j : Fin g) : AnalyticAt ℂ (Z · i j) τ :=
  (LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j).comp Z)).analyticAt τ

variable {C Z}

theorem thetas_eq (h : IsPeriodMatrix (Z τ)) (z : Fin g → ℂ) : (thetas C Z · τ z) =
    quarterMatrix g *ᵥ (scale C Z τ)⁻¹ • thetaSeries 16 (Z τ) ((4⁻¹ : ℂ) • z) := by
  rw [mulVec_smul]
  exact funext fun i => congrArg _ (thetaCharacteristic_eq_sum_quarterMatrix h i z)

theorem thetas_zero (h : IsPeriodMatrix (Z τ)) :
    (thetas C Z · τ 0) = quarterMatrix g *ᵥ point C Z τ := by
  rw [thetas_eq h, smul_zero]
  rfl

theorem isNull_point (h : IsPeriodMatrix (Z τ)) : IsNull (point C Z τ) :=
  (isNull_thetaSeries h).smul _

theorem scale_point (h : Z τ ∈ C.domain) : C.scale (point C Z τ) = 1 :=
  (scale_smul ..).trans (inv_mul_cancel₀ h.2.1)

theorem evaluate_equation (h : Z τ ∈ C.domain) : evaluate C Z C.A τ = 0 :=
  (C.spec ℂ (IntegersAwayFrom₂ K₀ b).subtype _ (isNull_point h.1) (scale_point h) h.2.2).2.1

theorem point_eq (h : Z τ ∈ C.domain) (a : Level g 16) :
    point C Z τ a = (aeval (coordinates C Z τ) C.d)⁻¹ * evaluate C Z (C.P a) τ :=
  (eq_inv_mul_iff_mul_eq₀ h.2.2).2
    ((C.spec ℂ (IntegersAwayFrom₂ K₀ b).subtype _ (isNull_point h.1) (scale_point h) h.2.2).2.2 a)

theorem point_regular (a : Level g 16) : (point C Z · a) ∈ RegularFunctionSubring (family C Z) :=
  regularOnBase_congr (mul_mem (d_mem (Φ := family C Z)) (evaluate_regular C Z _)) fun _ h => point_eq h a

theorem evaluate_derivative (h : Z τ ∈ C.domain) : evaluate C Z C.A.derivative τ ≠ 0 := fun h' => by
  obtain ⟨u, w, e⟩ := C.separable
  have root := evaluate_equation h
  have e' := congrArg (evaluate C Z · τ) e
  simp only [evaluate, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C] at e' root h'
  rw [root, h', mul_zero, mul_zero, add_zero] at e'
  exact h.2.2 e'.symm

theorem analyticAt_null (h : IsPeriodMatrix (Z τ)) (a : Level g 16) :
    AnalyticAt ℂ (fun τ => thetaSeries 16 (Z τ) 0 a) τ :=
  analyticAt_thetaSeries (by simp) h (analyticAt_entry Z) analyticAt_const a

theorem analyticAt_scale (h : IsPeriodMatrix (Z τ)) : AnalyticAt ℂ (scale C Z) τ :=
  Finset.analyticAt_fun_sum _ fun a _ => analyticAt_const.mul (analyticAt_null h a)

theorem analyticAt_aeval (h : IsPeriodMatrix (Z τ)) (h' : scale C Z τ ≠ 0)
    (f : MvPolynomial (Level g 16) (IntegersAwayFrom₂ K₀ b)) : AnalyticAt ℂ (fun τ => aeval (point C Z τ) f) τ :=
  AnalyticAt.aeval_mvPolynomial (fun a => ((analyticAt_scale h).inv h').mul (analyticAt_null h a)) f

theorem analyticAt_coordinates (h : IsPeriodMatrix (Z τ)) (h' : scale C Z τ ≠ 0) :
    AnalyticAt ℂ (coordinates C Z) τ :=
  .pi fun _ => analyticAt_aeval h h' _

variable (hZ : IsCoordinates Z)
include hZ

theorem isOpen_and_isPreconnected : IsOpen (Z ⁻¹' C.domain) ∧ IsPreconnected (Z ⁻¹' C.domain) := by
  have siegel := LevelRing.Z.sieg_open hZ.symm
  have first : AnalyticOnNhd ℂ (scale C Z) {τ | Sieg (Z τ)} := fun _ => analyticAt_scale
  let U := {τ ∈ {τ | Sieg (Z τ)} | scale C Z τ ≠ 0}
  have second := LevelRing.K.analyticOnNhd_mvPolynomial_aeval (T := U) (fun _ h => analyticAt_coordinates h.1 h.2) C.d
  have hU : IsOpen U := LevelRing.K.open_ne' siegel first
  rw [show Z ⁻¹' C.domain = {τ ∈ U | aeval (coordinates C Z τ) C.d ≠ 0} from
    Set.ext fun _ => and_assoc.symm]
  exact ⟨LevelRing.K.open_ne' hU second,
    LevelRing.K.conn hU (LevelRing.K.conn siegel (LevelRing.Z.sieg_convex hZ.symm).isPreconnected first) second⟩

theorem fderiv_injective (h : Z τ ∈ C.domain) (v) (hv : fderiv ℂ (coordinates C Z) τ v = 0) :
    v = 0 := by
  have near : ∀ᶠ s : ℂ in 𝓝 0, Z (τ + s • v) ∈ C.domain :=
    ((by fun_prop : Continuous fun s : ℂ => τ + s • v).tendsto' 0 τ (by simp)).eventually
      ((isOpen_and_isPreconnected hZ).1.mem_nhds h)
  have hy : HasDerivAt (fun s : ℂ => coordinates C Z (τ + s • v)) 0 0 :=
    hv ▸ (analyticAt_coordinates h.1 h.2.1).differentiableAt.hasFDerivAt.hasLineDerivAt v
  have poly := LevelRing.I.hasDerivAt_polynomial_eval_curve (IntegersAwayFrom₂ K₀ b).subtype (hasDerivAt_pi.1 hy)
    ((analyticAt_aeval h.1 h.2.1 C.a).differentiableAt.hasFDerivAt.hasLineDerivAt v)
  have root := (poly C.A).unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
    (near.mono fun _ => evaluate_equation))
  simp only [zero_smul, add_zero] at root
  rw [(mul_eq_zero.1 root).resolve_left (evaluate_derivative h)] at poly
  have still (a) : HasDerivAt (fun s : ℂ => point C Z (τ + s • v) a) 0 0 :=
    ((((LevelRing.I.der_mv (IntegersAwayFrom₂ K₀ b).subtype (hasDerivAt_pi.1 hy) C.d).fun_inv
      (by rw [zero_smul, add_zero]; exact h.2.2)).fun_mul (poly (C.P a))).congr_of_eventuallyEq
        (near.mono fun _ h => point_eq h a)).congr_deriv (by simp)
  have expand {τ} (h : Z τ ∈ C.domain) (β) :
      nul (Z τ) β = scale C Z τ * ∑ a, quarterMatrix g β a * point C Z τ a := by
    rw [thetaNull_eq_null, null_eq_quarterMatrix h.1, ← smul_inv_smul₀ h.2.1 (thetaSeries 16 (Z τ) 0),
      mulVec_smul]
    rfl
  refine hZ.injective (Eq.trans ?_ (map_zero Z).symm)
  refine PeriodBoundSiegelFamilies.imm g (Z τ) (Z v) (fderiv ℂ (scale C Z) τ v / scale C Z τ) h.1 (hZ.symm v) fun β => ?_
  have product := HasDerivAt.fun_mul
    ((analyticAt_scale (C := C) h.1).differentiableAt.hasFDerivAt.hasLineDerivAt v)
    (HasDerivAt.fun_sum (u := Finset.univ) fun a _ => (still a).const_mul (quarterMatrix g β a))
  simp only [← map_smul Z, ← map_add Z]
  rw [(product.congr_of_eventuallyEq (near.mono fun _ h => expand h β)).deriv, expand h, ← mul_assoc,
    div_mul_cancel₀ _ (show scale C Z τ ≠ 0 from h.2.1)]
  simp

theorem bas {l : ℕ} (hl : Odd l ∧ b ≠ 0 ∧ 2 * l ∣ b ∧ ee (1 / (32 * l)) ∈ K₀)
    (ne : C.domain.Nonempty) : Bas (family C Z) l := by
  obtain ⟨Ω, hΩ⟩ := ne
  obtain ⟨τ, rfl⟩ := hZ.surjective Ω hΩ.1.1
  obtain ⟨u, w, e⟩ := C.separable
  obtain ⟨isOpen, connected⟩ := isOpen_and_isPreconnected (C := C) hZ
  refine ⟨hl, ⟨isOpen, ⟨⟨τ, hΩ⟩, connected⟩, fun τ h => ⟨h.2.2, ?_⟩⟩,
    ⟨fun _ h => analyticAt_coordinates h.1 h.2.1, fun _ h => Classical.epsilon_spec
      (LevelRing.I.exists_sec (analyticAt_coordinates h.1 h.2.1) (fderiv_injective hZ h))⟩,
    ⟨fun _ h => analyticAt_aeval h.1 h.2.1 _, fun i j τ _ => ?_, fun i => ?_⟩,
    C.A, u, w, C.monic, e, fun _ => evaluate_equation⟩
  · rw [smul_per]
    exact (AH.frame_O₀ h.1).1
  · simp only [fun τ => (eq_inv_smul_iff₀ AH.two_mul_pi_mul_I_ne_zero₂).2 (smul_per C Z τ), Matrix.smul_apply,
      smul_eq_mul, AH.O₀, AH.blk, reindex_apply, submatrix_apply]
    refine analyticAt_const.fun_mul ?_
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j
    exacts [analyticAt_entry Z i j, analyticAt_const, analyticAt_const, analyticAt_const]
  · refine AnalyticOnNhd.congr (isOpen.prod isOpen_univ) (f := fun x => (scale C Z x.1)⁻¹ *
      ∑ a, quarterMatrix g i a * thetaSeries 16 (Z x.1) ((4⁻¹ : ℂ) • x.2) a) (fun x h => ?_)
      fun x h => by simp only [thetas, H.nu, thetaCharacteristic_eq_sum_quarterMatrix (Ω := Z x.1) h.1.1]
    refine (((analyticAt_scale h.1.1).comp analyticAt_fst).inv h.1.2.1).mul
      (Finset.analyticAt_fun_sum _ fun a _ => analyticAt_const.fun_mul ?_)
    refine analyticAt_thetaSeries (Ω := fun x : _ × (Fin g → ℂ) => Z x.1) (by simp) h.1.1
      (fun i j => ?_) analyticAt_snd.fun_const_smul a
    exact AnalyticAt.comp (g := (Z · i j)) (f := Prod.fst) (analyticAt_entry Z i j) analyticAt_fst

end MainClauses.AnabelianReciprocity.ProP.Family.Universal
