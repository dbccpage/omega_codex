import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.TropicalTheta

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Nearby
open Matrix ProP.Family IsUltrametricDist
open ProP.Count (Mat)
open Reduction.Fock (toReal toReal_apply riemannForm_swap)

variable {ι : ℂ ≃+* ℂ_[2]} {g : ℕ} {Ω Ω' : Mat g ℂ} {s : Quarter g → ℂ} {B C : ℝ}

theorem norm_dotProduct_le {κ : Type} [Fintype κ] {u v : κ → ℂ} (h : 0 ≤ B * C) (hu : ∀ i, ‖ι (u i)‖ ≤ B)
    (hv : ∀ i, ‖ι (v i)‖ ≤ C) : ‖ι (u ⬝ᵥ v)‖ ≤ B * C := by
  simp only [dotProduct, map_sum, map_mul]
  exact norm_sum_le_of_forall_le_of_nonneg h fun i _ => norm_mul_le_of_le (hu i) (hv i)

theorem norm_le_iff_of_near {x y : ℂ} (h : ‖ι (x - y)‖ ≤ B) : ‖ι x‖ ≤ B ↔ ‖ι y‖ ≤ B := by
  rw [map_sub] at h
  exact ⟨fun k => add_sub_cancel (ι x) (ι y) ▸ (norm_add_le_max _ _).trans (max_le k ((norm_sub_rev ..).trans_le h)),
    fun k => by simpa using (norm_add_le_max _ _).trans (max_le k h)⟩

theorem norm_eq_of_near {x y : ℂ} (h : ‖ι (x - y)‖ < ‖ι y‖) : ‖ι x‖ = ‖ι y‖ := by
  simpa using (norm_add_eq_max_of_norm_ne_norm h.ne).trans (max_eq_right h.le)

theorem near_trans {x y z : ℂ} (h : ‖ι (x - y)‖ < B) (k : ‖ι (y - z)‖ < B) : ‖ι (x - z)‖ < B := by
  simpa using (norm_add_le_max _ _).trans_lt (max_lt h k)

theorem near_symm (x y : ℂ) : ‖ι (x - y)‖ = ‖ι (y - x)‖ := by simp only [map_sub, norm_sub_rev]

def torsionPointOfLabel (N : ℕ) (m : Fin (g + g) → ℤ) : Fin (g + g) → ℚ := fun i => 8 * m i / N

theorem torsionPointOfLabel_sub (N) (m m' : Fin (g + g) → ℤ) : torsionPointOfLabel N (m - m') = torsionPointOfLabel N m - torsionPointOfLabel N m' := by
  ext
  simp [torsionPointOfLabel, mul_sub, sub_div]

theorem coord_torsionPointOfLabel (N m) : coord Ω (toReal (torsionPointOfLabel N m)) = torsionPoint Ω N m :=
  congrArg _ (by ext; simp [torsionPointOfLabel, toReal_apply])

theorem torsionPoint_zero (N) : torsionPoint Ω N 0 = null Ω := congrArg (coord Ω) (by ext; simp)

theorem thetaForm_torsionPointOfLabel (s N m) : thetaForm Ω s (toComplex (torsionPointOfLabel N m)) = s ⬝ᵥ torsionPoint Ω N m := by
  rw [thetaForm_toComplex, coord_torsionPointOfLabel]

theorem thetaForm_labelPoint {l : ℕ} [Fact l.Prime] (s a) (t : Fin (g + g) → ℤ_[l]) :
    thetaForm Ω s (labelPoint a t) = s ⬝ᵥ torsionPoint Ω (l ^ a) fun i => (PadicInt.toZModPow a (t i)).val := by
  rw [← thetaForm_torsionPointOfLabel]
  unfold labelPoint torsionPointOfLabel
  simp only [Int.cast_natCast, Nat.cast_pow]

theorem exists_unit_of_congr (ι : ℂ ≃+* ℂ_[2]) (hΩ : IsPeriodMatrix Ω) {N : ℕ} (hN : Odd N)
    {m m' : Fin (g + g) → ℤ} (h : ∀ i, (m i : ZMod N) = m' i) :
    ∃ c : ℂ, ‖ι c‖ = 1 ∧ ∀ s, s ⬝ᵥ torsionPoint Ω N m = c * s ⬝ᵥ torsionPoint Ω N m' := by
  choose n hn using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (h i)
  obtain ⟨c, hc, H⟩ := exists_unit_of_period ι (1 • riemannForm ℤ g) (x := torsionPointOfLabel N m) (y := torsionPointOfLabel N m')
    (fun i => 2 * n i) fun i => by
      have := hN.pos
      simp only [torsionPointOfLabel, eq_add_of_sub_eq (hn i)]
      push_cast
      field_simp
      ring
  exact ⟨c, hc, fun s => by simpa only [thetaForm_torsionPointOfLabel] using H Ω _ (thetaForm_mem hΩ s)⟩

theorem supLE_iff_forall_torsionPoint (hΩ : IsPeriodMatrix Ω) (H : HasCoordinates ι Ω) :
    SupLE ι B (thetaForm Ω s) ↔ ∀ N, Odd N → ∀ m, ‖ι (s ⬝ᵥ torsionPoint Ω N m)‖ ≤ B := by
  refine ⟨fun h N _ m => thetaForm_torsionPointOfLabel (Ω := Ω) s N m ▸ h _, fun h x => ?_⟩
  obtain ⟨n, a, t, e, he, sum⟩ := H.interpolation 1 3 (by decide)
  rw [← sum _ (thetaForm_mem hΩ s), Finset.sum_apply, ← mul_one B]
  simp only [thetaForm_labelPoint]
  exact norm_dotProduct_le (mul_nonneg ((norm_nonneg _).trans (h 1 odd_one 0)) zero_le_one)
    (fun i => h _ (.pow (by decide)) _) fun i => (he i).2 x

theorem exists_coeff_le (basis : FormsAreBasis) (hΩ : IsPeriodMatrix Ω) (H : HasCoordinates ι Ω) :
    ∃ C > (0 : ℝ), ∀ s B, SupLE ι B (thetaForm Ω s) → ∀ β, ‖ι (s β)‖ ≤ B * C := by
  obtain ⟨n, a, t, e, he, sum⟩ := H.interpolation 1 3 (by decide)
  choose w hw using fun i => (basis g Ω hΩ).2.ge (he i).1
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : _ × _ => ‖ι (w p.1 p.2)‖
  refine ⟨max C 1, by positivity, fun s B h β => ?_⟩
  have eq : ∑ i, thetaForm Ω s (labelPoint a (t i)) • w i = s :=
    (basis g Ω hΩ).1 (by simpa only [map_sum, map_smul, hw] using sum _ (thetaForm_mem hΩ s))
  rw [← eq, Finset.sum_apply]
  exact norm_dotProduct_le (mul_nonneg ((norm_nonneg _).trans h.origin) (by positivity)) (fun i => h _)
    fun i => le_max_of_le_left (hC (i, β))

theorem exists_thetaGerm_neg (β : Quarter g) : ∃ u : ℂ, ∀ Ω : Mat g ℂ, IsPeriodMatrix Ω → ∀ x,
    thetaGerm Ω 1 0 β (-x) = u * thetaGerm Ω 1 0 (-β) x := by
  obtain ⟨u, real⟩ : ∃ u : ℂ, ∀ (Ω : Mat g ℂ) x, coord Ω (-x) β = u * coord Ω x (-β) := by
    choose n hn using fun i => (by decide : ∀ b : Fin 4, (4 : ℤ) ∣ -((b : ℕ) + ((-b : Fin 4) : ℕ))) (β i)
    have eq : (fun i => ((β i : ℕ) : ℝ) / 4) = -((fun i => (((-β) i : ℕ) : ℝ) / 4) + Int.cast ∘ n) := by
      ext i
      have := congrArg (Int.cast : ℤ → ℝ) (hn i)
      push_cast at this
      simp only [Pi.neg_apply, Pi.add_apply, Function.comp_apply]
      linarith
    simp only [coord, eq]
    generalize (fun i => (((-β) i : ℕ) : ℝ) / 4) = b
    refine ⟨Complex.exp (Real.pi * Complex.I * (b ⬝ᵥ riemannForm ℝ g *ᵥ (Int.cast ∘ n) -
      (∑ i, n (Fin.castAdd g i) * n (Fin.natAdd g i) : ℤ) : ℝ)), fun Ω x => ?_⟩
    rw [← neg_add, Tropical.theta_neg, ← add_assoc, Reduction.theta_add_intCast]
    simp only [← mul_assoc, ← Complex.exp_add, mulVec_neg, neg_dotProduct_neg, add_dotProduct,
      riemannForm_swap x (Int.cast ∘ n)]
    push_cast
    ring_nf
  refine ⟨u, fun Ω hΩ x => ?_⟩
  obtain ⟨y, v, hv, rfl⟩ := exists_eq_real_add hΩ x
  rw [neg_add, (thetaGerm_mem hΩ _).2.1 v hv, (thetaGerm_mem hΩ _).2.1 (-v) (by simp [mulVec_neg, hv]),
    mul_left_comm, thetaGerm_ofReal, ← real, ← thetaGerm_ofReal]
  congr 1
  · simp [cocycle, mulVec_neg]
  · simp [Pi.neg_def]

theorem even_of_even (basis : FormsAreBasis) (hΩ : IsPeriodMatrix Ω) (hΩ' : IsPeriodMatrix Ω')
    (h : (thetaForm Ω s).Even) : (thetaForm Ω' s).Even := by
  choose u hu using exists_thetaGerm_neg (g := g)
  have neg {Ω : Mat g ℂ} (hΩ : IsPeriodMatrix Ω) (x) :
      thetaForm Ω s (-x) = thetaForm Ω (fun β => s (-β) * u (-β)) x := by
    simp only [thetaForm_apply]
    exact Fintype.sum_equiv (.neg _) _ _ fun β => by simp [hu β Ω hΩ, mul_assoc]
  intro x
  rw [neg hΩ', (basis g Ω hΩ).1 (funext fun x => (neg hΩ x).symm.trans (h x))]

variable (Ω) in
def tangent : (Fin (g + g) → ℂ) →ₗ[ℂ] Quarter g → ℂ := .pi fun β => (fderiv ℂ (thetaGerm Ω 1 0 β) 0).toLinearMap

theorem fderiv_thetaForm (hΩ : IsPeriodMatrix Ω) (s v) : fderiv ℂ (thetaForm Ω s) 0 v = s ⬝ᵥ tangent Ω v := by
  rw [funext (thetaForm_apply s), (HasFDerivAt.fun_sum fun β _ =>
    ((thetaGerm_mem hΩ β).1 0).differentiableAt.hasFDerivAt.const_mul (s β)).fderiv]
  simp [tangent, dotProduct]

theorem tangent_eq_zero (hΩ : IsPeriodMatrix Ω) {v} (hv : periods Ω *ᵥ v = 0) : tangent Ω v = 0 := by
  ext β
  refine ((thetaGerm_mem hΩ β).1 0).differentiableAt.lineDeriv_eq_fderiv.symm.trans ?_
  simp only [lineDeriv, fun t : ℂ => (thetaGerm_mem hΩ β).2.1 (t • v) (by simp [mulVec_smul, hv])]
  simp [cocycle]

theorem coeff_single_comp {d d' : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (A : (Fin d' → ℂ) →ₗ[ℂ] Fin d → ℂ) (k) :
    (MumfordTateTateForms.tc fun z => f (A z)).coeff (Finsupp.single k 1) = fderiv ℂ f 0 (A (Pi.single k 1)) := by
  have analytic : AnalyticAt ℂ (fun z => f (A z)) 0 := hf.comp_of_eq (A.toContinuousLinearMap.analyticAt 0) A.map_zero
  rw [← ProP.Comparison.Model.constantCoeff_pderiv, ((ProP.Comparison.hasTaylor analytic).hasTaylor_pderiv k).constantCoeff_eq]
  have deriv : HasFDerivAt f (fderiv ℂ f 0) (A.toContinuousLinearMap 0) := by
    simpa using hf.differentiableAt.hasFDerivAt
  exact congrArg (· (Pi.single k 1)) (deriv.comp 0 A.toContinuousLinearMap.hasFDerivAt).fderiv

theorem exists_dual_vectors (M : Model ι Ω) : ∃ v : Fin g → Fin (g + g) → ℂ,
    (∀ a k, M.r (some a) ⬝ᵥ tangent Ω (v k) = (1 : Mat g ℂ) a k) ∧
      ∀ s, SupLE ι 1 (thetaForm Ω s) → ∀ k, ‖ι (s ⬝ᵥ tangent Ω (v k))‖ ≤ 1 := by
  obtain ⟨v, dual⟩ : ∃ v : Fin g → Fin (g + g) → ℂ,
      ∀ j k, M.r j ⬝ᵥ tangent Ω (v k) = if j = some k then 1 else 0 := by
    let A : (Fin g → ℂ) →ₗ[ℂ] Fin (g + g) → ℂ := .pi (Fin.append .proj 0)
    have eq (z) : Fin.append z 0 = A z := funext <| Fin.addCases (by simp [A]) (by simp [A, -Fin.natAdd_eq_addNat])
    refine ⟨fun k => M.per⁻¹ *ᵥ A (Pi.single k 1), fun j k => ?_⟩
    rw [← M.frame.deriv, ProP.Comparison.Model.constantCoeff_pderiv, ← fderiv_thetaForm M.isPeriodMatrix]
    simp only [frameGerm, eq]
    exact (coeff_single_comp ((M.form_mem j).1 0) (M.per⁻¹.mulVecLin ∘ₗ A) k).symm
  refine ⟨v, by simp [dual, one_apply], fun s hs k => ?_⟩
  obtain ⟨c, hc, zero⟩ := M.parameters.span (s - thetaForm Ω s 0 • M.r none)
    (by simpa using hs.sub ((M.parameters.integral none).smul hs.origin)) (by simp [M.parameters.value])
  have eq := fderiv_thetaForm M.isPeriodMatrix _ _ ▸ DFunLike.congr_fun zero (v k)
  rw [show s ⬝ᵥ tangent Ω (v k) = c k by simpa [sum_dotProduct, dual, sub_eq_zero] using eq]
  exact hc k

theorem exists_integral_inverse {J : Mat g ℂ} (h : ∀ a k, ‖ι (J a k - (1 : Mat g ℂ) a k)‖ < 1) :
    ∃ K : Mat g ℂ, (∀ a k, ‖ι (K a k)‖ ≤ 1) ∧ K * J = 1 := by
  let E : Mat g (Charts.integers ι) := of fun a k => ⟨_, (Charts.mem_integers ι).2 (h a k).le⟩
  have zero : (IsLocalRing.residue _).mapMatrix E = 0 := ext fun a k => (Charts.residue_eq_zero ι).2 (h a k)
  have lift : (Charts.integers ι).subtype.mapMatrix E = J - 1 := rfl
  have unit : IsUnit (E + 1).det := .of_map (IsLocalRing.residue _) _ <| by
    rw [RingHom.map_det, map_add, zero, map_one, zero_add, det_one]
    exact isUnit_one
  refine ⟨(Charts.integers ι).subtype.mapMatrix (E + 1)⁻¹,
    fun a k => (Charts.mem_integers ι).1 ((E + 1)⁻¹ a k).2, ?_⟩
  simpa only [map_mul, map_add, map_one, lift, sub_add_cancel] using
    congrArg (Charts.integers ι).subtype.mapMatrix (nonsing_inv_mul _ unit)

theorem exists_fderiv_eq_zero (hΩ : IsPeriodMatrix Ω) {r : Fin g → Quarter g → ℂ} {v : Fin g → Fin (g + g) → ℂ}
    (h : ∀ a k, ‖ι (r a ⬝ᵥ tangent Ω (v k) - (1 : Mat g ℂ) a k)‖ < 1) (hs : ∀ k, ‖ι (s ⬝ᵥ tangent Ω (v k))‖ ≤ 1) :
    ∃ c : Fin g → ℂ, (∀ a, ‖ι (c a)‖ ≤ 1) ∧ fderiv ℂ (thetaForm Ω (s - ∑ a, c a • r a)) 0 = 0 := by
  let J : Mat g ℂ := of fun a k => r a ⬝ᵥ tangent Ω (v k)
  obtain ⟨K, hK, inverse⟩ := exists_integral_inverse (J := J) h
  obtain ⟨c, hc, eq⟩ : ∃ c : Fin g → ℂ, (∀ a, ‖ι (c a)‖ ≤ 1) ∧ c ᵥ* J = fun k => s ⬝ᵥ tangent Ω (v k) :=
    ⟨(fun k => s ⬝ᵥ tangent Ω (v k)) ᵥ* K, fun a => (norm_dotProduct_le (by simp) hs (hK · a)).trans_eq (mul_one _),
      by simp [inverse]⟩
  have injective : Function.Injective ((periods Ω).mulVecLin ∘ₗ Fintype.linearCombination ℂ v) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have zero : J *ᵥ z = 0 := funext fun a => by
      have := congrArg (r a ⬝ᵥ ·) (tangent_eq_zero (v := ∑ k, z k • v k) hΩ hz)
      exact (dotProduct_comm _ _).trans (by simpa [dotProduct_sum] using! this)
    simpa [inverse] using congrArg (K *ᵥ ·) zero
  refine ⟨c, hc, ContinuousLinearMap.ext fun w => ?_⟩
  obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective injective (periods Ω *ᵥ w)
  have same := tangent_eq_zero (v := w - ∑ k, z k • v k) hΩ (by rw [mulVec_sub, ← hz]; exact sub_self _)
  rw [map_sub, sub_eq_zero] at same
  rw [fderiv_thetaForm hΩ, same, map_sum, dotProduct_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, dotProduct_smul, sub_dotProduct, ← congrFun eq k, sum_dotProduct]
  simp only [smul_dotProduct]
  exact smul_eq_zero_of_right _ (sub_self _)

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Nearby
