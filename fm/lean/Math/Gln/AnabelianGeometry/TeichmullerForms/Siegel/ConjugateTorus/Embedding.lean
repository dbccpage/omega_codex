import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Basic
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.SymplecticForm
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Torus
import Gln.AbelianVarieties.ThetaFunctions.ThetaSeries.ProjectiveMap

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.ConjugateTorus
open Matrix Prym Filter Topology
open AnalyticThetaSeries.K hiding theta

variable {n : Type}

def characteristic {R : Type} [CommRing R] : (n ⊕ n → R) ≃ₗ[R] (n → R) × (n → R) where
  toFun y := (fun i => -y (.inr i), fun i => y (.inl i))
  invFun a := Sum.elim a.2 (-a.1)
  map_add' _ _ := by ext <;> simp [add_comm]
  map_smul' _ _ := by ext <;> simp
  left_inv _ := by ext (i | i) <;> simp
  right_inv _ := by ext <;> simp

theorem characteristic_apply {R : Type} [CommRing R] (y : n ⊕ n → R) :
    characteristic y = (fun i => -y (.inr i), fun i => y (.inl i)) := rfl

theorem ex_eq (t : ℂ) : ex t = e (t / 2) := congrArg Complex.exp (by ring)

theorem lat_characteristic (y : n ⊕ n → ℤ) : lat (characteristic y) = characteristic fun i => (y i : ℝ) := by
  simp [lat, characteristic_apply]

variable [Fintype n] {τ : Matrix n n ℂ}

theorem sym_characteristic (y z : n ⊕ n → ℝ) : sym (characteristic y) (characteristic z) = pairing y z := by
  simp [sym, characteristic_apply, pairing, dotProduct, neg_add_eq_sub]

theorem per_lat (τ : Matrix n n ℂ) (y : n ⊕ n → ℤ) : per τ (lat (characteristic y)) = periodVector τ y := by
  ext i
  simp [per, lat, cx, characteristic_apply, periodVector, mulVec, dotProduct, neg_add_eq_sub]

def torsion (τ : Matrix n n ℂ) (N : ℕ) : (n ⊕ n → ℤ) →+ n → ℂ := (N : ℂ)⁻¹ • periodVector τ

theorem torsion_apply (τ : Matrix n n ℂ) (N : ℕ) (y) : torsion τ N y = (N : ℂ)⁻¹ • periodVector τ y := rfl

theorem mk_torsion_add (τ : Matrix n n ℂ) {N : ℕ} (hN : 0 < N) (y l : n ⊕ n → ℤ) :
    (torsion τ N (y + N • l) : Torus τ) = torsion τ N y := by
  rw [map_add, torsion_apply τ N (N • l), map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 hN.ne')]
  exact QuotientAddGroup.mk_add_of_mem _ ⟨l, rfl⟩

def period (τ : Matrix n n ℂ) : (n ⊕ n → ℝ) →ₗ[ℝ] n → ℂ where
  toFun y := per τ (characteristic y)
  map_add' _ _ := by rw [map_add, per_add₂]
  map_smul' _ _ := by rw [map_smul, per_smul₂]; ext; simp

theorem period_apply (τ : Matrix n n ℂ) (y) : period τ y = per τ (characteristic y) := rfl

theorem period_intCast (τ : Matrix n n ℂ) (y : n ⊕ n → ℤ) : period τ (fun i => y i) = periodVector τ y := by
  rw [period_apply, ← lat_characteristic, per_lat]

theorem torsion_eq (τ : Matrix n n ℂ) (N : ℕ) (y) : torsion τ N y = period τ fun i => y i / N := by
  rw [show (fun i => (y i / N : ℝ)) = (N : ℝ)⁻¹ • fun i => (y i : ℝ) from funext fun _ => div_eq_inv_mul ..,
    map_smul, period_intCast, torsion_apply, inv_natCast_smul_eq ℂ ℝ]

variable [DecidableEq n]

theorem period_surjective (hτ : τ ∈ upperHalfSpace n) : Function.Surjective (period τ) :=
  let ⟨P, h⟩ := InSiegelHalfSpace₂.exists_equiv hτ
  (h ▸ P.surjective).comp characteristic.surjective

theorem exists_isCompact (hτ : τ ∈ upperHalfSpace n) :
    ∃ K : Set (n → ℂ), IsCompact K ∧ ∀ z : n → ℂ, ∃ w ∈ K, (z : Torus τ) = w := by
  refine ⟨period τ '' Set.Icc 0 1, isCompact_Icc.image (period τ).continuous_of_finiteDimensional,
    (period_surjective hτ).forall.2 fun y => ⟨_, ⟨fun i => Int.fract (y i),
      ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩, rfl⟩, ?_⟩⟩
  refine QuotientAddGroup.eq_iff_sub_mem.2 ⟨fun i => ⌊y i⌋, ?_⟩
  rw [← period_intCast, ← map_sub]
  exact congrArg _ (by ext; simp)

theorem exists_tendsto_torsion (hτ : τ ∈ upperHalfSpace n) (z : n → ℂ) :
    ∃ y : ℕ → n ⊕ n → ℤ, Tendsto (fun N => torsion τ N (y N)) atTop (𝓝 z) := by
  obtain ⟨x, rfl⟩ := period_surjective hτ z
  refine ⟨fun N i => ⌊x i * N⌋, ?_⟩
  simp only [torsion_eq]
  refine ((period τ).continuous_of_finiteDimensional.tendsto x).comp (tendsto_pi_nhds.2 fun i => ?_)
  have h : Tendsto (fun N : ℕ => Int.fract (x i * N) / N) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (.of_forall fun _ => Int.fract_nonneg _)
      (.of_forall fun _ => (Int.fract_lt_one _).le) tendsto_natCast_atTop_atTop
  refine (sub_zero (x i) ▸ h.const_sub (x i)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [Int.fract]
  field_simp
  ring

omit [DecidableEq n] in
theorem realTheta_eq (hτ : τ.IsSymm) (y : n ⊕ n → ℝ) : realTheta τ y = ThetaSeriesValue τ (characteristic y) := by
  rw [ThetaSeriesValue, AnalyticThetaSeries.K.theta, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← ex_add₂, ex_eq]
  congr 1
  have h₁ : (fun i => (m i - y (.inr i) : ℂ)) = (fun i => (m i : ℂ)) + cx (characteristic y).1 := by
    ext
    simp [cx, characteristic_apply, sub_eq_add_neg]
  have h₂ : ∑ i, (m i - y (.inr i) + y (.inr i) / 2 : ℂ) * y (.inl i) =
      ((fun i => (m i : ℂ)) + (2⁻¹ : ℂ) • cx (characteristic y).1) ⬝ᵥ cx (characteristic y).2 :=
    Finset.sum_congr rfl fun i _ => congrArg₂ _ (by simp [cx, characteristic_apply]; ring) rfl
  dsimp only
  rw [h₂, h₁]
  simp only [per, two_nsmul, add_dotProduct, dotProduct_add, mulVec_add, smul_dotProduct, smul_eq_mul,
    dotProduct_mulVec_comm_of_isSymm₂ hτ (cx (characteristic y).1) fun i => (m i : ℂ)]
  ring

def halfTheta (τ : Matrix n n ℂ) (c : n ⊕ n → ℤ) (z : n → ℂ) : ℂ :=
  letI b : V n := (2⁻¹ : ℝ) • lat (characteristic c)
  ex (cx b.1 ⬝ᵥ (per τ b + (4 : ℂ) • z)) * AnalyticThetaSeries.K.theta τ ((2 : ℂ) • z + per τ b)

omit [DecidableEq n] in
theorem halfTheta_period (hτ : τ.IsSymm) (y : n ⊕ n → ℝ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c : n ⊕ n → ℤ,
    halfTheta τ c (period τ y) =
      κ * (e ((pairing (fun i => (c i : ℝ)) y : ℝ) / 2) * realTheta τ fun i => 2 * y i + c i / 2) := by
  refine ⟨ex (-4 * (cx (characteristic y).1 ⬝ᵥ period τ y)), ex_ne_zero₂ _, fun c => ?_⟩
  rw [show (fun i => 2 * y i + c i / 2) = (2 : ℝ) • y + (2⁻¹ : ℝ) • fun i => (c i : ℝ) by
    ext; simp [div_eq_inv_mul], realTheta_eq hτ, ← sym_characteristic, map_add, map_smul, map_smul,
    ← lat_characteristic, ← ex_eq, period_apply, halfTheta, ThetaSeriesValue]
  generalize lat (characteristic c) = b
  generalize characteristic y = a
  simp only [← mul_assoc, ← ex_add₂, per_add₂, per_smul₂, Prod.fst_add, Prod.smul_fst, cx_add_vec,
    cx_smul₂, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    cx_dotProduct_per hτ b a]
  push_cast
  congr 2
  ring

theorem halfTheta_add (hτ : τ ∈ upperHalfSpace n) (c l : n ⊕ n → ℤ) :
    halfTheta τ (c + 8 • l) = halfTheta τ c := by
  refine funext ((period_surjective hτ).forall.2 fun y => ?_)
  obtain ⟨κ, -, h⟩ := halfTheta_period hτ.1 y
  rw [h, h, show (fun i => 2 * y i + ((c + 8 • l) i : ℤ) / 2) =
    (fun i => 2 * y i + c i / 2) + fun i => ((4 * l i : ℤ) : ℝ) by ext; simp; ring, realTheta_add_int,
    ← mul_assoc (e _), ← e_add]
  congr 2
  refine Theta.e_congr (pairing c l + 8 * splitForm l) ?_
  simp only [pairing, splitForm, Pi.add_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem isThetaFunction_halfTheta (hτ : τ ∈ upperHalfSpace n) (c : n ⊕ n → ℤ) :
    IsThetaFunction τ 4 (halfTheta τ c) where
  differentiable := (differentiable_ex.comp (by simp only [dotProduct]; fun_prop)).mul
    ((differentiableOn_univ.1 (analyticOnNhd_theta_univ hτ).differentiableOn).comp (by fun_prop))
  automorphy z y := by
    have hb : (fun i => ((y (.inr i) : ℤ) : ℂ)) = -cx (lat (characteristic y)).1 := by
      ext
      simp [cx, lat, characteristic_apply]
    simp only [hb, ← per_lat, halfTheta]
    generalize characteristic y = l
    generalize characteristic c = b
    have h := theta_add_per_lat hτ.1 ((2 : ℂ) • z + per τ ((2⁻¹ : ℝ) • lat b)) ((2 : ℤ) • l)
    rw [ThetaTorsionValues.lat_smul, per_smul₂ _ (lat l), add_right_comm] at h
    push_cast at h
    rw [smul_add (2 : ℂ), h]
    simp only [← mul_assoc, ex_eq, ← e_add]
    congr 1
    refine Theta.e_congr (b.1 ⬝ᵥ l.2 - b.2 ⬝ᵥ l.1) ?_
    simp only [per_smul₂, Prod.smul_fst, cx_smul₂, two_nsmul, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, mulVec_smul, mulVec_neg, neg_dotProduct, dotProduct_neg,
      cx_dotProduct_per hτ.1 (lat b) (lat l), sym_lat_lat]
    push_cast
    ring

def representative (b : ThetaIndex n 2) : n ⊕ n → ℤ := characteristic.symm (ThetaTorsionValues.up b)

omit [DecidableEq n] in
theorem halfTheta_representative (τ : Matrix n n ℂ) (b : ThetaIndex n 2) :
    halfTheta τ (representative b) = fun z => hvec 2 τ z b := by
  ext z
  simp only [halfTheta, representative, LinearEquiv.apply_symm_apply, hvec, ThetaTorsionValues.pt_eq, Nat.cast_ofNat,
    show (2 * 2 : ℂ) = 4 by norm_num]

theorem isThetaEmbedding_halfTheta (hτ : τ ∈ upperHalfSpace n) {J : Type} {c : J → n ⊕ n → ℤ} (s : ThetaIndex n 2 → J)
    (hs : ∀ b, c (s b) = representative b) : IsThetaEmbedding τ 4 fun j => halfTheta τ (c j) := by
  have H (b) : halfTheta τ (c (s b)) = fun z => hvec 2 τ z b := by rw [hs, halfTheta_representative]
  have hv (z) : ∃ (a : V n) (κ : ℂ), κ ≠ 0 ∧ per τ a = z ∧ AnalyticThetaSeries.K.vec 2 τ a = κ • hvec 2 τ z := by
    obtain ⟨y, rfl⟩ := period_surjective hτ z
    exact ⟨characteristic y, _, ex_ne_zero₂ _, rfl, InSiegelHalfSpace₂.vec_eq hτ ..⟩
  refine ⟨fun j => isThetaFunction_halfTheta hτ _, fun z => ?_, fun z z' r h => ?_, fun z v r h => ?_⟩
  · obtain ⟨a, κ, -, -, ha⟩ := hv z
    have h0 : κ • hvec 2 τ z ≠ 0 := ha ▸ InSiegelHalfSpace₂.vec_ne hτ even_two two_ne_zero a
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (right_ne_zero_of_smul h0 :)
    exact ⟨s b, by rwa [H]⟩
  · have h : hvec 2 τ z = r • hvec 2 τ z' := funext fun b => by simpa [H] using h (s b)
    obtain ⟨a, κ, -, rfl, ha⟩ := hv z
    obtain ⟨a', κ', h0, rfl, ha'⟩ := hv z'
    obtain ⟨l, rfl⟩ := InSiegelHalfSpace₂.vec_inj hτ (a := a) (a' := a') (c := κ * r / κ')
      (by rw [ha, ha', h, smul_smul, smul_smul, div_mul_cancel₀ _ h0])
    obtain ⟨y, rfl⟩ := characteristic.surjective l
    rw [per_add₂, per_lat]
    exact QuotientAddGroup.mk_add_of_mem _ ⟨y, rfl⟩
  · refine InSiegelHalfSpace₂.eq_zero_of_fderiv_thetaVector_eq_smul hτ (z := z) (c := r) (funext fun b => ?_)
    have hd (b) : DifferentiableAt ℂ (fun z => hvec 2 τ z b) z :=
      H b ▸ (isThetaFunction_halfTheta hτ _).differentiable z
    rw [show fderiv ℂ (hvec 2 τ) z = _ from fderiv_pi hd]
    simpa [H] using h (s b)

end MainClauses.AnabelianReciprocity.Forms.Siegel.ConjugateTorus
