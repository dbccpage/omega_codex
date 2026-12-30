import Gln.GaussianModel.FormsAsCovers.Boundary.LowerBound.PartitionsOfUnity
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.EvenFourierTransform
import Mathlib.Analysis.Fourier.Convolution

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 MeasureTheory Function Real
open scoped ContDiff FourierTransform ComplexOrder Convolution RealInnerProductSpace
variable {n : ℕ} {f ρ S : ℝ → ℝ} {x w R : ℝ}

structure IsEvenBump (R : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  even (x : ℝ) : f (-x) = f x
  nonneg (x : ℝ) : 0 ≤ f x
  pos : 0 < f 0
  lt {x : ℝ} : f x ≠ 0 → |x| < R

def Definite (f : ℝ → ℝ) : Prop := ∀ ξ : ℝ, 0 ≤ 𝓕 (fun x => (f x : ℂ)) ξ

def square (ρ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, ρ y * ρ (x - y)

theorem Definite.mul (h : Definite f) (p : 0 ≤ w) : Definite fun x => w * f x := fun ξ => by
  have := mul_nonneg (Complex.zero_le_real.2 p) (h ξ)
  simpa only [fourier_eq, ← integral_const_mul, Complex.ofReal_mul, mul_smul_comm] using this

namespace IsEvenBump
variable (h : IsEvenBump R ρ)
include h

theorem continuous : Continuous ρ := h.smooth.continuous

theorem compact : HasCompactSupport ρ := .intro (isCompact_Icc (a := -R) (b := R)) fun _ m => by_contra fun z => m (abs_le.1 (h.lt z).le)

theorem integrable (c : Continuous f) : Integrable fun y => ρ y * f y := (h.continuous.mul c).integrable_of_hasCompactSupport h.compact.mul_right

theorem integral_pos : 0 < ∫ x, ρ x := h.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero h.compact h.nonneg h.pos.ne'

theorem mul (p : 0 < w) : IsEvenBump R fun x => w * ρ x :=
  ⟨contDiff_const.mul h.1, by simp [h.even], fun x => mul_nonneg p.le (h.nonneg x), mul_pos p h.pos, fun z => h.lt (right_ne_zero_of_mul z)⟩

protected theorem square : IsEvenBump (2 * R) (square ρ) where
  smooth := h.compact.contDiff_convolution_right (.mul ℝ ℝ) h.continuous.locallyIntegrable h.1
  even x := by rw [square, ← integral_neg_eq_self]; simp only [← neg_sub', h.even, square]
  nonneg x := integral_nonneg fun y => mul_nonneg (h.nonneg _) (h.nonneg _)
  pos := by
    simpa [square, h.even] using (h.continuous.mul h.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) h.compact.mul_right
      (fun _ => mul_self_nonneg _) (mul_pos h.pos h.pos).ne'
  lt {x} z := by
    obtain ⟨y, z⟩ := exists_ne_zero_of_integral_ne_zero z
    have := h.lt (left_ne_zero_of_mul z); have := h.lt (right_ne_zero_of_mul z); grind

theorem square_le (x) : square ρ x ≤ square ρ 0 := by
  have i := h.integrable h.continuous
  have c := h.continuous
  have := integral_mono ((h.integrable (f := fun y => ρ (x - y)) (by fun_prop)).const_mul 2) (i.add (i.comp_sub_left x)) fun y => by
    simp only [Pi.add_apply]; linarith [sq_nonneg (ρ y - ρ (x - y))]
  rw [integral_add' i (i.comp_sub_left x), integral_sub_left_eq_self (fun y => ρ y * ρ y), integral_const_mul] at this
  simp only [square, zero_sub, h.even]; linarith

theorem definite : Definite (square ρ) := fun ξ => by
  have i : Integrable fun x => (ρ x : ℂ) := (h.continuous.integrable_of_hasCompactSupport h.compact).ofReal
  have e : (fun x => (square ρ x : ℂ)) = (fun x => (ρ x : ℂ)) ⋆[.mul ℂ ℂ] fun x => (ρ x : ℂ) := by
    ext x; simp [square, convolution, ← integral_complex_ofReal]
  have s : star (𝓕 (fun x => (ρ x : ℂ)) ξ) = 𝓕 (fun x => (ρ x : ℂ)) ξ := by
    rw [fourier_eq, Complex.star_def, ← integral_conj, ← integral_neg_eq_self]
    simp [Circle.smul_def, h.even]
  rw [e, fourier_mul_convolution_eq i i]
  simpa only [s] using star_mul_self_nonneg (𝓕 (fun x => (ρ x : ℂ)) ξ)

end IsEvenBump

open Classical in
def lift (f : ℝ → ℝ) (x : 𝔸) : ℝ := if x.2 ∈ Zhat then f x.1 else 0

theorem lift_of_int {x : 𝔸} (h : x.2 ∈ Zhat) : lift f x = f x.1 := by simp [lift, h]

theorem lift_ne_zero {x : 𝔸} : lift f x ≠ 0 ↔ x.2 ∈ Zhat ∧ f x.1 ≠ 0 := by simp [lift]

theorem level_lift (c : Continuous f) : Level (lift f) where
  continuous := by
    classical
    have : IsClopen {x : 𝔸 | x.2 ∈ Zhat} := IsClopen.preimage ⟨isCompact_Zhat.isClosed, isOpen_Zhat⟩ continuous_snd
    exact Continuous.if (by simp [this.frontier_eq]) (by fun_prop) continuous_const
  int h := by simp [lift, h]
  congr {x y} h := by
    classical exact if_congr (by simpa using add_mem_cancel_left (y := y.2) (int_of_null h)) (congrArg f (sub_eq_zero.1 (mem_null.1 h).1)) rfl

theorem IsEvenBump.nice (h : IsEvenBump R f) : Nice (lift f) :=
  ⟨level_lift h.continuous, R, fun _ l => by_contra fun z => (h.lt (lift_ne_zero.1 z).2).not_ge l⟩

theorem step_lift (c : Continuous S) (a : ∀ x ≤ -R, S x = 0) (b : ∀ x ≥ R, S x = 1) : Step (lift S) :=
  ⟨level_lift c, R, fun _ i => lift_of_int i ▸ ⟨a _, b _⟩⟩

theorem tile_lift (h : Step (lift S)) (e : ∀ x, f x = S (1 + x) - S x) : Tile (lift f) :=
  ⟨_, h, funext fun x => by by_cases i : x.2 ∈ Zhat <;> simp [lift, i, e, add_mem_cancel_left (one_mem Zhat)]⟩

def chi (x : ℝ) : ℝ := smoothTransition (1 + x) - smoothTransition x

@[simp] theorem chi_zero : chi 0 = 1 := by simp [chi]

open smoothTransition in
theorem isEvenBump_chi : IsEvenBump 1 chi where
  smooth := by unfold chi; fun_prop
  even x := by
    have e (x) : smoothTransition (1 - x) = 1 - smoothTransition x := by
      have := (pos_denom x).ne'
      simp only [smoothTransition, sub_sub_cancel]; rw [add_comm]; field_simp; ring
    have := e x; have := e (1 + x); grind [chi]
  nonneg x := sub_nonneg.2 (smoothTransition.monotone (by simp))
  pos := by simp
  lt {x} z := by
    have := @zero_of_nonpos x; have := @zero_of_nonpos (1 + x); have := @one_of_one_le x; have := @one_of_one_le (1 + x); grind [chi]

theorem step_smooth : Step (lift smoothTransition) :=
  step_lift (R := 1) (by fun_prop) (fun _ _ => smoothTransition.zero_of_nonpos (by linarith)) fun _ => smoothTransition.one_of_one_le

theorem tile_chi : Tile (lift chi) := tile_lift step_smooth fun _ => rfl

def wide (x : ℝ) : ℝ := (∫ y, chi y)⁻¹ * square chi x

theorem isEvenBump_two_wide : IsEvenBump 2 wide := mul_one (2 : ℝ) ▸ isEvenBump_chi.square.mul (inv_pos.2 isEvenBump_chi.integral_pos)

theorem definite_wide : Definite wide := isEvenBump_chi.definite.mul (inv_pos.2 isEvenBump_chi.integral_pos).le

theorem tile_wide : Tile (lift wide) := by
  have key (x a : ℝ) (h : ∀ y, |y| < 1 → smoothTransition (x - y) = a) : (∫ y, chi y)⁻¹ * ∫ y, chi y * smoothTransition (x - y) = a := by
    rw [inv_mul_eq_iff_eq_mul₀ isEvenBump_chi.integral_pos.ne', ← integral_mul_const]
    congr with y; have := isEvenBump_chi.lt (x := y); grind
  refine tile_lift (S := fun x => (∫ y, chi y)⁻¹ * ∫ y, chi y * smoothTransition (x - y)) (step_lift (R := 2)
    (continuous_const.mul (isEvenBump_chi.compact.continuous_convolution_left (.mul ℝ ℝ) isEvenBump_chi.continuous smoothTransition.continuous.locallyIntegrable))
    (fun x _ => key _ _ fun y _ => smoothTransition.zero_of_nonpos (by grind)) fun x _ => key _ _ fun y _ => smoothTransition.one_of_one_le (by grind)) fun x => ?_
  rw [← mul_sub, ← integral_sub (isEvenBump_chi.integrable (by fun_prop)) (isEvenBump_chi.integrable (by fun_prop))]
  simp only [← mul_sub, add_sub_assoc]; rfl

def narrow (w x : ℝ) : ℝ := (square (fun y => chi (y / (w / 2))) 0)⁻¹ * square (fun y => chi (y / (w / 2))) x

section
variable (p : 0 < w)
include p

theorem isEvenBump_half_chi_div : IsEvenBump (w / 2) fun y => chi (y / (w / 2)) :=
  ⟨isEvenBump_chi.1.comp (by fun_prop), by simp [neg_div, isEvenBump_chi.even], fun _ => isEvenBump_chi.nonneg _, by simp, fun z => by
    simpa only [abs_div _ (w / 2), abs_of_pos (half_pos p), div_lt_one (half_pos p)] using isEvenBump_chi.lt z⟩

theorem isEvenBump_narrow : IsEvenBump w (narrow w) := by
  have := (isEvenBump_half_chi_div p).square
  rw [show 2 * (w / 2) = w by ring] at this
  exact this.mul (inv_pos.2 this.pos)

theorem definite_narrow : Definite (narrow w) := (isEvenBump_half_chi_div p).definite.mul (inv_pos.2 (isEvenBump_half_chi_div p).square.pos).le

theorem narrow_zero : narrow w 0 = 1 := inv_mul_cancel₀ (isEvenBump_half_chi_div p).square.pos.ne'

theorem narrow_le (x) : narrow w x ≤ 1 := (inv_mul_le_one₀ (isEvenBump_half_chi_div p).square.pos).2 ((isEvenBump_half_chi_div p).square_le x)

end

variable {F : Fin n → ℝ → ℝ}

def AreEvenBumps (F : Fin n → ℝ → ℝ) : Prop := ∀ i, ∃ R, IsEvenBump R (F i)

theorem AreEvenBumps.exists (h : AreEvenBumps F) : ∃ φ : SchwartzMap (Euc (Fin n)) ℝ, ∀ u, φ u = ∏ i, F i (u i) := by
  choose R h using h
  have : HasCompactSupport fun u : Fin n → ℝ => ∏ i, F i (u i) := .intro (isCompact_univ_pi fun i => (h i).compact) fun x m => by
    obtain ⟨i, m⟩ := not_forall.1 (mt Set.mem_univ_pi.2 m)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport (f := F i) m)
  exact ⟨(this.comp_homeomorph (EuclideanSpace.equiv _ ℝ).toHomeomorph).toSchwartzMap
    (contDiff_prod fun i _ => (h i).1.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff), fun _ => rfl⟩

def product (F : Fin n → ℝ → ℝ) : Test (Fin n) ℝ := .cell (Classical.epsilon fun φ : SchwartzMap (Euc (Fin n)) ℝ => ∀ u, φ u = ∏ i, F i (u i)) 0 1

@[simp] theorem level_product : (product F).level = 1 := Test.level_cell_one _

namespace AreEvenBumps
variable (h : AreEvenBumps F)
include h

theorem apply (x) : product F x = ∏ i, lift (F i) (x i) := by
  classical
  simp only [product, Test.cell_apply _ _ one_ne_zero, Classical.epsilon_spec h.exists, lift, Fintype.prod_ite_zero, sub_zero, mem_lattice_one]
  congr

theorem nonneg (x) : 0 ≤ product F x := h.apply x ▸ Finset.prod_nonneg fun i _ => by
  unfold lift; split_ifs; exacts [(h i).choose_spec.nonneg _, le_rfl]

theorem even (x) : product F (-x) = product F x := by
  classical simp only [h.apply]; exact Finset.prod_congr rfl fun i _ => if_congr neg_mem_iff ((h i).choose_spec.even _) rfl

theorem definite (d : ∀ i, Definite (F i)) (ξ) : 0 ≤ Test.mirror (product F) ξ := by
  have e := Classical.epsilon_spec h.exists
  rw [product, Graph.GraphBandOrders.IsPair.mirror_apply ⟨⟨_, rfl⟩, by simp [e, fun i => (h i).choose_spec.even], fun _ => rfl⟩]
  classical
  refine ite_nonneg ?_ le_rfl
  generalize Classical.epsilon (α := SchwartzMap (Euc (Fin n)) ℝ) _ = φ at e ⊢
  generalize real ξ = ξ
  have : 0 ≤ 𝓕 (fun u => (φ u : ℂ)) ξ := by
    refine (Finset.prod_nonneg (s := .univ) fun i _ => d i (ξ i)).trans_eq ?_
    simp only [fourier_eq', ← integral_fintype_prod_volume_eq_prod]
    rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    simp [e, Finset.prod_mul_distrib, ← Complex.exp_sum, PiLp.inner_apply, Finset.mul_sum, Finset.sum_mul]
  have i : Integrable fun u => (φ u : ℂ) := φ.integrable.ofReal
  rw [fourier_eq] at this
  refine this.1.trans_eq ((integral_re ((fourierIntegral_convergent_iff ξ).2 i)).symm.trans ?_)
  congr 1 with u
  simp only [Circle.smul_def, fourierChar_apply, smul_eq_mul, RCLike.re_to_complex, mul_neg, real_inner_comm]
  erw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, cos_neg]

end AreEvenBumps

def halfVec (j : Fin n) : Fin n → 𝔸 := Pi.single j (algebraMap ℚ 𝔸 2⁻¹)

theorem psi_halfVec (j : Fin n) (x) : psi (halfVec j ⬝ᵥ x) = char (x j) := by rw [halfVec, single_dotProduct, ← Algebra.smul_def, char]

def realModulation (j : Fin n) (φ : Test (Fin n) ℝ) : Test (Fin n) ℝ := Test.map Complex.reCLM (Test.modulate (halfVec j) (Test.toComplex φ))

variable {j : Fin n} {φ : Test (Fin n) ℝ}

@[simp] theorem realModulation_apply (x) : realModulation j φ x = (char (x j)).re * φ x := by simp [realModulation, psi_halfVec]

theorem integral_realModulation (h : φ.level = 1) : ∫ x, realModulation j φ x = 0 := by
  simp only [realModulation_apply, ← psi_halfVec, ← Test.mirror_eq]
  by_contra z
  have := (Test.hasLevel_iff.2 ⟨one_ne_zero, h ▸ φ.level_mirror_dvd⟩).support z
  obtain ⟨m, e⟩ := algebraMap_mem_Zhat (q := 2⁻¹).1 (by simpa [halfVec, -map_inv₀] using mem_lattice.1 this j)
  simpa using congrArg Rat.den e

theorem mirror_modulation_nonneg (h : ∀ ξ, 0 ≤ Test.mirror φ ξ) (ξ) : 0 ≤ Test.mirror (realModulation j φ) ξ := by
  have i (ξ) := Chain.integrable_re_psi_mul φ ξ 0
  have := add_nonneg (h (ξ + halfVec j)) (h (ξ + -halfVec j))
  simp only [add_zero] at i
  rw [Test.mirror_eq, Test.mirror_eq, ← integral_add (i _) (i _)] at this
  refine nonneg_of_mul_nonneg_right (this.trans_eq ?_) two_pos
  rw [Test.mirror_eq, ← integral_const_mul]
  congr with x
  simp only [add_dotProduct, neg_dotProduct, coe_psi_add, ← conj_psi, psi_halfVec]
  simp; ring

end FormsAsCovers.Boundary.Lower
