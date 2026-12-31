import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TateTensors.ConjugateTensors
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Holomorphy
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.Angle
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.ProductDecay
import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelSpace.RationalReductionCred

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem norm_circleExp₄ (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  have : (2 * Real.pi * I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem thetaTranslate_const_smul (b : Fin (g + g) → ℝ) (c : ℂ) (F : (Fin (g + g) → ℝ) → ℂ) :
    tr b (c • F) = c • tr b F := by
  funext x; simp only [tr, Pi.smul_apply, smul_eq_mul]; ring

theorem norm_thetaTranslate_apply (b : Fin (g + g) → ℝ) (F : (Fin (g + g) → ℝ) → ℂ) (x : Fin (g + g) → ℝ) :
    ‖tr b F x‖ = ‖F (x + b)‖ := by
  simp only [tr, norm_mul, norm_circleExp₄, one_mul]

theorem small_finset_prod₂ {ι : Type} (s : Finset ι) {H : ℝ} {x : ι → ℂ} (h : ∀ i ∈ s, IsSmallAlgebraicInteger H (x i)) :
    IsSmallAlgebraicInteger (H ^ s.card) (∏ i ∈ s, x i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _; simpa using isSmallAlgebraicInteger_natCast 1
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem divVector_smul_cancel (c : ℤ) (N N' : ℕ) (hc : (c : ℝ) ≠ 0) (h : (N : ℝ) = c * N')
    (v : Fin n → ℤ) : rr N (c • v) = rr N' v := by
  funext i
  simp only [rr, Pi.smul_apply, smul_eq_mul, Int.cast_mul, h]
  rw [mul_div_mul_left _ _ hc]

theorem map_intCast_mulVec_divVector (B : Mat ℤ n) (N : ℕ) (m : Fin n → ℤ) :
    B.map (Int.cast : ℤ → ℝ) *ᵥ rr N m = rr N (B *ᵥ m) := by
  funext i
  simp only [rr, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
    Finset.sum_div, mul_div_assoc]

theorem map_intCast_mulVec_intVector (B : Mat ℤ n) (m : Fin n → ℤ) :
    B.map (Int.cast : ℤ → ℝ) *ᵥ zr m = zr (B *ᵥ m) := by
  funext i
  simp only [zr, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]

theorem realSymplecticForm_mulVec {B : Mat ℝ (g + g)} (hB : IsSymplecticMatrix B) (x y : Fin (g + g) → ℝ) :
    RealAlternatingForm (B *ᵥ x) (B *ᵥ y) = RealAlternatingForm x y := by
  unfold RealAlternatingForm
  rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
    Matrix.vecMul_vecMul, ← Matrix.mul_assoc, show Bᵀ * StandardAlternatingMatrix₂ ℝ g * B = StandardAlternatingMatrix₂ ℝ g from hB,
    Matrix.dotProduct_mulVec]

theorem realSymplecticForm_ratCast (x y : Fin (g + g) → ℚ) :
    RealAlternatingForm (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) = ((x ⬝ᵥ StandardAlternatingMatrix₂ ℚ g *ᵥ y : ℚ) : ℝ) := by
  unfold RealAlternatingForm
  rw [← symplecticForm_map (Rat.castHom ℝ)]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul,
    Rat.coe_castHom]

theorem signSection_comp_mulVec (hF : Facts g) {k : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k) {b : Mat ℤ (g + g)}
    (hb : IsSymplecticMatrix b) {G : (Fin (g + g) → ℝ) → ℂ} (hG : SignSec (per (cx k)) G) :
    SignSec (per (cx (k * b.map (Int.cast : ℤ → ℝ)))) fun x => G (b.map (Int.cast : ℤ → ℝ) *ᵥ x) := by
  have hbR : IsSymplecticMatrix (b.map (Int.cast : ℤ → ℝ)) := hb.map (Int.castRingHom ℝ)
  refine ⟨hF.act k _ G hk hbR hG.1, fun l => ?_⟩
  obtain ⟨ε, hε, h⟩ := hG.2 (b *ᵥ l)
  refine ⟨ε, hε, funext fun x => ?_⟩
  have := congrFun h (b.map (Int.cast : ℤ → ℝ) *ᵥ x)
  simp only [tr, Pi.smul_apply, smul_eq_mul] at this ⊢
  rw [Matrix.mulVec_add, ← realSymplecticForm_mulVec hbR (zr l) x, map_intCast_mulVec_intVector, this]

theorem carries_mod_prime_pow_of_dvd {T J : Type} [Fintype J] [DecidableEq J] {p ν j : ℕ} [Fact p.Prime]
    {N : ℕ} (hN : p ^ ν ∣ N) {U : Mat ℤ (g + g)} {χ : ℤ} (hχ : IsCoprime χ N)
    (hU : ∀ i k, (N : ℤ) ∣ (Uᵀ * StandardAlternatingMatrix₂ ℤ g * U - χ • StandardAlternatingMatrix₂ ℤ g) i k) {ψ ψ' : T → Ten ℤ J (g + g)}
    (h : ∀ t i, (N : ℤ) ∣ ev (ψ' t) U i - χ ^ j * ψ t i) :
    Carries j (md (p ^ ν) ψ) (md (p ^ ν) ψ') (U.map (Int.cast : ℤ → ZMod (p ^ ν))) := by
  set R := Int.castRingHom (ZMod (p ^ ν)) with hR
  have hdiv : ∀ z : ℤ, (N : ℤ) ∣ z → R z = 0 := by
    intro z hz
    rw [hR, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_trans (by exact_mod_cast hN) hz
  refine ⟨R χ, ?_, ?_, ?_⟩
  · obtain ⟨u, v, huv⟩ := hχ
    have h1 := congrArg R huv
    rw [map_add, map_mul, map_mul, map_one, hdiv (N : ℤ) dvd_rfl, mul_zero, add_zero] at h1
    exact IsUnit.of_mul_eq_one (R u) (by rw [mul_comm]; exact h1)
  · have e1 : (U.map (Int.cast : ℤ → ZMod (p ^ ν)))ᵀ * StandardAlternatingMatrix₂ (ZMod (p ^ ν)) g *
        U.map (Int.cast : ℤ → ZMod (p ^ ν)) = (Uᵀ * StandardAlternatingMatrix₂ ℤ g * U).map R := by
      rw [← symplecticForm_map R, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]; rfl
    rw [e1, ← symplecticForm_map R]
    ext i k
    have := hdiv _ (hU i k)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul] at this
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    exact sub_eq_zero.1 this
  · intro t
    funext i
    have e2 := congrFun (ev_map R (ψ' t) U) i
    have := hdiv _ (h t i)
    rw [map_sub, map_mul, map_pow, sub_eq_zero] at this
    exact e2.symm.trans this

end MumfordTateTateForms
