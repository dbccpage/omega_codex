import Gln.ArtinConjecture.GaloisFields.LFunctions.ChoiceOfForm.MeanProperties
set_option autoImplicit false
open MeasureTheory Complex
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Pick
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

theorem rmul {T : ℝ} (hT : 0 < T) (x y : ℝ) : T ^ x * T ^ y = T ^ (x + y) := (Real.rpow_add hT x y).symm

theorem total {T a η D₀ K₈ K₉₂ K₉₃ cJ Dn M nx : ℝ} (hT : 1 ≤ T) (ha : 0 < a) (ha' : a ≤ 1 / 100) (hη : η = a / 20)
    (hD₀ : 0 ≤ D₀) (hK₈ : 0 ≤ K₈) (hK₉₂ : 0 ≤ K₉₂) (hK₉₃ : 0 ≤ K₉₃) (hnx : 0 ≤ nx) (hJ0 : 0 ≤ cJ) (hJ : cJ ≤ 2 * T)
    (hn0 : 0 ≤ Dn) (hn : Dn ≤ D₀ * T ^ (a + η)) (hM : M = K₈ * D₀ * T ^ (2 * a + 2 * η - 1)) :
    4 * cJ ^ 2 * M ^ 2 / T ^ (6 * a) + Dn * (cJ ^ 2 * M ^ 4 * (K₉₂ * T ^ η * T ^ (8 / 5 : ℝ)) / T ^ (-1 / 5 : ℝ) +
      2 / T ^ 2 + cJ * (nx * (K₉₃ * T ^ (η - 2)))) ≤
    (16 * K₈ ^ 2 * D₀ ^ 2 + 4 * K₈ ^ 4 * D₀ ^ 4 * K₉₂ * D₀ + 2 * D₀ + 2 * nx * K₉₃ * D₀) * T ^ (-a) := by
  have h0 : 0 < T := by linarith
  have hle : ∀ x : ℝ, x ≤ -a → T ^ x ≤ T ^ (-a) := fun x hx => Real.rpow_le_rpow_of_exponent_le hT hx
  have hJ2 : cJ ^ 2 ≤ 4 * T ^ (2 : ℝ) := by
    rw [Real.rpow_two]; nlinarith
  have hM0 : 0 ≤ M := by subst hM; positivity
  have eM2 : M ^ 2 = K₈ ^ 2 * D₀ ^ 2 * T ^ (4 * a + 4 * η - 2) := by
    rw [hM, mul_pow, mul_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul h0.le]; ring_nf
  have eM4 : M ^ 4 = K₈ ^ 4 * D₀ ^ 4 * T ^ (8 * a + 8 * η - 4) := by
    rw [hM, mul_pow, mul_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul h0.le]; ring_nf
  have h1 : 4 * cJ ^ 2 * M ^ 2 / T ^ (6 * a) ≤ 16 * K₈ ^ 2 * D₀ ^ 2 * T ^ (-a) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg h0.le, eM2]
    calc 4 * cJ ^ 2 * (K₈ ^ 2 * D₀ ^ 2 * T ^ (4 * a + 4 * η - 2)) * T ^ (-(6 * a))
        ≤ 4 * (4 * T ^ (2 : ℝ)) * (K₈ ^ 2 * D₀ ^ 2 * T ^ (4 * a + 4 * η - 2)) * T ^ (-(6 * a)) := by gcongr
      _ = 16 * K₈ ^ 2 * D₀ ^ 2 * (T ^ (2 : ℝ) * T ^ (4 * a + 4 * η - 2) * T ^ (-(6 * a))) := by ring
      _ ≤ _ := by
        rw [rmul h0, rmul h0]
        exact mul_le_mul_of_nonneg_left (hle _ (by linarith)) (by positivity)
  have h2 : Dn * (cJ ^ 2 * M ^ 4 * (K₉₂ * T ^ η * T ^ (8 / 5 : ℝ)) / T ^ (-1 / 5 : ℝ)) ≤
      4 * K₈ ^ 4 * D₀ ^ 4 * K₉₂ * D₀ * T ^ (-a) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg h0.le, eM4]
    calc Dn * (cJ ^ 2 * (K₈ ^ 4 * D₀ ^ 4 * T ^ (8 * a + 8 * η - 4)) * (K₉₂ * T ^ η * T ^ (8 / 5 : ℝ)) * T ^ (-(-1 / 5) : ℝ))
        ≤ D₀ * T ^ (a + η) * (4 * T ^ (2 : ℝ) * (K₈ ^ 4 * D₀ ^ 4 * T ^ (8 * a + 8 * η - 4)) *
            (K₉₂ * T ^ η * T ^ (8 / 5 : ℝ)) * T ^ (-(-1 / 5) : ℝ)) := by gcongr
      _ = 4 * K₈ ^ 4 * D₀ ^ 4 * K₉₂ * D₀ *
          (T ^ (a + η) * T ^ (2 : ℝ) * T ^ (8 * a + 8 * η - 4) * T ^ η * T ^ (8 / 5 : ℝ) * T ^ (-(-1 / 5) : ℝ)) := by ring
      _ ≤ _ := by
        rw [rmul h0, rmul h0, rmul h0, rmul h0, rmul h0]
        exact mul_le_mul_of_nonneg_left (hle _ (by linarith)) (by positivity)
  have h3 : Dn * (2 / T ^ 2) ≤ 2 * D₀ * T ^ (-a) := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast T 2, ← Real.rpow_neg h0.le]
    calc Dn * (2 * T ^ (-((2 : ℕ) : ℝ))) ≤ D₀ * T ^ (a + η) * (2 * T ^ (-((2 : ℕ) : ℝ))) := by gcongr
      _ = 2 * D₀ * (T ^ (a + η) * T ^ (-((2 : ℕ) : ℝ))) := by ring
      _ ≤ _ := by
        rw [rmul h0]
        exact mul_le_mul_of_nonneg_left (hle _ (by norm_num; linarith)) (by positivity)
  have h4 : Dn * (cJ * (nx * (K₉₃ * T ^ (η - 2)))) ≤ 2 * nx * K₉₃ * D₀ * T ^ (-a) := by
    calc Dn * (cJ * (nx * (K₉₃ * T ^ (η - 2))))
        ≤ D₀ * T ^ (a + η) * (2 * T ^ (1 : ℝ) * (nx * (K₉₃ * T ^ (η - 2)))) := by
          rw [Real.rpow_one]; gcongr
      _ = 2 * nx * K₉₃ * D₀ * (T ^ (a + η) * T ^ (1 : ℝ) * T ^ (η - 2)) := by ring
      _ ≤ _ := by
        rw [rmul h0, rmul h0]
        exact mul_le_mul_of_nonneg_left (hle _ (by linarith)) (by positivity)
  rw [mul_add, mul_add, add_mul, add_mul, add_mul]
  linarith

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

theorem vectorNorm_eq_sqrt_integral_compact (hPt : ArtinGalois.MeanValueSeriesProperties.Point) (hW : W.Ax c) (o₀ : W.Ω i) {I : Type} [Fintype I] (v : I → W.Pt i → ℂ) :
    ArtinGalois.BalanceStatements.vn W i v = Real.sqrt (∫ g, ∑ t, ‖v t (o₀, g)‖ ^ 2 ∂W.μK) := by
  rw [ArtinGalois.BalanceStatements.vn, nrm2 hPt hW o₀]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  show ‖((Real.sqrt (∑ t, ‖v t (o₀, g)‖ ^ 2) : ℝ) : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun t _ => sq_nonneg _)]

def extendByZeroInt (J : Finset ℤ) (l : J → ℝ) (t : ℤ) : ℝ := if h : t ∈ J then l ⟨t, h⟩ else 0

def extP (J : Finset ℤ) (P : J → J → W.K → ℂ) (t t' : ℤ) : W.K → ℂ :=
  if h : t ∈ J then if h' : t' ∈ J then P ⟨t, h⟩ ⟨t', h'⟩ else 0 else 0

theorem extendByZeroInt_coe (J : Finset ℤ) (l : J → ℝ) (t : J) : extendByZeroInt J l t = l t := dif_pos t.2

theorem extendMatrix_coe (J : Finset ℤ) (P : J → J → W.K → ℂ) (t t' : J) : extP J P t t' = P t t' := by
  rw [extP, dif_pos t.2, dif_pos t'.2]

theorem vn_eq_sqrt_integral_extendByZeroInt (hPt : ArtinGalois.MeanValueSeriesProperties.Point) (hW : W.Ax c) (o₀ : W.Ω i) (J : Finset ℤ) (P : J → J → W.K → ℂ) (l : J → ℝ)
    (w : ℤ → W.Pt i → ℂ) :
    ArtinGalois.BalanceStatements.vn W i (fun (t : J) z => ∑ t' : J, P t t' z.2 * l t' * w t' z - l t * w t z) =
      Real.sqrt (∫ g, ∑ t ∈ J, ‖dv J (extP J P) (extendByZeroInt J l) w t (o₀, g)‖ ^ 2 ∂W.μK) ∧
    ArtinGalois.BalanceStatements.vn W i (fun (t : J) z => (l t : ℂ) * w t z) =
      Real.sqrt (∫ g, ∑ t ∈ J, ‖(extendByZeroInt J l t : ℂ) * w t (o₀, g)‖ ^ 2 ∂W.μK) := by
  rw [vectorNorm_eq_sqrt_integral_compact hPt hW o₀, vectorNorm_eq_sqrt_integral_compact hPt hW o₀]
  constructor <;>
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    simp only [dv, ← Finset.sum_coe_sort J, extendMatrix_coe, extendByZeroInt_coe]

theorem extendMatrix_mem_and_hermitian_and_integral_le (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (hW : W.Ax c) (J : Finset ℤ) (P : J → J → W.K → ℂ) {Y M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t t', P t t' ∈ W.LenK i Y ∧ P t' t = star (P t t') ∧ W.integralLpNorm 8 (P t t') ≤ M) :
    (∀ t t', extP J P t t' ∈ W.LenK i Y) ∧ (∀ t t' g, extP J P t' t g = conj (extP J P t t' g)) ∧
      ∀ t t', ∫ g, ‖extP J P t t' g‖ ^ 8 ∂W.μK ≤ M ^ 8 := by
  refine ⟨fun t t' => ?_, fun t t' g => ?_, fun t t' => ?_⟩
  · unfold extP; split_ifs
    exacts [(h _ _).1, zero_mem _, zero_mem _]
  · unfold extP; split_ifs with h1 h2
    · rw [(h _ _).2.1, Pi.star_apply, RCLike.star_def]
    all_goals simp
  · unfold extP; split_ifs
    · exact integral_pow_eight_le (h _ _).2.2
    all_goals simp; positivity

end ArtinGaloisProofs.A6Pick
