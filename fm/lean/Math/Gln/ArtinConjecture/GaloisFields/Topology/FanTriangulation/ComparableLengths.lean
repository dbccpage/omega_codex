import Gln.ArtinConjecture.GaloisFields.Topology.FanTriangulation.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LinearAlgebra.HermitianForms.LoewnerOrder
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.FineTriangulationFan
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation ArtinGalois.NeighbourhoodTriangulation ArtinGalois.LoewnerFineOrderedFan

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem hermitianMatrix_map_add (x y : Fin N → Fin N → ℝ) : hm (x + y) = hm x + hm y := by
  ext a b; simp only [hm, Matrix.of_apply, Pi.add_apply, Matrix.add_apply]; push_cast; ring

theorem hermitianMatrix_map_smul (r : ℝ) (x : Fin N → Fin N → ℝ) : hm (r • x) = (r : ℂ) • hm x := by
  ext a b; simp only [hm, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]; push_cast; ring

theorem re_inv_form_le_of_posSemidef_sub {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} {a : ℝ} (ha : 0 < a)
    (hA : A.PosDef) (hB : (B - (a : ℂ) • A).PosSemidef) (w : n → ℂ) :
    (star w ⬝ᵥ (B⁻¹ *ᵥ w)).re ≤ a⁻¹ * (star w ⬝ᵥ (A⁻¹ *ᵥ w)).re := by
  have hac : (0 : ℂ) < (a : ℂ) := by exact_mod_cast ha
  have haA : ((a : ℂ) • A).PosDef := hA.smul hac
  have h := (inv_anti haA hB).dotProduct_mulVec_nonneg w
  have hu : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hA.isUnit
  have hk : ((a : ℂ) • A)⁻¹ = ((a⁻¹ : ℝ) : ℂ) • A⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ hu, smul_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ hac.ne', one_smul]
  rw [hk, sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  have h' := (Complex.nonneg_iff.1 h).1
  rw [Complex.sub_re, Complex.re_ofReal_mul] at h'
  linarith

theorem re_inv_form_nonneg_of_posDef {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.PosDef) (w : n → ℂ) :
    0 ≤ (star w ⬝ᵥ (A⁻¹ *ᵥ w)).re :=
  (Complex.nonneg_iff.1 (hA.inv.posSemidef.dotProduct_mulVec_nonneg w)).1

theorem vector_length_nonneg (X : Setup K N) {x : X.H} (hx : x ∈ X.cone) (v : Fin N → K) : 0 ≤ X.columnLength x v :=
  Finset.sum_nonneg fun σ _ => re_inv_form_nonneg_of_posDef (hx σ) _

theorem vector_length_le_of_posSemidef (X : Setup K N) {x y : X.H} {a : ℝ} (ha : 0 < a) (hx : x ∈ X.cone)
    (hy : ∀ σ, (hm (y σ) - (a : ℂ) • hm (x σ)).PosSemidef) (v : Fin N → K) :
    X.columnLength y v ≤ a⁻¹ * X.columnLength x v := by
  unfold Setup.columnLength
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun σ _ => re_inv_form_le_of_posSemidef_sub ha (hx σ) (hy σ) _

theorem detProduct_pos_of_mem_cone (X : Setup K N) {x : X.H} (hx : x ∈ X.cone) : 0 < X.detProduct₂ x :=
  Finset.prod_pos fun σ _ => (Complex.pos_iff.1 (hx σ).det_pos).1

theorem detProduct_le_of_posSemidef_sub (X : Setup K N) {x y : X.H} {b : ℝ} (hb : 0 < b) (hy : y ∈ X.cone)
    (h : ∀ σ, ((b : ℂ) • hm (x σ) - hm (y σ)).PosSemidef) :
    X.detProduct₂ y ≤ b ^ (N * Fintype.card X.Φ) * X.detProduct₂ x := by
  unfold Setup.detProduct₂
  have hbc : (0 : ℂ) < (b : ℂ) := by exact_mod_cast hb
  have key : ∀ σ : X.Φ, (hm (y σ)).det.re ≤ b ^ N * (hm (x σ)).det.re := by
    intro σ
    have := det_mono (hy σ) (h σ)
    rwa [det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at this
  calc ∏ σ, (hm (y σ)).det.re ≤ ∏ σ : X.Φ, (b ^ N * (hm (x σ)).det.re) :=
        Finset.prod_le_prod₀ (fun σ _ => (Complex.pos_iff.1 (hy σ).det_pos).1.le) (fun σ _ => key σ)
    _ = b ^ (N * Fintype.card X.Φ) * ∏ σ, (hm (x σ)).det.re := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, pow_mul]

theorem adet_nonneg_adelic (a : FiniteAdelicGeneralLinear₂ K N) : 0 ≤ Setup.adet a :=
  finprod_nonneg fun _ => norm_nonneg _

theorem scaleFreeLength_nonneg (X : Setup K N) {z : X.Z} (hz : z.1 ∈ X.cone) (v : Fin N → K) : 0 ≤ X.scaleFreeLength z v := by
  unfold Setup.scaleFreeLength
  exact mul_nonneg (vector_length_nonneg X hz v)
    (Real.rpow_nonneg (mul_nonneg (detProduct_pos_of_mem_cone X hz).le (adet_nonneg_adelic _)) _)

theorem scaleFreeLength_le (X : Setup K N) {z z' : X.Z} (hz : z.2 = z'.2) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : z.1 ∈ X.cone) (h1 : ∀ σ, (hm (z'.1 σ) - (α : ℂ) • hm (z.1 σ)).PosSemidef)
    (h2 : ∀ σ, ((β : ℂ) • hm (z.1 σ) - hm (z'.1 σ)).PosSemidef) (v : Fin N → K) :
    X.scaleFreeLength z' v ≤ β / α * X.scaleFreeLength z v := by
  have hac : (0 : ℂ) < (α : ℂ) := by exact_mod_cast hα
  have hy : z'.1 ∈ X.cone := fun σ => posDef_of_le ((hx σ).smul hac) (h1 σ)
  unfold Setup.scaleFreeLength Setup.m
  rw [← hz]
  rcases Nat.eq_zero_or_pos (Fintype.card X.Φ) with h0 | h0
  · have e : ∀ x : X.H, X.columnLength x v = 0 := by
      intro x; unfold Setup.columnLength
      rw [Finset.univ_eq_empty_iff.2 (Fintype.card_eq_zero_iff.1 h0), Finset.sum_empty]
    rw [e, e]; simp
  have hN : 0 < N := X.pos
  set k : ℕ := N * Fintype.card X.Φ with hk
  have hk0 : k ≠ 0 := (Nat.mul_pos hN h0).ne'
  have he : (1 : ℝ) / (N * Fintype.card X.Φ) = (k : ℝ)⁻¹ := by rw [hk]; push_cast; ring
  rw [he]
  set A := Setup.adet z.2.out
  have hA : 0 ≤ A := adet_nonneg_adelic _
  have hm1 : X.detProduct₂ z'.1 * A ≤ β ^ k * (X.detProduct₂ z.1 * A) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (detProduct_le_of_posSemidef_sub X hβ hy h2) hA
  have hm0 : 0 ≤ X.detProduct₂ z'.1 * A := mul_nonneg (detProduct_pos_of_mem_cone X hy).le hA
  have hmx : 0 ≤ X.detProduct₂ z.1 * A := mul_nonneg (detProduct_pos_of_mem_cone X hx).le hA
  have hr : (X.detProduct₂ z'.1 * A) ^ (k : ℝ)⁻¹ ≤ β * (X.detProduct₂ z.1 * A) ^ (k : ℝ)⁻¹ := by
    calc (X.detProduct₂ z'.1 * A) ^ (k : ℝ)⁻¹ ≤ (β ^ k * (X.detProduct₂ z.1 * A)) ^ (k : ℝ)⁻¹ :=
          Real.rpow_le_rpow hm0 hm1 (by positivity)
      _ = β * (X.detProduct₂ z.1 * A) ^ (k : ℝ)⁻¹ := by
          rw [Real.mul_rpow (by positivity) hmx, Real.pow_rpow_inv_natCast hβ.le hk0]
  have hv := vector_length_le_of_posSemidef X hα hx h1 v
  have hv0 := vector_length_nonneg X hy v
  have hvx := vector_length_nonneg X hx v
  have hp0 : 0 ≤ (X.detProduct₂ z'.1 * A) ^ (k : ℝ)⁻¹ := Real.rpow_nonneg hm0 _
  calc X.columnLength z'.1 v * (X.detProduct₂ z'.1 * A) ^ (k : ℝ)⁻¹
      ≤ (α⁻¹ * X.columnLength z.1 v) * (β * (X.detProduct₂ z.1 * A) ^ (k : ℝ)⁻¹) :=
        mul_le_mul hv hr hp0 (mul_nonneg (inv_nonneg.2 hα.le) hvx)
    _ = β / α * (X.columnLength z.1 v * (X.detProduct₂ z.1 * A) ^ (k : ℝ)⁻¹) := by ring

end ArtinGaloisProofs.FineTriangulationFan
