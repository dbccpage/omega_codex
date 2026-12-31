import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers

open Matrix
open scoped Classical ComplexConjugate Kronecker

namespace GeneralLinearForms.LanglandsGroupStatements

section
variable {H : Type} [Group H] [TopologicalSpace H]

theorem ad_line (cut : Cut) (dec : Dec) {n : ℕ} (π : Param H n) (W : Matrix (Fin n) (Fin 1) ℂ) (w1 : Wᴴ * W = 1) (w2 : ∀ g, (π g).val * W = W)
    (w3 : ∀ X : Matrix (Fin n) (Fin 1) ℂ, (∀ g, (π g).val * X = X) → ∃ c : ℂ, X = c • W) :
    ∃ (r : ℕ) (e : Fin r → ℕ) (τ : ∀ i, Param H (e i)), (∀ g, (π g).val.trace = 1 + ∑ i, (τ i g).val.trace) ∧
      ∀ i, Schur (τ i) ∧ (fun g => (τ i g).val.trace) ≠ 1 ∧ ∀ z, π z = 1 → τ i z = 1 := by
  have w4 : ∀ g, Wᴴ * (π g).val = Wᴴ := fun g => by
    have := congrArg conjTranspose (w2 g⁻¹)
    rwa [map_inv, conjTranspose_mul, show ((π g)⁻¹).val = (π g).valᴴ from rfl, conjTranspose_conjTranspose] at this
  have p : IsStarProjection (W * Wᴴ) := ⟨by rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, w1, Matrix.one_mul],
    by rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]⟩
  have c : ∀ g, Commute (1 - W * Wᴴ) (π g).val := fun g => (Commute.one_left _).sub_left (by
    rw [Commute, SemiconjBy, Matrix.mul_assoc, w4, ← Matrix.mul_assoc, w2])
  obtain ⟨m, σ, V, v1, v2, v3⟩ := cut H n π _ p.one_sub c
  have v4 : ∀ g, (π g).val * V = V * (σ g).val := fun g => by
    rw [v3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, v2, (c g).eq, ← v2, Matrix.mul_assoc, Matrix.mul_assoc, v1, Matrix.mul_one]
  have v5 : Wᴴ * V = 0 := by
    calc Wᴴ * V = Wᴴ * (V * Vᴴ) * V := by rw [Matrix.mul_assoc, Matrix.mul_assoc, v1, Matrix.mul_one]
      _ = 0 := by rw [v2, Matrix.mul_sub, ← Matrix.mul_assoc, w1, Matrix.mul_one, Matrix.one_mul, sub_self, Matrix.zero_mul]
  obtain ⟨r, e, τ, t1, t2⟩ := dec H m σ
  refine ⟨r, e, τ, fun g => ?_, fun i => ?_⟩
  · rw [← t1, v3, trace_mul_comm _ V, ← Matrix.mul_assoc, v2, sub_mul, Matrix.mul_assoc, w4, trace_sub, trace_mul_comm W, w1]
    simp
  obtain ⟨s, U, u1, u2⟩ := t2 i
  have x1 : (V * U)ᴴ * (V * U) = 1 := by rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, v1, Matrix.one_mul, u1]
  have x2 : ∀ g, (π g).val * (V * U) = V * U * (τ i g).val := fun g => by
    rw [← Matrix.mul_assoc, v4, Matrix.mul_assoc, u2, Matrix.mul_assoc]
  have x3 : Wᴴ * (V * U) = 0 := by rw [← Matrix.mul_assoc, v5, Matrix.zero_mul]
  generalize V * U = X at x1 x2 x3
  refine ⟨s, fun h => ?_, fun z hz => Subtype.ext ?_⟩
  · clear s u1 u2 U
    generalize τ i = t at h x2
    generalize e i = k at *
    obtain rfl : k = 1 := by simpa using congrFun h 1
    obtain ⟨a, rfl⟩ := w3 X fun g => by
      have : (t g).val = 1 := by
        ext a b
        obtain rfl := Subsingleton.elim a 0
        obtain rfl := Subsingleton.elim b 0
        simpa [trace] using congrFun h g
      rw [x2, this, Matrix.mul_one]
    rw [Matrix.mul_smul, w1] at x3
    obtain rfl : a = 0 := by simpa using x3
    simp at x1
  · have := congrArg (Xᴴ * ·) (x2 z)
    simp only [hz, OneMemClass.coe_one, Matrix.one_mul, ← Matrix.mul_assoc, x1] at this
    exact this.symm

def adKron {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  (A ⊗ₖ A.map conj).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem adKron_one {d : ℕ} : adKron (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by simp [adKron]

theorem adKron_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : adKron (A * B) = adKron A * adKron B := by
  rw [adKron, adKron, adKron, submatrix_mul_equiv, Matrix.map_mul, mul_kronecker_mul]

theorem adKron_star {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : star (adKron A) = adKron (star A) := by
  ext a b; simp [adKron]

theorem adKron_trace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : (adKron A).trace = A.trace * conj A.trace := by
  have : (adKron A).trace = (A ⊗ₖ A.map conj).trace := Equiv.sum_comp finProdFinEquiv.symm fun x => (A ⊗ₖ A.map conj) x x
  rw [this, trace_kronecker]; simp [trace]

def adCol {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin (d * d)) (Fin 1) ℂ :=
  of fun a _ => X (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2

theorem adCol_bij {d : ℕ} : Function.Bijective (adCol (d := d)) := by
  refine ⟨fun X Y h => ?_, fun x => ⟨of fun i j => x (finProdFinEquiv (i, j)) 0, ?_⟩⟩
  · ext i j
    simpa only [adCol, of_apply, Equiv.symm_apply_apply] using congrFun (congrFun h (finProdFinEquiv (i, j))) 0
  · ext a b
    obtain rfl := Subsingleton.elim b 0
    simp only [adCol, of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

theorem adKron_col {d : ℕ} (A X : Matrix (Fin d) (Fin d) ℂ) : adKron A * adCol X = adCol (A * X * Aᴴ) := by
  ext a b
  simp only [adKron, adCol, mul_apply, of_apply, submatrix_apply]
  generalize finProdFinEquiv.symm a = y
  rw [Equiv.sum_comp finProdFinEquiv.symm fun x => (A ⊗ₖ A.map conj) y x * X x.1 x.2, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [kroneckerMap_apply]; ring

theorem adCol_one {d : ℕ} : (adCol (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ * adCol (1 : Matrix (Fin d) (Fin d) ℂ) = (d : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext a b
  obtain rfl := Subsingleton.elim a b
  simp only [adCol, mul_apply, of_apply, conjTranspose_apply]
  rw [Equiv.sum_comp finProdFinEquiv.symm fun x => star ((1 : Matrix (Fin d) (Fin d) ℂ) x.1 x.2) * (1 : Matrix (Fin d) (Fin d) ℂ) x.1 x.2, Fintype.sum_prod_type]
  simp [one_apply]

def adParam {d : ℕ} (ρ : Param H d) : Param H (d * d) where
  toFun g := ⟨adKron (ρ g).val, by rw [mem_unitaryGroup_iff', adKron_star, ← adKron_mul, (ρ g).2.1, adKron_one]⟩
  map_one' := Subtype.ext (by simp [adKron_one])
  map_mul' a b := Subtype.ext (by simp [adKron_mul])
  continuous_toFun := by
    have h := continuous_subtype_val.comp ρ.continuous
    refine Continuous.subtype_mk (continuous_matrix fun a b => ?_) _
    exact (h.matrix_elem _ _).mul (Complex.continuous_conj.comp (h.matrix_elem _ _))
end

theorem s_ad : St_ad := by
  intro cut dec H _ _ d ρ hs
  have u : ∀ g, (ρ g).val * (ρ g).valᴴ = 1 := fun g => (ρ g).2.2
  have u' : ∀ g, (ρ g).valᴴ * (ρ g).val = 1 := fun g => (ρ g).2.1
  have hd : ((√d : ℝ) : ℂ) ≠ 0 := by simpa using hs.1.ne'
  have hd2 : (d : ℂ) = (√d : ℝ) * (√d : ℝ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt d.cast_nonneg]; rfl
  obtain ⟨r, e, τ, t1, t2⟩ := ad_line cut dec (adParam ρ) (((√d : ℝ) : ℂ)⁻¹ • adCol 1) (by
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, adCol_one, smul_smul, smul_smul, hd2]
      simp [hd, mul_assoc])
    (fun g => by
      rw [Matrix.mul_smul, show (adParam ρ g).val = adKron (ρ g).val from rfl, adKron_col, mul_one, u])
    (fun X hX => by
      obtain ⟨M, rfl⟩ := adCol_bij.2 X
      obtain ⟨c, rfl⟩ := hs.2 M fun g => by
        have := congrArg (· * (ρ g).val) (adCol_bij.1 ((adKron_col _ _).symm.trans (hX g)))
        simp only [mul_assoc, u', mul_one] at this
        exact this.symm
      refine ⟨c * (√d : ℝ), ?_⟩
      rw [smul_smul, mul_inv_cancel_right₀ hd]; rfl)
  refine ⟨r, e, τ, fun g => (adKron_trace _).symm.trans (t1 g), fun i => ⟨(t2 i).1, (t2 i).2.1, fun z hz => (t2 i).2.2 z (Subtype.ext ?_)⟩⟩
  obtain ⟨c, hc⟩ := hs.2 (ρ z).val fun g => by
    have := congrArg (fun x => (ρ x).val) (hz g)
    simpa [commute_iff_eq] using this
  have h1 : c * conj c = 1 := by
    have := congrFun (congrFun (u z) ⟨0, hs.1⟩) ⟨0, hs.1⟩
    simpa [hc, mul_comm] using this
  change adKron _ = 1
  rw [hc, ← adKron_one]
  ext a b
  simp only [adKron, submatrix_apply, kroneckerMap_apply, map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [mul_mul_mul_comm, h1, one_mul]

end GeneralLinearForms.LanglandsGroupStatements
