import Gln.AbelianVarieties.ThetaFunctions.Computability.Primes
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.Defs
import Gln.AbelianVarieties.ThetaFunctions.ThetaSeries.QuasiPeriods

namespace TorusPolarisation.T

open CategoryTheory AlgebraicGeometry Matrix Five AnalyticThetaSeries.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : Fld} {e : Qb →+* ℂ} {B : AbVar M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ ThetaGeometricPoints.AdditiveValuedPoints B (e.comp (algebraMap M Qb))} {σ : RingAut ℂ}
section Alg
variable {W : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {T : W →ₗ[ℚ] W}

def symplecticComplementProj (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) {κ : Type} [Fintype κ] (e f : κ → W) (w : W) : W :=
  w - (∑ i, β w (f i) • e i - ∑ i, β w (e i) • f i)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {e f : κ → W} {s : Matrix κ κ ℤ}
end Alg

theorem det_ne_zero_and_sg_inv_mul {E : Matrix (Fin g) (Fin g) ℂ} (h : H.PosDef) {c : ℝ} (hc : 0 < c)
    (ff : ∀ i j, ((Nᴴ * H * N) i j).im = 0) (ee : ∀ i j, ((Eᴴ * H * E) i j).im = 0)
    (ef : ∀ i j, ((Nᴴ * H * E) i j).im = if i = j then c else 0) :
    N.det ≠ 0 ∧ InSiegelHalfSpace₂ (N⁻¹ * E) := by
  have real : ∀ {A : Matrix (Fin g) (Fin g) ℂ}, (∀ i j, (A i j).im = 0) → A.map star = A :=
    fun hA => Matrix.ext fun i j => Complex.conj_eq_iff_im.2 (hA i j)
  have cj : ∀ (A : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
      star (A *ᵥ z) = A.map star *ᵥ star z := fun A z => by
    ext i; simp [mulVec, dotProduct]
  have mm : ∀ A B : Matrix (Fin g) (Fin g) ℂ, (A * B).map star = A.map star * B.map star :=
    fun A B => by ext i j; simp [mul_apply]
  have ct : ∀ A : Matrix (Fin g) (Fin g) ℂ, Aᴴ = (A.map star)ᵀ := fun A => rfl
  have c0 : (2 * Complex.I * c : ℂ) ≠ 0 := by simp [hc.ne']
  have dM : Nᴴ * H * E - (Nᴴ * H * E).map star = (2 * Complex.I * c : ℂ) • 1 := by
    ext i j
    have := ef i j
    rw [Matrix.sub_apply, map_apply, Complex.star_def, Complex.sub_conj, this, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
    ring
  have inj : ∀ z, N *ᵥ z = 0 → z = 0 := fun z hz => by
    have h1 : (Nᴴ * H * N) *ᵥ star z = 0 := by
      rw [← real ff, ← cj, ← mulVec_mulVec, hz, mulVec_zero, star_zero]
    have h2 : N *ᵥ star z = 0 := by
      by_contra hn
      have := h.dotProduct_mulVec_pos hn
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h1] at this
      simp at this
    have h3 : ∀ y, N *ᵥ y = 0 → (Nᴴ * H * E)ᴴ *ᵥ y = 0 := fun y hy => by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← mulVec_mulVec,
        ← mulVec_mulVec, hy, mulVec_zero, mulVec_zero]
    have h4 := congrArg star (h3 _ h2)
    rw [cj, star_star, star_zero] at h4
    have h5 : (Nᴴ * H * E)ᴴ.map star = (Nᴴ * H * E)ᵀ := Matrix.ext fun _ _ => star_star _
    have h6 := congrArg (fun A => Aᵀ *ᵥ z) dM
    simp only [transpose_sub, sub_mulVec] at h6
    rw [← h5, h4, ← ct, h3 z hz, transpose_smul, transpose_one, smul_mulVec, one_mulVec,
      sub_zero] at h6
    exact (smul_eq_zero.1 h6.symm).resolve_left c0
  have inj' : Function.Injective N.mulVec :=
    (injective_iff_map_eq_zero N.mulVecLin).2 inj
  have d0 : N.det ≠ 0 := fun h0 => by
    obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0
    exact v0 (inj v hv)
  have hG := h.conjTranspose_mul_mul_same inj'
  obtain ⟨Ω, rfl⟩ : ∃ Ω, E = N * Ω := ⟨N⁻¹ * E, by rw [mul_nonsing_inv_cancel_left _ _ d0.isUnit]⟩
  rw [nonsing_inv_mul_cancel_left _ _ d0.isUnit]
  refine ⟨d0, ?_⟩
  have e1 : Nᴴ * H * (N * Ω) = Nᴴ * H * N * Ω := by simp only [Matrix.mul_assoc]
  have e2 : (N * Ω)ᴴ * H * (N * Ω) = Ωᴴ * (Nᴴ * H * N * Ω) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e1] at dM
  rw [e2] at ee
  have gr := real ff
  generalize Nᴴ * H * N = G at *
  have gs : Gᵀ = G := by rw [← gr, ← ct, hG.1.eq, gr]
  rw [mm, gr] at dM
  have k1 : G * Ω.map star = G * Ω - (2 * Complex.I * c : ℂ) • 1 := by rw [← dM]; abel
  have k2 : Ωᴴ * G = Ωᵀ * G - (2 * Complex.I * c : ℂ) • 1 := by
    have := congrArg transpose k1
    rwa [transpose_mul, transpose_sub, transpose_mul, gs, transpose_smul, transpose_one] at this
  have k3 := real ee
  have k4 : Ωᴴ.map star = Ωᵀ := by ext; simp
  rw [mm, mm, gr, k4, k1, ← Matrix.mul_assoc Ωᴴ, k2, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc, sub_right_inj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul] at k3
  have sy : Ωᵀ = Ω := smul_right_injective _ c0 k3
  refine ⟨sy, ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin g) (Fin g) ℂ, Y = (Ω.map Complex.im).map (↑) := ⟨_, rfl⟩
  have y1 : Ω - Ω.map star = (2 * Complex.I : ℂ) • Y := by
    ext i j
    rw [Matrix.sub_apply, map_apply, Complex.star_def, Complex.sub_conj, hY]
    simp
    ring
  have y2 : G * Y = (c : ℂ) • 1 := by
    rw [← Matrix.mul_sub, y1, Matrix.mul_smul, mul_smul _ (c : ℂ)] at dM
    exact smul_right_injective _ (by simp) dM
  have y3 : Y = (c : ℂ) • G⁻¹ := by
    have := congrArg (G⁻¹ * ·) y2
    simpa only [nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hG.isUnit),
      Matrix.mul_smul, Matrix.mul_one] using this
  have y4 : Y.PosDef := y3 ▸ hG.inv.smul (by exact_mod_cast hc)
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simpa using congrArg Complex.im (congrFun (congrFun sy i) j)
  · have := y4.dotProduct_mulVec_pos (x := cx x) fun h0 => hx (funext fun i => by
      simpa [cx] using congrFun h0 i)
    have e : star (cx x) ⬝ᵥ Y *ᵥ cx x = ((star x ⬝ᵥ Ω.map Complex.im *ᵥ x : ℝ) : ℂ) := by
      simp [hY, cx, dotProduct, mulVec]
    rw [e] at this
    exact_mod_cast this

theorem per_injective_of_siegel (h : InSiegelHalfSpace₂ Ω) {a b : V (Fin g)} (e : per Ω a = per Ω b) : a = b := by
  obtain ⟨P, hP⟩ := h.exists_equiv
  exact P.injective (by rwa [hP])

end TorusPolarisation.T
