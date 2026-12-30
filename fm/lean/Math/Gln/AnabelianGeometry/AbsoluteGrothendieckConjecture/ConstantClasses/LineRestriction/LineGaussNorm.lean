import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LineRestriction.CoordinateNormBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LineRestriction.LineSubstitution

namespace AbsoluteGrothendieck.ConstantClassPlane.Line
open AbsoluteGrothendieck.L0 Matrix
noncomputable section
variable {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L] [CharZero L] {r : ℝ}

theorem conv_coe_tateAlgebra (hr : 0 < r) (x : TT L r) : Conv r (x : PowerSeries L) := by
  have h := (mem_TT _).1 x.2
  rwa [abs_of_pos hr] at h

theorem mem_tateAlgebra_of_convergent (hr : 0 < r) {f : PowerSeries L} (h : Conv r f) : f ∈ TT L r := by
  rw [mem_TT, abs_of_pos hr]; exact h

theorem multUltrametricNorm_lineGaussNorm (hr : 0 < r) : multUltrametricNorm (fun x : TT L r => g1 r (x : PowerSeries L)) := by
  have hmul : ∀ x y : TT L r, g1 r ((x * y : TT L r) : PowerSeries L) =
      g1 r (x : PowerSeries L) * g1 r (y : PowerSeries L) := fun x y => g1_mul hr (conv_coe_tateAlgebra hr x) (conv_coe_tateAlgebra hr y)
  have hpos : ∀ x : TT L r, x ≠ 0 → 0 < g1 r (x : PowerSeries L) := fun x hx => by
    obtain ⟨j, hj⟩ : ∃ j, PowerSeries.coeff j (x : PowerSeries L) ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hx (Subtype.ext (PowerSeries.ext fun j => by simpa using h0 j))
    exact lt_of_lt_of_le (mul_pos (norm_pos_iff.2 hj) (pow_pos hr j)) (g1_le hr (conv_coe_tateAlgebra hr x) j)
  refine ⟨fun x => Real.iSup_nonneg fun j => by positivity, hmul,
    fun x y => g1_add hr (conv_coe_tateAlgebra hr x) (conv_coe_tateAlgebra hr y), by simp [g1], ?_, hpos⟩
  have h1 := hmul 1 1
  rw [mul_one] at h1
  exact ((mul_eq_left₀ (hpos 1 one_ne_zero).ne').1 h1.symm)

theorem norm_coeff_rescale_neg_one (f : PowerSeries L) (j : ℕ) :
    ‖PowerSeries.coeff j (PowerSeries.rescale (-1 : L) f)‖ = ‖PowerSeries.coeff j f‖ := by
  simp [PowerSeries.coeff_rescale]

def tateNegVariable (hr : 0 < r) : TT L r →+* TT L r :=
  ((PowerSeries.rescale (-1 : L)).comp (TT L r).subtype).codRestrict (TT L r) fun x => mem_tateAlgebra_of_convergent hr (by
    have h := conv_coe_tateAlgebra hr x
    unfold Conv at h ⊢
    simpa only [RingHom.comp_apply, Subring.subtype_apply, norm_coeff_rescale_neg_one] using h)

theorem tateNegVariable_coe (hr : 0 < r) (x : TT L r) :
    (tateNegVariable hr x : PowerSeries L) = PowerSeries.rescale (-1 : L) (x : PowerSeries L) := rfl

theorem tateNegVariable_n (hr : 0 < r) (x : TT L r) : g1 r (tateNegVariable hr x : PowerSeries L) = g1 r (x : PowerSeries L) := by
  simp only [tateNegVariable_coe, g1, norm_coeff_rescale_neg_one]

def tateConstantCoeff (r : ℝ) : TT L r →+* L := (PowerSeries.constantCoeff (R := L)).comp (TT L r).subtype

theorem tateConstantCoeff_tateNegVariable (hr : 0 < r) (x : TT L r) : tateConstantCoeff r (tateNegVariable hr x) = tateConstantCoeff r x := by
  change PowerSeries.constantCoeff (PowerSeries.rescale (-1 : L) (x : PowerSeries L)) =
    PowerSeries.constantCoeff (x : PowerSeries L)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
  simp

theorem tateConstantCoeff_le (hr : 0 < r) (x : TT L r) : ‖tateConstantCoeff r x‖ ≤ g1 r (x : PowerSeries L) := by
  have h := g1_le hr (conv_coe_tateAlgebra hr x) 0
  rw [pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  exact h

theorem gram_inverse_map_mul_eq_one {Λ : Type} [CommRing Λ] {m : ℕ} (c : Λ →+* L) (σ : Λ →+* Λ) (hc : ∀ x, c (σ x) = c x)
    {G Gi g gi : Matrix (Fin m) (Fin m) Λ} (hG : G * Gi = 1) (hg : gi * g = 1) :
    G.map c * (Gi.map σ * gi * Giᵀ).map c * (G.map c)ᵀ * g.map c = 1 := by
  have h1 : G.map c * Gi.map c = 1 := by rw [← Matrix.map_mul, hG, Matrix.map_one _ c.map_zero c.map_one]
  have h2 : gi.map c * g.map c = 1 := by rw [← Matrix.map_mul, hg, Matrix.map_one _ c.map_zero c.map_one]
  have h3 : (Gi.map σ).map c = Gi.map c := by ext i j; simp [hc]
  have h4 : Giᵀ.map c * (G.map c)ᵀ = 1 := by
    rw [Matrix.transpose_map, ← Matrix.transpose_mul, h1, Matrix.transpose_one]
  rw [Matrix.map_mul, Matrix.map_mul, h3]
  calc _ = G.map c * Gi.map c * (gi.map c * (Giᵀ.map c * (G.map c)ᵀ) * g.map c) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, h4, Matrix.mul_one, h2, Matrix.mul_one]

end
end AbsoluteGrothendieck.ConstantClassPlane.Line
