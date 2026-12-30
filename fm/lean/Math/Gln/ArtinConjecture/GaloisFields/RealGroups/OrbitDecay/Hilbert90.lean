import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.ReproducingFunction
set_option autoImplicit false
open Matrix Polynomial
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ComplexHilbertNinety

theorem exists_det {N : ℕ} (s : Matrix (Fin N) (Fin N) ℂ) (hs : s.det ≠ 0) :
    ∃ t : ℝ, ((1 + Complex.I * t) • (1 : Matrix (Fin N) (Fin N) ℂ) + (1 - Complex.I * t) • s).det ≠ 0 := by
  let p : ℂ[X] := (((1 + C Complex.I * X) • (1 : Matrix (Fin N) (Fin N) ℂ[X])) +
    (1 - C Complex.I * X) • s.map C).det
  have he : ∀ z : ℂ, p.eval z = ((1 + Complex.I * z) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      (1 - Complex.I * z) • s).det := fun z => by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.one_apply, apply_ite]
  have hp : p ≠ 0 := by
    intro h
    have h2 := he Complex.I
    rw [h, Complex.I_mul_I] at h2
    norm_num [Matrix.det_smul, hs] at h2
  by_contra hc
  push Not at hc
  refine hp (Polynomial.eq_zero_of_infinite_isRoot p ?_)
  refine Set.infinite_of_injective_forall_mem Complex.ofReal_injective fun t => ?_
  show p.eval (t : ℂ) = 0
  rw [he]; exact hc t

theorem exists_g {N : ℕ} (s : Matrix (Fin N) (Fin N) ℂ) (hs : s * s.map conj = 1) :
    ∃ g : Matrix (Fin N) (Fin N) ℂ, IsUnit g.det ∧ g⁻¹ * g.map conj = s := by
  obtain ⟨t, ht⟩ := exists_det s (Matrix.isUnit_det_of_right_inverse hs).ne_zero
  set c : ℂ := 1 + Complex.I * t with hcdef
  have hcc : conj c = 1 - Complex.I * t := by simp [hcdef]; ring
  rw [← hcc] at ht
  set b := c • (1 : Matrix (Fin N) (Fin N) ℂ) + conj c • s with hb
  have hbu : IsUnit b.det := isUnit_iff_ne_zero.2 ht
  have hbb : b.map conj = conj c • 1 + c • s.map conj := by
    ext i j; simp [hb, Matrix.one_apply, apply_ite]
  have hsb : s * b.map conj = b := by
    rw [hbb, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hs, Matrix.mul_one, hb, add_comm]
  refine ⟨b⁻¹, Matrix.isUnit_nonsing_inv_det b hbu, ?_⟩
  rw [Matrix.nonsing_inv_nonsing_inv _ hbu]
  have h1 : b.map conj * (b⁻¹).map conj = 1 := by
    have h0 := congrArg (fun m : Matrix (Fin N) (Fin N) ℂ => m.map conj) (Matrix.mul_nonsing_inv b hbu)
    simpa [Matrix.map_mul, Matrix.map_one] using h0
  nth_rewrite 1 [← hsb]
  rw [Matrix.mul_assoc, h1, Matrix.mul_one]

theorem rescale {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (hg : IsUnit g.det) :
    ∃ h : Matrix (Fin N) (Fin N) ℂ, IsUnit h.det ∧ ‖h.det‖ = 1 ∧ h⁻¹ * h.map conj = g⁻¹ * g.map conj := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨g, hg, by simp, rfl⟩
  have hd : 0 < ‖g.det‖ := norm_pos_iff.2 hg.ne_zero
  set r : ℝ := (‖g.det‖⁻¹) ^ ((N : ℝ)⁻¹) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (inv_pos.2 hd) _
  have hrN : r ^ N = ‖g.det‖⁻¹ := Real.rpow_inv_natCast_pow (inv_pos.2 hd).le hN.ne'
  have hn : ‖((r : ℂ) • g).det‖ = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, hrN, inv_mul_cancel₀ hd.ne']
  refine ⟨(r : ℂ) • g, isUnit_iff_ne_zero.2 fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn, hn, ?_⟩
  have hm : ((r : ℂ) • g).map conj = (r : ℂ) • g.map conj := by
    ext i j; simp
  have : Invertible (r : ℂ) := invertibleOfNonzero (Complex.ofReal_ne_zero.2 hr0.ne')
  rw [hm, Matrix.inv_smul g (r : ℂ) hg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, invOf_mul_self, one_smul]

end ArtinGaloisProofs.ComplexHilbertNinety

theorem ArtinGalois.EllipticWhittakerLocal.hilbertNinetyUnitDetClaim_holds : ArtinGalois.EllipticWhittakerLocal.HilbertNinetyUnitDetClaim := by
  intro N s hs
  obtain ⟨g, hg, rfl⟩ := ArtinGaloisProofs.ComplexHilbertNinety.exists_g s hs
  exact ArtinGaloisProofs.ComplexHilbertNinety.rescale g hg
