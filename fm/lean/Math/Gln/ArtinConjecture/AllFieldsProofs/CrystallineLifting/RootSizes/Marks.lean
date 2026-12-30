import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FrobeniusRootSize
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem frobeniusMatrix_det_ne_zero {n : ℕ} {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} {f : ℕ}
    {A : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) : A.det ≠ 0 := by
  obtain ⟨W, -, hW⟩ := h
  haveI : Nontrivial (EichlerShimuraIwahori.BQ p) := PadicHodge.V.nontrivial_tens.1
  intro h0
  set g : EichlerShimuraIwahori.BQ p →+* EichlerShimuraIwahori.BQ p := (PadicHodge.coeffTensorMap (PadicHodge.Qp p) (PadicHodge.φB (p := p)) : EichlerShimuraIwahori.BQ p →+* EichlerShimuraIwahori.BQ p) ^ f with hg
  have hd := congrArg Matrix.det hW
  rw [Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero, mul_zero] at hd
  have e : W.val.map (PadicHodge.coeffTensorMap (PadicHodge.Qp p) (PadicHodge.φB (p := p)))^[f] = g.mapMatrix W.val := by
    ext i j
    simp [hg, RingHom.coe_pow]
  rw [e, ← RingHom.map_det] at hd
  exact not_isUnit_zero (hd ▸ ((W.isUnit.map Matrix.detMonoidHom).map g))

theorem roots_ne {𝒦 : PField p} {n : ℕ} {V : 𝒦.fixingSubgroup → Mat n (PadicAlgCl p)}
    {α : Fin (n + 1) → PadicAlgCl p} (h : Roots 𝒦 V α) (i : Fin (n + 1)) : α i ≠ 0 := by
  obtain ⟨A, hA, hc⟩ := h
  intro h0
  apply frobeniusMatrix_det_ne_zero hA
  rw [Matrix.det_eq_sign_charpoly_coeff, hc, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod,
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]), mul_zero]

theorem p_ne : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem norm_p : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [show (p : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) p by simp, norm_algebraMap', Padic.norm_p]

theorem h_zero (C : Const p) : C.h 0 = C.h (Fin.last _) + ((2 * C.b * C.κ : ℕ) : ℤ) := by
  simp only [Const.h, Fin.val_zero, Fin.val_last]
  push_cast
  ring

theorem size_eq (C : Const p) (𝒦 : PField p) (w : ℕ) (z : Fin C.N → PadicAlgCl p) (a : PadicAlgCl p)
    (hz : z (Fin.last _) = a * (p : PadicAlgCl p) ^ ((resDeg 𝒦 : ℤ) * (C.h (Fin.last _) + ((w / 2 : ℕ) : ℤ)))) :
    size C 𝒦 z = rsize C 𝒦 w a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [size, rsize, hz, norm_mul, norm_zpow, norm_p, inv_zpow', div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
    ← zpow_natCast (p : ℝ) (resDeg 𝒦 * (2 * C.b * C.κ)), ← zpow_neg, ← zpow_add₀ hp, ← zpow_neg, h_zero C]
  congr 2
  push_cast
  ring

end ArtinAllFieldsProofs.FrobeniusRootSize
