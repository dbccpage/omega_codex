import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlgebraLatticeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PolynomialLatticeBasis.GaussNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PolynomialLatticeBasis.GaussNormRational
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PolynomialLatticeBasis.DescentStep

open Polynomial Matrix

namespace AbsoluteGrothendieck

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

theorem exists_polynomial_basis_gaussNorm_det_eq_one {m : ℕ} (g : Matrix (Fin m) (Fin m) (RatFunc F)) (hg : g.det ≠ 0) :
    ∃ e : Matrix (Fin m) (Fin m) F[X], e.det ≠ 0 ∧
      (∀ i j, abGaussR ((g⁻¹ * e.map (algebraMap F[X] (RatFunc F))) i j) ≤ 1) ∧
      abGaussR (g⁻¹ * e.map (algebraMap F[X] (RatFunc F))).det = 1 := by
  classical
  set am := algebraMap F[X] (RatFunc F) with ham
  set q : F[X] := ∏ i, ∏ k, (g i k).denom with hq
  have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    Finset.prod_ne_zero_iff.2 fun k _ => RatFunc.denom_ne_zero _
  have hdvd : ∀ i k, (g i k).denom ∣ q := fun i k =>
    (Finset.dvd_prod_of_mem (fun k => (g i k).denom) (Finset.mem_univ k)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ k, (g i k).denom) (Finset.mem_univ i))
  obtain ⟨i0, hi0⟩ := exists_coeff_eq_gaussP q
  set c := q.coeff i0 with hcdef
  have hc : c ≠ 0 := by
    intro h
    rw [h, nnnorm_zero, eq_comm, gaussP_eq_zero_iff] at hi0
    exact hq0 hi0
  set s : RatFunc F := am (C c⁻¹ * q) with hs
  have hs1 : abGaussR s = 1 := by
    rw [hs, gaussR_algebraMap, gaussP_C_mul, ← hi0, nnnorm_inv,
      inv_mul_cancel₀ (nnnorm_ne_zero_iff.2 hc)]
  have hs0 : s ≠ 0 := by
    intro h; rw [h, gaussR_zero] at hs1; exact zero_ne_one hs1
  let e : Matrix (Fin m) (Fin m) F[X] := fun i k => C c⁻¹ * ((g i k).num * (hdvd i k).choose)
  have hmap : e.map am = s • g := by
    ext i k
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    have hr := (hdvd i k).choose_spec
    have hden : am (g i k).denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    have key : am q = am (g i k).denom * am (hdvd i k).choose := by rw [← map_mul, ← hr]
    show am (C c⁻¹ * ((g i k).num * (hdvd i k).choose)) = am (C c⁻¹ * q) * g i k
    conv_rhs => rw [← RatFunc.num_div_denom (g i k)]
    rw [← ham]
    rw [map_mul, map_mul, map_mul, key]
    field_simp
  have hinv : g⁻¹ * e.map am = s • (1 : Matrix (Fin m) (Fin m) (RatFunc F)) := by
    rw [hmap, Matrix.mul_smul, Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.2 hg)]
  have hpow : ∀ n : ℕ, abGaussR (s ^ n) = 1 := fun n => by
    induction n with
    | zero => rw [pow_zero, gaussR_one]
    | succ n ih => rw [pow_succ, gaussR_mul, ih, hs1, one_mul]
  refine ⟨e, ?_, ?_, ?_⟩
  · intro h0
    have h5 : am e.det = (e.map am).det := by rw [RingHom.map_det]; rfl
    rw [h0, map_zero, hmap, Matrix.det_smul] at h5
    exact (mul_ne_zero (pow_ne_zero _ hs0) hg) h5.symm
  · intro i k
    rw [hinv, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one, hs1]
    · rw [mul_zero, gaussR_zero]; exact zero_le_one
  · rw [hinv, Matrix.det_smul, Matrix.det_one, mul_one]
    exact hpow _

theorem exists_basis_gaussReducedDegree_det_eq_zero [CompleteSpace F] {m : ℕ} (g : Matrix (Fin m) (Fin m) (RatFunc F)) :
    ∀ (n : ℕ) (e : Matrix (Fin m) (Fin m) F[X]), gaussReducedDegree e.det = n → e.det ≠ 0 →
      (∀ i j, abGaussR ((g⁻¹ * e.map (algebraMap F[X] (RatFunc F))) i j) ≤ 1) →
      abGaussR (g⁻¹ * e.map (algebraMap F[X] (RatFunc F))).det = 1 →
      ∃ e' : Matrix (Fin m) (Fin m) F[X], e'.det ≠ 0 ∧
        (∀ i j, abGaussR ((g⁻¹ * e'.map (algebraMap F[X] (RatFunc F))) i j) ≤ 1) ∧
        abGaussR (g⁻¹ * e'.map (algebraMap F[X] (RatFunc F))).det = 1 ∧
        gaussReducedDegree e'.det = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro e hn he h1 h2
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact ⟨e, he, h1, h2, hn.trans h0⟩
    · obtain ⟨e', he', h1', h2', hlt⟩ := exists_reducedDegree_det_lt g e he h1 h2 (hn ▸ hpos)
      exact ih _ (hn ▸ hlt) e' rfl he' h1' h2'

end AbsoluteGrothendieck
