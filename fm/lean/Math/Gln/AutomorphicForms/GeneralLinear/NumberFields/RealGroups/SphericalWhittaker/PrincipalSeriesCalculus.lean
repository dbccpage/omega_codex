import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.ArchimedeanSphericalSigns
namespace Proj
variable {n : ℕ} {L : List CharacterEntry} {f f' : GL (Fin n) ℝ → ℂ}

theorem ext (hf : f ∈ NormalisedPrincipalSeries L) (hf' : f' ∈ NormalisedPrincipalSeries L) (h : ∀ o, IsUnitaryGL o → f o = f' o) : f = f' := funext fun g => by
  obtain ⟨C, hC⟩ := exists_bound_of_realGL g
  obtain ⟨y, t, x, hy, hu, rfl, -⟩ := (s_JacquetFunctionals_St_k2 ℝ n).2.2 g C hC
  rw [hf.2 y t x hy, hf'.2 y t x hy, h x hu]

theorem orthogonal_mul₂ {x y : GL (Fin n) ℝ} (hx : IsUnitaryGL x) (hy : IsUnitaryGL y) : IsUnitaryGL (x * y) := ((s_JacquetFunctionals_St_k2 ℝ n).2.1 x y hx hy).2.2
theorem orthogonal_inv {x : GL (Fin n) ℝ} (hx : IsUnitaryGL x) : IsUnitaryGL x⁻¹ := ((s_JacquetFunctionals_St_k2 ℝ n).2.1 x x hx hx).2.1
theorem inv_val {x : GL (Fin n) ℝ} (hx : IsUnitaryGL x) : x⁻¹.val = x.valᵀ := by
  rw [Matrix.coe_units_inv]; exact inv_eq_right_inv (by simpa [IsUnitaryGL] using hx)
theorem realDiagonalUnit_one : (dg 1 : GL (Fin n) ℝ) = 1 := Units.ext (by simp [dg])

theorem zero_mem (hf : f ∈ NormalisedPrincipalSeries L) : (0 : GL (Fin n) ℝ → ℂ) ∈ NormalisedPrincipalSeries L := by simpa using (s_JacquetFunctionals_St_k1d ℝ n L f f hf hf).1 (-1)
theorem smul_mem (hf : f ∈ NormalisedPrincipalSeries L) (c : ℂ) : c • f ∈ NormalisedPrincipalSeries L := by simpa using (s_JacquetFunctionals_St_k1d ℝ n L f 0 hf (zero_mem hf)).1 c
theorem right_mem (hf : f ∈ NormalisedPrincipalSeries L) (g) : (fun x => f (x * g)) ∈ NormalisedPrincipalSeries L := (s_JacquetFunctionals_St_k1d ℝ n L f f hf hf).2.2.2.2 g

theorem Sph.right {e} (h : Sph L e f) (g) {o} (ho : IsUnitaryGL o) : f (g * o) = ((o.val.det : ℝ) : ℂ) ^ e * f g :=
  congrFun (ext (right_mem h.1 o) (smul_mem h.1 (((o.val.det : ℝ) : ℂ) ^ e)) fun x hx => by
    simp [h.2 _ (orthogonal_mul₂ hx ho), h.2 x hx, mul_pow, mul_comm]) g

theorem entryDeriv_eq_lieDeriv_single (a b : Fin n) (f : GL (Fin n) ℝ → ℂ) : dH a b f = li (single a b 1) f := funext fun g => by
  simp [dH, elementaryLieDerivative, lie]

theorem hd (hf : Sm f) (X g) : HasDerivAt (fun t : ℝ => f (g * oneParameterExp X t)) (li X f g) 0 := by
  obtain ⟨Φ, H⟩ := rep_one hf
  exact (H.chain (curve1 g X)).differentiableAt.hasDerivAt

theorem at_one (hf : Sm f) {z : ℝ → GL (Fin n) ℝ} {X : Matrix _ _ ℝ} (h0 : z 0 = 1) (hz : ∀ a b, HasDerivAt (fun t => (z t).val a b) (X a b) 0) :
    HasDerivAt (fun t => f (z t)) (li X f 1) 0 := by
  obtain ⟨Φ, H⟩ := rep_one hf
  have := H.chain (z := z) (Y := uv X) (hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 (hz a))
  rwa [H.lieDeriv_eq_fderiv_of_rep, Units.val_one, one_mul, ← h0]

theorem lieDeriv_sum {ι} (s : Finset ι) (c : ι → ℂ) {F : ι → GL (Fin n) ℝ → ℂ} (hF : ∀ i, Sm (F i)) (X g) :
    li X (fun x => ∑ i ∈ s, c i * F i x) g = ∑ i ∈ s, c i * li X (F i) g :=
  (HasDerivAt.fun_sum fun i _ => (hd (hF i) X g).const_mul (c i)).deriv

theorem li_eq_sum_single (hf : Sm f) (X : Matrix _ _ ℝ) (g) : li X f g = ∑ p, ∑ q, (X p q : ℂ) * li (single p q 1) f g := by
  obtain ⟨Φ, H⟩ := rep_one hf
  simp only [H.lieDeriv_eq_fderiv_of_rep, ← Complex.real_smul, ← map_smul, ← map_sum]
  congr 1
  ext a b
  simp [mul_apply, single_apply, ite_and, mul_comm]

theorem upper (hf : f ∈ NormalisedPrincipalSeries L) {a b : Fin n} (h : a < b) : li (single a b 1) f 1 = 0 := by
  let z : ℝ → GL (Fin n) ℝ := fun t => ⟨transvection a b t, transvection a b (-t), by simp [transvection_mul_transvection_same _ _ h.ne],
    by simp [transvection_mul_transvection_same _ _ h.ne]⟩
  have hz := at_one hf.1 (z := z) (X := single a b 1) (Units.ext (by simp [z])) fun p q => by
    simpa [z, transvection, single_apply] using ((hasDerivAt_id' (0 : ℝ)).mul_const (single a b (1 : ℝ) p q)).const_add ((1 : Matrix _ _ ℝ) p q)
  have : ∀ t, f (z t) = f 1 := fun t => by
    have := hf.2 (z t) 1 1 fun p q hq => by
      have : ¬ (a = p ∧ b = q) := fun ⟨h1, h2⟩ => hq.not_gt (h1 ▸ h2 ▸ h)
      simp [z, transvection, one_apply, this]
    simpa [realDiagonalUnit_one, ArchimedeanWhittaker.ch, mp, md, cc] using this
  simp only [this] at hz
  exact hz.unique (hasDerivAt_const _ _)

theorem diag (hf : f ∈ NormalisedPrincipalSeries L) (a : Fin n) : li (single a a 1) f 1 = ((L.getD a 0).2 + (((n : ℂ) - 1) / 2 - a.val)) * f 1 := by
  let τ : ℝ → Fin n → ℝˣ := fun t i => if i = a then Units.mk0 _ (Real.exp_ne_zero t) else 1
  have hz := at_one hf.1 (z := fun t => dg (τ t)) (X := single a a 1) (by rw [← realDiagonalUnit_one]; congr 1; ext i; simp [τ]) fun p q => by
    by_cases h : p = q
    · subst h
      by_cases h : p = a
      · simpa [dg, τ, h] using Real.hasDerivAt_exp 0
      · simpa [dg, τ, h, Ne.symm h] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · have : ¬ (a = p ∧ a = q) := fun ⟨h1, h2⟩ => h (h1.symm.trans h2)
      simpa [dg, h, this] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have : ∀ t : ℝ, f (dg (τ t)) = exp (((L.getD a 0).2 + (((n : ℂ) - 1) / 2 - a.val)) * t) * f 1 := fun t => by
    have := hf.2 1 (τ t) 1 uni_one
    rw [one_mul, mul_one, Finset.prod_eq_single a (fun i _ hi => by simp [τ, hi, ArchimedeanWhittaker.ch, mp, md, cc]) (by simp)] at this
    rw [this, add_mul, Complex.exp_add]
    simp [τ, ArchimedeanWhittaker.ch, mp, md, cc, dd]
  simp only [this] at hz
  refine hz.unique ?_
  simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul ((L.getD a 0).2 + (((n : ℂ) - 1) / 2 - a.val))).cexp).mul_const (f 1)

theorem rot {K : Matrix (Fin n) (Fin n) ℝ} (h : Kᵀ = -K) (t : ℝ) : IsUnitaryGL (oneParameterExp K t) ∧ (oneParameterExp K t).val.det = 1 := by
  have hu : ∀ t, IsUnitaryGL (oneParameterExp K t) := fun t => by
    show NormedSpace.exp (t • K) * (NormedSpace.exp (t • K))ᵀ = 1
    rw [← Matrix.exp_transpose, transpose_smul, h, smul_neg, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • K)).neg_right]
    simp
  refine ⟨hu t, ?_⟩
  have : (oneParameterExp K t).val = (oneParameterExp K (t / 2)).val * (oneParameterExp K (t / 2)).val := by
    show NormedSpace.exp (t • K) = NormedSpace.exp ((t / 2) • K) * NormedSpace.exp ((t / 2) • K)
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]
  rw [this, det_mul]
  rcases det_eq_one_or_neg_one_of_orthogonal (hu (t / 2)) with h | h <;> simp [h]

theorem exists_sph {e} (h : Parity n L e) : ∃ s, Sph (n := n) L e s := by
  let w : Fin n → ℂ := fun i => e - (((n : ℂ) - 1) / 2 - i.val) - (L.getD i 0).2
  have l := fun L z z' => jacquetFunctionals_lst_holds n L z z' 0 0
  have hd : (fun g : GL (Fin n) ℝ => ((g.val.det : ℝ) : ℂ) ^ e) ∈ NormalisedPrincipalSeries (auxiliaryItem₄ L w) := by
    refine ⟨fun g => ⟨fun x => ((g.val.det * (of x).det : ℝ) : ℂ) ^ e, ContDiff.contDiffOn ?_, fun h => by simp; rfl⟩, fun y t g hy => ?_⟩
    · refine (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ?_)).pow e
      simp only [det_apply', of_apply]
      fun_prop
    · have : y.val.det = 1 := by
        rw [det_of_isUpperTriangular fun a b hb => (hy a b (le_of_lt hb)).trans (ite_eq_right (ne_of_gt hb))]
        exact Finset.prod_eq_one fun a _ => by simpa using hy a a le_rfl
      simp only [Units.val_mul, det_mul, this, one_mul, dg, det_diagonal, Complex.ofReal_mul, mul_pow, Complex.ofReal_prod, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have h0 : (0 : ℝ) < |(t i).val| := abs_pos.2 (t i).ne_zero
      have h1 : (((t i).val : ℂ) / (|(t i).val| : ℝ)) ^ (2 : ℤ) = 1 := by
        norm_cast; rw [div_pow, sq_abs, div_self (pow_ne_zero 2 (t i).ne_zero)]
      have h2 : ((t i).val : ℂ) / (|(t i).val| : ℝ) ≠ 0 := fun h => by simp [h] at h1
      simp only [(l L w w).2.1 i, ArchimedeanWhittaker.ch, mp, md, cc, dd, Module.finrank_self, pow_one, Real.norm_eq_abs, RCLike.re_to_real, RCLike.im_to_real,
        Complex.ofReal_zero, zero_mul, add_zero, w]
      rw [mul_assoc, ← Complex.exp_add, ← add_mul, show ∀ a b c : ℂ, a + (b - c - a) + c = b from fun _ _ _ => by ring, Complex.exp_nat_mul, ← Complex.ofReal_exp,
        Real.exp_log h0, ← Int.emod_add_mul_ediv (L.getD i 0).1 2, h i i.2, zpow_add₀ h2, _root_.zpow_mul, h1, _root_.one_zpow, mul_one, zpow_natCast, ← mul_pow,
        div_mul_cancel₀ _ (by exact_mod_cast h0.ne')]
  obtain ⟨F, -, -, hF, hv⟩ := s_JacquetFunctionals_St_flat ℝ n _ (-w) _ hd
  refine ⟨F 1, ?_, fun o ho => by simpa [realDiagonalUnit_one, mp, md] using hv 1 1 1 o uni_one ho⟩
  have := hF 1
  rwa [(l L _ _).1, (l L w w).2.2.2.2.2.2 ℝ _ fun i hi => by simpa using (l L (w + (1 : ℂ) • -w) w).2.1 ⟨i, hi⟩] at this

end Proj
end GeneralLinearForms.Least
