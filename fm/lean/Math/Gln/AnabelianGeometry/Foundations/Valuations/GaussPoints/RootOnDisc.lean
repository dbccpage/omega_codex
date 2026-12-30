import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.PeriodModule
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.Existence
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.Derivation
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.GaussPointRootOnDisc
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HR

variable {l n : ℕ} [hl : Fact l.Prime] {F : Type} [Field F] {a : Fin n → Option F}

theorem chain_pow {M : Type} [Field M] (w : ℕ → M) (hs : ∀ m, w (m + 1) ^ l = w m) (m : ℕ) :
    w m ^ (l ^ m) = w 0 := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, hs, ih]

theorem gaussPoint_prod {M : Type} [Field M] [Algebra F M] (t : M) (D : Derivation F M M) (v : AbsoluteValue M ℝ)
    (hcl : ∀ y z, IsPolynomialLimitWithDerivative t D v y → IsPolynomialLimitWithDerivative t D v z → IsPolynomialLimitWithDerivative t D v (y + z) ∧ IsPolynomialLimitWithDerivative t D v (y * z))
    (h1 : IsPolynomialLimitWithDerivative t D v 1) {ι' : Type} (s : Finset ι') (f : ι' → M) (hf : ∀ i ∈ s, IsPolynomialLimitWithDerivative t D v (f i)) :
    IsPolynomialLimitWithDerivative t D v (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hcl _ _ (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).2

theorem gaussPoint_sum {M : Type} [Field M] [Algebra F M] (t : M) (D : Derivation F M M) (v : AbsoluteValue M ℝ)
    (hcl : ∀ y z, IsPolynomialLimitWithDerivative t D v y → IsPolynomialLimitWithDerivative t D v z → IsPolynomialLimitWithDerivative t D v (y + z) ∧ IsPolynomialLimitWithDerivative t D v (y * z))
    (h0 : IsPolynomialLimitWithDerivative t D v 0) {ι' : Type} (s : Finset ι') (f : ι' → M) (hf : ∀ i ∈ s, IsPolynomialLimitWithDerivative t D v (f i)) :
    IsPolynomialLimitWithDerivative t D v (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hcl _ _ (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).1

theorem gaussPoint_pow {M : Type} [Field M] [Algebra F M] (t : M) (D : Derivation F M M) (v : AbsoluteValue M ℝ)
    (hcl : ∀ y z, IsPolynomialLimitWithDerivative t D v y → IsPolynomialLimitWithDerivative t D v z → IsPolynomialLimitWithDerivative t D v (y + z) ∧ IsPolynomialLimitWithDerivative t D v (y * z))
    (h1 : IsPolynomialLimitWithDerivative t D v 1) (y : M) (hy : IsPolynomialLimitWithDerivative t D v y) (N : ℕ) : IsPolynomialLimitWithDerivative t D v (y ^ N) := by
  have := gaussPoint_prod t D v hcl h1 (Finset.range N) (fun _ => y) (fun _ _ => hy)
  simpa using this

theorem rpow_neg_sub_two_eq_inv_pow (m : ℕ) : (l : ℝ) ^ (-(m : ℝ) - 2) = ((l : ℝ) ^ (m + 2))⁻¹ := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl.out.pos
  rw [show -(m : ℝ) - 2 = -((m + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hl0.le, Real.rpow_natCast]

theorem radius_pos_of_gv {ι : F →+* ℂ_[l]} {M : Type} [Field M] [Algebra F M] {t : M} {b : F} {ρ : ℝ}
    {v : AbsoluteValue M ℝ} (h : IsIrrationalGaussNorm ι t b ρ v) : 0 < ρ := by
  obtain ⟨α, hα⟩ := h.2.1
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl.out.pos
  rw [hα]; exact Real.rpow_pos_of_pos hl0 _

theorem ay_root_on_disc (hSr : GaussNormFirstEstimate) [IsAlgClosed F] (ι : F →+* ℂ_[l]) (D : MarkedLineTower l a → MarkedLineTower l a) (hD : IsDerivationInT D)
    (ρ : ℝ) (v : AbsoluteValue (MarkedLineTower l a) ℝ) (pc pj uj : F) (δ' : ℝ) (m : ℕ)
    (hGv : IsIrrationalGaussNorm ι (tM l a) pc ρ v) (hρ : ρ ≤ δ' * (l : ℝ) ^ (-(m : ℝ) - 2)) (hδ : δ' ≤ ‖ι (pc - pj)‖)
    (hδ0 : 0 < δ') (hu : uj ≠ 0) (w : ℕ → MarkedLineTower l a) (h0 : w 0 = cM l a uj * (tM l a - cM l a pj))
    (hs : ∀ m, w (m + 1) ^ l = w m) : IsPolynomialLimitWithDerivative (tM l a) (GaussPointDerivation.toDer D hD) v (w m) := by
  obtain ⟨bj, hbj⟩ := IsAlgClosed.exists_pow_nat_eq (uj * (pc - pj)) (pow_pos hl.out.pos m)
  have hnpos : 0 < ‖ι (pc - pj)‖ := lt_of_lt_of_le hδ0 hδ
  have hpp : pc - pj ≠ 0 := fun h => by rw [h, map_zero, norm_zero] at hnpos; exact lt_irrefl _ hnpos
  have hbj0 : bj ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_pos hl.out.pos m).ne'] at hbj
    exact mul_ne_zero hu hpp hbj.symm
  obtain ⟨hcl, hroot⟩ := hSr l F (MarkedLineTower l a) ι (tM l a) pc inferInstance (Sd4L_Set_A.t_transc a) ρ v
    (GaussPointDerivation.toDer D hD) hGv (GaussPointDerivation.toDer_t D hD)
  set A : Polynomial F := Polynomial.C (pc - pj)⁻¹ * (Polynomial.X - Polynomial.C pj) with hA
  set w' := w m * (algebraMap F (MarkedLineTower l a) bj)⁻¹ with hw'
  have hbm : algebraMap F (MarkedLineTower l a) bj ≠ 0 := (map_ne_zero _).mpr hbj0
  have hppm : algebraMap F (MarkedLineTower l a) (pc - pj) ≠ 0 := (map_ne_zero _).mpr hpp
  have hum : algebraMap F (MarkedLineTower l a) uj ≠ 0 := (map_ne_zero _).mpr hu
  have e1 : w' ^ (l ^ m) = Polynomial.aeval (tM l a) A := by
    rw [hw', mul_pow, chain_pow w hs, h0, inv_pow, ← map_pow, hbj]
    simp only [hA, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_sub, Polynomial.aeval_X,
      ← Sd4L_Set_A.alg_eq, map_mul, map_inv₀]
    field_simp
  have e2 : w' ^ (l ^ m) - 1 = algebraMap F (MarkedLineTower l a) (pc - pj)⁻¹ * (tM l a - algebraMap F (MarkedLineTower l a) pc) := by
    rw [e1]
    simp only [hA, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_sub, Polynomial.aeval_X, map_inv₀]
    rw [map_sub] at hppm ⊢
    field_simp
    ring
  have hρ0 := radius_pos_of_gv hGv
  have hv : v (w' ^ (l ^ m) - 1) ≤ ((l : ℝ) ^ (m + 2))⁻¹ := by
    rw [e2, map_mul, (hGv.2.2 _).1, (hGv.2.2 pc).2, sub_self, map_zero, norm_zero, max_eq_left hρ0.le,
      map_inv₀, norm_inv, ← rpow_neg_sub_two_eq_inv_pow]
    calc ‖ι (pc - pj)‖⁻¹ * ρ ≤ δ'⁻¹ * (δ' * (l : ℝ) ^ (-(m : ℝ) - 2)) :=
          mul_le_mul (inv_anti₀ hδ0 hδ) hρ hρ0.le (inv_nonneg.mpr hδ0.le)
      _ = (l : ℝ) ^ (-(m : ℝ) - 2) := by field_simp
  have hay' := (hroot m w' A e1 hv).1
  have hwm : w m = Polynomial.aeval (tM l a) (Polynomial.C bj) * w' := by
    rw [Polynomial.aeval_C, hw']
    field_simp
  rw [hwm]
  exact (hcl _ _ (GaussPointDerivation.ay_aeval D hD v _) hay').2

end PadicSections.G.GaussPointRootOnDisc
