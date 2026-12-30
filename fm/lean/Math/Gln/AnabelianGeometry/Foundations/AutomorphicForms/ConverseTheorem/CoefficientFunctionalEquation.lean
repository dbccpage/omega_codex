import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.InverseRootPolynomial
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
open Cv
variable {Om : Type} [Field Om]

theorem finsum_mem {Y : Type} [AddCommGroup Y] [Module Om Y] (U : Submodule Om Y) (f : ℕ → Y) (h : ∀ n, f n ∈ U) : ∑ᶠ n, f n ∈ U :=
  finsum_induction (· ∈ U) U.zero_mem (fun _ _ => U.add_mem) h

theorem algY [IsAlgClosed Om] {Y : Type} [AddCommGroup Y] [Module Om Y] (P M : ℕ → Module.End Om Y) (β : Module.End Om Y)
    (Bp Bm B B' Bw Bw' w : Multiset Om) (n₀ dx e : ℕ) (hd : dx ≠ 0) (a a' : ℤ)
    (c ε γ cw q r₁ r₂ : Om) (n d Q : Om[X]) (hc : c ≠ 0) (hε : ε ≠ 0) (hγ : γ ≠ 0) (hq : q ≠ 0) (hr : r₁ ≠ 0) (hr2 : r₂ = r₁ * q ^ dx) (hw : 0 ∉ w) (hn : n ≠ 0)
    (hβ : IsUnit β) (hM0 : M 0 = 1) (hcm : ∀ i j, P i * P j = P j * P i)
    (hP : ∀ n, n₀ ≤ n → ∑ i ∈ Finset.range (n + 1), EulerPolynomialCoeff Bp i • P (n - i) = 0)
    (hM : ∀ n, n₀ ≤ n → ∑ i ∈ Finset.range (n + 1), EulerPolynomialCoeff Bm i • M (n - i) = 0)
    (hco : ∀ b ∈ Bp, ∀ b' ∈ Bm, b * b' ≠ r₁ * r₂)
    (h1 : ∀ e : ℤ, ∑ᶠ n : ℕ, (EulerPolynomialCoeff B (e - n * dx) * (c / r₁) ^ n) • P n =
      ∑ᶠ n : ℕ, (γ * EulerPolynomialCoeff B' (a + dx - e - n * dx) / q ^ (a + dx - e - n * dx) * c * r₂ * (c * r₂)⁻¹ ^ n) • (β * M n))
    (h2 : ∀ T, T ≠ 0 → InverseLocalEulerFactorValue B T * d.eval (c * T ^ dx) = ε * T ^ a * n.eval (c * T ^ dx) * InverseLocalEulerFactorValue B' (q * T)⁻¹)
    (h3 : ∀ T, T ^ e * InverseLocalEulerFactorValue Bw T = Q.eval T * (w.map fun y => n.eval (y * T ^ dx)).prod)
    (h4 : ∀ T, T ≠ 0 → InverseLocalEulerFactorValue Bw T * (w.map fun y => d.eval (y * T ^ dx)).prod =
      cw * T ^ a' * (w.map fun y => n.eval (y * T ^ dx)).prod * InverseLocalEulerFactorValue Bw' (q * T)⁻¹) :
    (∀ n, β * M n = M n * β) ∧ ∀ (j : ℤ) (v : Y),
    ε ^ w.card • ∑ᶠ n : ℕ, EulerPolynomialCoeff Bw (j - n * dx) • OperatorProductCoeff (fun i => P i) (w.map (· / r₁)).toList n v =
      (cw * w.prod * (γ * r₂) ^ w.card * q⁻¹ ^ (a' + w.card * dx - j)) • (β ^ w.card)
        (∑ᶠ n : ℕ, EulerPolynomialCoeff Bw' (a' + w.card * dx - j - n * dx) • OperatorProductCoeff (fun i => M i) (w.map fun y => (y * r₁)⁻¹).toList n v) := by
  have hr2' : r₂ ≠ 0 := hr2 ▸ mul_ne_zero hr (pow_ne_zero _ hq)
  let Z : Subalgebra Om (Module.End Om Y) := Subalgebra.centralizer Om (Subalgebra.centralizer Om (Set.range P))
  have hPZ : ∀ i, P i ∈ Z := fun i x hx => (hx _ ⟨i, rfl⟩).symm
  have hZ : ∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x := fun x hx y hy =>
    hy x (by rintro _ ⟨i, rfl⟩; exact hx _ (by rintro _ ⟨j, rfl⟩; exact hcm _ _))
  have hBM : ∀ m, β * M m ∈ Z := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      have h5 := h1 (a + dx - m * dx)
      have h6 : ∑ᶠ n : ℕ, (EulerPolynomialCoeff B (a + dx - m * dx - n * dx) * (c / r₁) ^ n) • P n ∈ Z :=
        finsum_mem Z.toSubmodule _ fun n => Z.smul_mem (hPZ n) _
      rw [h5, finsum_eq_sum_of_support_subset (s := Finset.range (m + 1)), Finset.sum_range_succ] at h6
      · have h7 := Z.sub_mem h6 (Z.sum_mem (t := Finset.range m) fun n hn => Z.smul_mem (ih n (Finset.mem_range.mp hn))
          (γ * EulerPolynomialCoeff B' (a + dx - (a + dx - m * dx) - n * dx) / q ^ (a + dx - (a + dx - m * dx) - n * dx) * c * r₂ * (c * r₂)⁻¹ ^ n))
        rw [add_sub_cancel_left, show a + dx - (a + dx - m * dx) - m * dx = 0 by ring, Lc_zero] at h7
        have h8 := Z.smul_mem h7 (γ * 1 / q ^ (0 : ℤ) * c * r₂ * (c * r₂)⁻¹ ^ m)⁻¹
        rwa [smul_smul, inv_mul_cancel₀ (by simp [hγ, hc, hr2']), one_smul] at h8
      · intro n hn
        by_contra h
        apply hn
        have : (m : ℤ) * dx < n * dx := by
          apply mul_lt_mul_of_pos_right _ (by exact_mod_cast Nat.pos_of_ne_zero hd)
          simp only [Finset.coe_range, Set.mem_Iio] at h; omega
        simp only []
        rw [Lc_neg _ (by omega)]; simp
  have hβZ : β ∈ Z := by simpa [hM0] using hBM 0
  have hMZ : ∀ m, M m ∈ Z := fun m x hx => by
    apply hβ.mul_right_injective
    simp only []
    rw [← mul_assoc, ← hβZ x hx, mul_assoc, hBM m x hx, mul_assoc]
  refine ⟨fun n => hZ _ hβZ _ (hMZ n), fun j v => ?_⟩
  let _ : CommRing Z := { (inferInstance : Ring Z) with mul_comm := fun x y => Subtype.ext (hZ _ x.2 _ y.2) }
  have hf1 : ∀ e : ℤ, {n : ℕ | EulerPolynomialCoeff B (e - n * dx) * (c / r₁) ^ n ≠ 0}.Finite := fun e =>
    (Lc_fin B e dx hd).subset fun n hn h => hn (by simp [h])
  have hf2 : ∀ e : ℤ, {n : ℕ | γ * EulerPolynomialCoeff B' (a + dx - e - n * dx) / q ^ (a + dx - e - n * dx) * c * r₂ * (c * r₂)⁻¹ ^ n ≠ 0}.Finite := fun e =>
    (Lc_fin B' _ dx hd).subset fun n hn h => hn (by rw [h]; simp)
  have := algA (A := Z) (fun i => ⟨P i, hPZ i⟩) (fun i => ⟨M i, hMZ i⟩) ⟨β, hβZ⟩ Bp Bm B B' Bw Bw' w n₀ dx e hd a a' c ε γ cw q r₁ r₂ n d Q
    hc hε hq hr hr2 hw hn (fun n hn => Subtype.ext (by simpa using hP n hn)) (fun n hn => Subtype.ext (by simpa using hM n hn)) hco
    (fun e => Subtype.ext ((map_conv Z.val.toLinearMap _ (hf1 e) _).trans ((h1 e).trans (map_conv Z.val.toLinearMap _ (hf2 e) fun n => ⟨β, hβZ⟩ * ⟨M n, hMZ n⟩).symm))) h2 h3 h4 j
  let ev : Z →ₗ[Om] Y := (LinearMap.applyₗ v).comp Z.val.toLinearMap
  have h9 := congrArg ev this
  have hev : ∀ x y : Z, ev (x * y) = x.1 (ev y) := fun _ _ => rfl
  rw [map_smul, map_smul, hev, map_conv _ _ (Lc_fin _ _ _ hd), map_conv _ _ (Lc_fin _ _ _ hd)] at h9
  simp only [map_Pw_of_intertwining ev _ (fun i => P i) (fun i y => hev ⟨P i, hPZ i⟩ y), map_Pw_of_intertwining ev _ (fun i => M i) (fun i y => hev ⟨M i, hMZ i⟩ y)] at h9
  exact h9

theorem eulerProductValue_add (B B' : Multiset Om) (T : Om) : InverseLocalEulerFactorValue (B + B') T = InverseLocalEulerFactorValue B T * InverseLocalEulerFactorValue B' T := by simp [InverseLocalEulerFactorValue]

theorem roots_ex [IsAlgClosed Om] [CharZero Om] (Z : Multiset Om) (d : ℕ) (hd : d ≠ 0) (hZ : 0 ∉ Z) : ∃ R : Multiset Om, 0 ∉ R ∧
    (∀ T, InverseLocalEulerFactorValue R T = InverseLocalEulerFactorValue Z (T ^ d)) ∧ ∀ n, psm R n = if d ∣ n then d * psm Z (n / d) else 0 := by
  induction Z using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp [InverseLocalEulerFactorValue], by simp [psm]⟩
  | cons y Z ih =>
    simp only [Multiset.mem_cons, not_or] at hZ
    obtain ⟨R, h0, h1, h2⟩ := ih hZ.2
    have : NeZero (d : Om) := ⟨by exact_mod_cast hd⟩
    have : NeZero d := ⟨hd⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Om d
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq y (Nat.pos_of_ne_zero hd)
    have hb0 : b ≠ 0 := by rintro rfl; apply hZ.1; rw [← hb]; simp [hd]
    refine ⟨(Finset.range d).val.map (fun i => ζ ^ i * b) + R, ?_, fun T => ?_, fun n => ?_⟩
    · simp [h0, hb0, hζ.ne_zero hd]
    · rw [eulerProductValue_add, h1]
      have := congrArg (eval 1) (X_pow_sub_C_eq_prod hζ (Nat.pos_of_ne_zero hd) (α := b * T) rfl)
      simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, one_pow, mul_pow, hb] at this
      simp only [InverseLocalEulerFactorValue, Multiset.map_cons, Multiset.prod_cons, this, Multiset.map_map, Finset.prod, Function.comp, mul_assoc]
    · have h3 : psm ((Finset.range d).val.map fun i => ζ ^ i * b) n = (∑ i ∈ Finset.range d, (ζ ^ n) ^ i) * b ^ n := by
        simp only [psm, Multiset.map_map, Function.comp, Finset.sum_mul, mul_pow, ← pow_mul, mul_comm n]; rfl
      have h4 : psm (((Finset.range d).val.map fun i => ζ ^ i * b) + R) n = psm ((Finset.range d).val.map fun i => ζ ^ i * b) n + psm R n := by
        simp [psm]
      rw [h4, h3, h2]
      split_ifs with h
      · obtain ⟨m, rfl⟩ := h
        simp [pow_mul, hζ.pow_eq_one, hb, psm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd), mul_add]
      · have h5 : ζ ^ n ≠ 1 := fun h' => h ((hζ.pow_eq_one_iff_dvd n).mp h')
        rw [geom_sum_eq h5, ← pow_mul, mul_comm n, pow_mul, hζ.pow_eq_one]; simp

theorem Lp_hC [Infinite Om] (A : Multiset Om) : sp Om (InverseRootPolynomial 1 A) * PowerSeries.mk (FunctionFieldLFunctionRoots.hC A) = 1 := by
  have : PowerSeries.mk (FunctionFieldLFunctionRoots.hC A) = (A.map fun a => PowerSeries.mk fun n => a ^ n).prod := by ext; simp [FunctionFieldLFunctionRoots.hC]
  rw [this]; clear this
  induction A using Multiset.induction_on with
  | empty => simp [sp, InverseRootPolynomial]
  | cons a A ih =>
    have h := congrArg (PowerSeries.rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one Om)
    simp only [map_mul, map_sub, map_one, PowerSeries.rescale_X, PowerSeries.rescale_mk, Pi.one_apply, mul_one] at h
    simp only [sp, InverseRootPolynomial, Algebra.algebraMap_self, Polynomial.map_id, map_one, one_mul, comp_X, Multiset.map_cons, Multiset.prod_cons, coe_mul,
      coe_sub, coe_one, coe_C, coe_X] at ih ⊢
    linear_combination ((1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk fun n => a ^ n) * ih + h

theorem split_conv [Infinite Om] (B R A w : Multiset Om) (f g : Om → Om) (r : Om) (hr : r ≠ 0) (d : ℕ) (hd : d ≠ 0) (hg : ∀ y, g y = f y / r)
    (hR : ∀ T, InverseLocalEulerFactorValue R T = (w.map fun y => InverseLocalEulerFactorValue A (f y * T ^ d)).prod) (j : ℤ) :
    ∑ᶠ n : ℕ, EulerPolynomialCoeff (B + R) (j - n * d) • OperatorProductCoeff (fun i x => (r ^ i * FunctionFieldLFunctionRoots.hC A i) * x) (w.map g).toList n (1 : Om) = EulerPolynomialCoeff B j := by
  have h1 := zc_mul_prod_eq_smul_finsum (A := Om) 1 r⁻¹ (B + R) w f g (fun i => r ^ i * FunctionFieldLFunctionRoots.hC A i) d hd j one_ne_zero (fun y => by rw [hg]; ring)
  have h2 : PowerSeries.rescale (algebraMap Om Om r⁻¹) (PowerSeries.mk fun i => r ^ i * FunctionFieldLFunctionRoots.hC A i) = PowerSeries.mk (FunctionFieldLFunctionRoots.hC A) := by
    ext i; simp [hr]
  have h3 : InverseRootPolynomial 1 (B + R) = InverseRootPolynomial 1 B * (w.map fun y => (InverseRootPolynomial 1 A).comp (C (f y) * X ^ d)).prod :=
    Polynomial.funext fun T => by simp [Lp_eval, eulerProductValue_add, hR, eval_multiset_prod, eval_comp]
  have h4 : ∀ w : Multiset Om, sp Om (w.map fun y => (InverseRootPolynomial 1 A).comp (C (f y) * X ^ d)).prod *
      (w.map fun y => sg (f y) d hd (PowerSeries.mk (FunctionFieldLFunctionRoots.hC A))).prod = 1 := fun w => by
    induction w using Multiset.induction_on with
    | empty => simp [sp]
    | cons y w ih =>
      have := congrArg (sg (f y) d hd) (Lp_hC A)
      rw [map_mul, sp, sg_coe_eq_comp, map_one] at this
      simp only [sp, Algebra.algebraMap_self, Polynomial.map_id, Multiset.map_cons, Multiset.prod_cons, coe_mul, RingHom.id_apply] at this ih ⊢
      have h := congrArg₂ (· * ·) this ih
      linear_combination h
  have h5 : ∀ p q : Om[X], sp Om (p * q) = sp Om p * sp Om q := fun p q => by simp [sp]
  rw [h2, h3, h5, mul_assoc, h4, mul_one, zc_sp_Lp_eq_algebraMap] at h1
  simpa using h1.symm

theorem coeff_functional_equation_of_value [Infinite Om] (B B' : Multiset Om) (c q : Om) (a : ℤ) (h : ∀ T, T ≠ 0 → InverseLocalEulerFactorValue B T = c * T ^ a * InverseLocalEulerFactorValue B' (q * T)⁻¹) (j : ℤ) :
    EulerPolynomialCoeff B j = c * q⁻¹ ^ (a - j) * EulerPolynomialCoeff B' (a - j) := by
  have := le_main (Om := Om) (sp Om (InverseRootPolynomial 1 B)) (PowerSeries.C c * sp Om (InverseRootPolynomial q⁻¹ B')) (InverseRootPolynomial 1 B) 1 (C c * InverseRootPolynomial q⁻¹ B') 0 a (by simp)
    (by simp [sp]) (by simp [sp]) ((Set.finite_singleton 0).infinite_compl.mono fun T hT => ⟨hT, by
      simp [Lp_eval, h T hT, mul_comm q⁻¹]; ring⟩) j
  rw [zc_C_mul_eq_mul, zc_sp_Lp_eq_algebraMap, zc_sp_Lp_eq_algebraMap] at this
  simpa [mul_assoc] using this
end PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
