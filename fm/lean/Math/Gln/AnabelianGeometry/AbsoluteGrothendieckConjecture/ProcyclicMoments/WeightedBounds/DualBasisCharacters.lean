import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.DualBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RootsOfUnityNorms.ProductLowerBound

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.W
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem Nn_eval (ζ : ℂ_[p]) (j u : ℕ) :
    (CyclotomicNewtonPolynomial p ζ j).eval (ζ ^ u - 1) = ∏ a ∈ Finset.range j, (ζ ^ u - ζ ^ a) := by
  unfold CyclotomicNewtonPolynomial
  rw [eval_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [eval_sub, eval_X, eval_C]; ring

theorem Nn_eval_zero (ζ : ℂ_[p]) {j u : ℕ} (h : u < j) : (CyclotomicNewtonPolynomial p ζ j).eval (ζ ^ u - 1) = 0 := by
  rw [Nn_eval]; exact Finset.prod_eq_zero (Finset.mem_range.2 h) (sub_self _)

theorem w_ne_zero {e : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ e)) {j : ℕ} (hj : j < p ^ e) :
    (CyclotomicNewtonPolynomial p ζ j).eval (ζ ^ j - 1) ≠ 0 := by
  rw [Nn_eval, Finset.prod_ne_zero_iff]
  intro a ha
  rw [Finset.mem_range] at ha
  rw [sub_ne_zero]
  intro h
  have := hζ.pow_inj hj (ha.trans hj) h
  omega

theorem root_norm {e : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ e)) (a : ℕ) : ‖ζ ^ a‖ = 1 := by
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h1 : ‖ζ‖ ^ (p ^ e) = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
  rw [norm_pow, (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq).1 h1, one_pow]

theorem w_norm {e : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ e)) (he : 2 ≤ e) {j : ℕ}
    (hj : j < p ^ e) :
    P p (j * rho p e + ((e : ℝ) - 1) * j / (p : ℝ) ^ e) ≤ ‖(CyclotomicNewtonPolynomial p ζ j).eval (ζ ^ j - 1)‖ := by
  have h2 := (AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms.rootOfUnityProductNormBound_holds (p := p)) e ζ hζ he j hj
  have e1 : ‖(CyclotomicNewtonPolynomial p ζ j).eval (ζ ^ j - 1)‖ = ‖∏ a ∈ Finset.Icc 1 j, (ζ ^ a - 1)‖ := by
    rw [Nn_eval, norm_prod, norm_prod]
    have hfac : ∀ a ∈ Finset.range j, ‖ζ ^ j - ζ ^ a‖ = ‖ζ ^ (j - a) - 1‖ := by
      intro a ha
      rw [Finset.mem_range] at ha
      have : ζ ^ j - ζ ^ a = ζ ^ a * (ζ ^ (j - a) - 1) := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' ha.le]
      rw [this, norm_mul, root_norm p hζ, one_mul]
    rw [Finset.prod_congr rfl hfac]
    have himg : Finset.Icc 1 j = (Finset.range j).image (fun a => j - a) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hd; exact ⟨j - d, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [himg, Finset.prod_image]
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    simp only at hab
    omega
  rw [e1]
  refine le_trans (le_of_eq ?_) h2
  unfold P rho; congr 1; ring

theorem ap_zero (e : ℕ) : ap p e 0 = 0 := by unfold ap; rw [map_zero, ZMod.val_zero]

theorem ap_add (e : ℕ) (x y : ℤ_[p]) : ap p e (x + y) = (ap p e x + ap p e y) % p ^ e := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold ap; rw [map_add, ZMod.val_add]

theorem chr_add {e : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ e)) (u : ℕ) (x y : ℤ_[p]) :
    chr p e ζ u (x + y) = chr p e ζ u x * chr p e ζ u y := by
  unfold chr
  rw [← pow_add, ap_add]
  have hmod : ∀ n : ℕ, ζ ^ n = ζ ^ (n % p ^ e) := fun n => by
    rw [hζ.eq_orderOf, pow_mod_orderOf]
  have hm : u * ((ap p e x + ap p e y) % p ^ e) % p ^ e = (u * ap p e x + u * ap p e y) % p ^ e := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_add]
  rw [hmod (u * ((ap p e x + ap p e y) % p ^ e)), hm, ← hmod]

theorem chr_del (e : ℕ) (ζ : ℂ_[p]) (u : ℕ) (x : ℤ_[p]) :
    chr p e ζ u x = ∑ b ∈ Finset.range (p ^ e), ζ ^ (u * b) * del p e b x := by
  rw [Finset.sum_eq_single (ap p e x)]
  · simp [chr, del]
  · intro b _ hb; simp [del, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_range.2 (ap_lt p e x)) h

theorem SB_chr_of_FT {ι : Type} [Fintype ι] (μ : Dist p (Lat p ι)) {e : ℕ} {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ (p ^ e)) (hFT : FT p μ 1) :
    TensorWeightedMassBound p μ (chr p e ζ) (fun _ => 1) (p ^ e) 1 := by
  intro K _ f hf
  rw [Finset.prod_const_one, mul_one]
  refine hFT f ?_ ?_
  · rw [hf]; unfold tens
    exact Finset.prod_eq_one fun l _ => by simp [chr, ap_zero]
  · intro x y
    rw [hf, hf, hf]; unfold tens
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => by rw [Pi.add_apply, chr_add p hζ]

theorem chr_eq_sum_pow_mul_bet (e : ℕ) (ζ : ℂ_[p]) (u : ℕ) (x : ℤ_[p]) :
    chr p e ζ u x = ∑ k ∈ Finset.range (p ^ e), (ζ ^ u - 1) ^ k * levelBinomialFunction p e k x := by
  have ha := ap_lt p e x
  unfold chr levelBinomialFunction
  rw [pow_mul]
  conv_lhs => rw [show ζ ^ u = (ζ ^ u - 1) + 1 by ring, add_pow]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (show ap p e x + 1 ≤ p ^ e by omega))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one]
  · intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

theorem chr_gam (e : ℕ) (ζ : ℂ_[p]) (u : ℕ) (x : ℤ_[p]) :
    chr p e ζ u x = ∑ j ∈ Finset.range (p ^ e), (CyclotomicNewtonPolynomial p ζ j).eval (ζ ^ u - 1) * gam p e ζ j x := by
  rw [chr_eq_sum_pow_mul_bet]
  have h1 : ∀ k ∈ Finset.range (p ^ e), (ζ ^ u - 1) ^ k * levelBinomialFunction p e k x =
      (ζ ^ u - 1) ^ k * ∑ j ∈ Finset.range (p ^ e), BinomialToDualMatrix p e ζ k j * gam p e ζ j x :=
    fun k hk => by rw [levelBinomialFunction_eq_sum_binomialToDualMatrix p e ζ k (Finset.mem_range.1 hk) x]
  rw [Finset.sum_congr rfl h1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [eval_eq_sum_range' (show (CyclotomicNewtonPolynomial p ζ j).natDegree < p ^ e by rw [Nn_natDegree]; exact hj),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [BinomialToDualMatrix, dif_pos ⟨hk, hj⟩]
  show (ζ ^ u - 1) ^ k * ((CyclotomicNewtonPolynomial p ζ j).coeff k * gam p e ζ j x) =
    (CyclotomicNewtonPolynomial p ζ j).coeff k * (ζ ^ u - 1) ^ k * gam p e ζ j x
  ring

theorem gam_chr_bound {e : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ e)) (hval : GridValueNormBound p) :
    ∃ L : ℕ → ℕ → ℂ_[p],
      (∀ j < p ^ e, ∀ x, gam p e ζ j x = ∑ u ∈ Finset.range (p ^ e), L j u * chr p e ζ u x) ∧
      ∀ j < p ^ e, ∀ u < p ^ e, ‖L j u‖ * ‖(CyclotomicNewtonPolynomial p ζ j).eval (ζ ^ j - 1)‖ ≤ 1 := by
  let Vm : Matrix (Fin (p ^ e)) (Fin (p ^ e)) ℂ_[p] := fun u j => (CyclotomicNewtonPolynomial p ζ j).eval (ζ ^ (u : ℕ) - 1)
  let w : Fin (p ^ e) → ℂ_[p] := fun j => Vm j j
  have hw : ∀ j, w j ≠ 0 := fun j => w_ne_zero p hζ j.isLt
  let Mm : Matrix (Fin (p ^ e)) (Fin (p ^ e)) ℂ_[p] := fun u j => Vm u j / w j
  have hMt : (Mm.transpose).BlockTriangular id := by
    intro i j hji
    show Vm j i / w i = 0
    simp only [Vm]
    rw [Nn_eval_zero p ζ (show (j : ℕ) < i from hji), zero_div]
  have hMd : ∀ i, Mm.transpose i i = 1 := fun i => div_self (hw i)
  have hMb : ∀ i j, ‖Mm.transpose i j‖ * 1 ≤ 1 := by
    intro i j
    rw [mul_one]
    show ‖Vm j i / w i‖ ≤ 1
    rw [norm_div]
    by_cases hij : (i : ℕ) ≤ j
    · rw [div_le_one (norm_pos_iff.2 (hw i))]
      exact hval e ζ hζ i j hij j.isLt
    · push Not at hij
      simp only [Vm]
      rw [Nn_eval_zero p ζ hij, norm_zero, zero_div]
      exact zero_le_one
  have hT := unitriangularInverseBound_holds p (p ^ e) (Mm.transpose) (fun _ => 1) hMt hMd (fun _ => zero_le_one) hMb
  have hdetM : IsUnit Mm.det := by
    rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular hMt,
      Finset.prod_congr rfl (fun i _ => hMd i), Finset.prod_const_one]
    exact isUnit_one
  let Lm : Matrix (Fin (p ^ e)) (Fin (p ^ e)) ℂ_[p] := Matrix.diagonal (fun j => (w j)⁻¹) * Mm⁻¹
  have hV : Vm = Mm * Matrix.diagonal w := by
    ext u j
    rw [Matrix.mul_diagonal]
    show Vm u j = Vm u j / w j * w j
    rw [div_mul_cancel₀ _ (hw j)]
  have hLV : Lm * Vm = 1 := by
    rw [hV]
    show Matrix.diagonal (fun j => (w j)⁻¹) * Mm⁻¹ * (Mm * Matrix.diagonal w) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Mm⁻¹, Matrix.nonsing_inv_mul _ hdetM, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext j
    exact inv_mul_cancel₀ (hw j)
  refine ⟨fun j u => if h : j < p ^ e ∧ u < p ^ e then Lm ⟨j, h.1⟩ ⟨u, h.2⟩ else 0, ?_, ?_⟩
  · intro j hj x
    rw [Finset.sum_range]
    have h1 : ∀ u : Fin (p ^ e), (if h : j < p ^ e ∧ (u : ℕ) < p ^ e then Lm ⟨j, h.1⟩ ⟨u, h.2⟩ else 0)
        * chr p e ζ u x = ∑ j' : Fin (p ^ e), (Lm ⟨j, hj⟩ u * Vm u j') * gam p e ζ j' x := by
      intro u
      rw [dif_pos ⟨hj, u.isLt⟩, chr_gam p e ζ u x, Finset.sum_range, Finset.mul_sum]
      simp only [Fin.eta]
      refine Finset.sum_congr rfl fun j' _ => ?_
      simp only [Vm]; ring
    rw [Finset.sum_congr rfl (fun u _ => h1 u), Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have h2 : ∀ j' : Fin (p ^ e), ∑ u : Fin (p ^ e), Lm ⟨j, hj⟩ u * Vm u j' =
        (1 : Matrix (Fin (p ^ e)) (Fin (p ^ e)) ℂ_[p]) ⟨j, hj⟩ j' := by
      intro j'; rw [← Matrix.mul_apply, hLV]
    simp_rw [h2, Matrix.one_apply]
    simp
  · intro j hj u hu
    beta_reduce
    rw [dif_pos (show j < p ^ e ∧ u < p ^ e from ⟨hj, hu⟩)]
    show ‖(Matrix.diagonal (fun j => (w j)⁻¹) * Mm⁻¹) ⟨j, hj⟩ ⟨u, hu⟩‖ * ‖w ⟨j, hj⟩‖ ≤ 1
    rw [Matrix.diagonal_mul, norm_mul, norm_inv]
    have h1 : ‖Mm⁻¹ ⟨j, hj⟩ ⟨u, hu⟩‖ ≤ 1 := by
      have := hT ⟨u, hu⟩ ⟨j, hj⟩
      rw [mul_one, ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply] at this
      exact this
    have hwpos : 0 < ‖w ⟨j, hj⟩‖ := norm_pos_iff.2 (hw _)
    calc ‖w ⟨j, hj⟩‖⁻¹ * ‖Mm⁻¹ ⟨j, hj⟩ ⟨u, hu⟩‖ * ‖w ⟨j, hj⟩‖
        = ‖Mm⁻¹ ⟨j, hj⟩ ⟨u, hu⟩‖ * (‖w ⟨j, hj⟩‖⁻¹ * ‖w ⟨j, hj⟩‖) := by ring
      _ ≤ 1 := by rw [inv_mul_cancel₀ hwpos.ne', mul_one]; exact h1

theorem wd_of (hval : GridValueNormBound p) : Wd_Cut p := by
  intro ι _ μ e ζ he hζ hFT
  obtain ⟨L, hL, hLb⟩ := gam_chr_bound p hζ hval
  have hchr : ∀ K : ι → ℕ, (∀ l, K l < p ^ e) →
      ∃ f : LocallyConstant (Lat p ι) ℂ_[p], ∀ x, f x = tens p (chr p e ζ) K x :=
    tens_real p (chr p e ζ) (del p e) (fun u b => ζ ^ (u * b)) (p ^ e) (p ^ e)
      (fun u _ x => chr_del p e ζ u x) (fun K hK => del_real p e K hK)
  refine tensorPower_changeOfBasis_bound p ι μ (gam p e ζ) (chr p e ζ) L
    (fun j => P p (j * rho p e + ((e : ℝ) - 1) * j / (p : ℝ) ^ e)) (fun _ => 1) (p ^ e) (p ^ e) 1
    (fun j hj x => hL j hj x) ?_ (fun _ => zero_le_one) hchr (fun _ => (P_pos p _).le)
    zero_le_one (SB_chr_of_FT p μ hζ hFT)
  intro j hj u hu
  calc ‖L j u‖ * P p (j * rho p e + ((e : ℝ) - 1) * j / (p : ℝ) ^ e)
      ≤ ‖L j u‖ * ‖(CyclotomicNewtonPolynomial p ζ j).eval (ζ ^ j - 1)‖ :=
        mul_le_mul_of_nonneg_left (w_norm p hζ he hj) (norm_nonneg _)
    _ ≤ 1 := hLb j hj u hu

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.W
