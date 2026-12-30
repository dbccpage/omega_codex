import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitMean.FiniteQuadrature
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace SymplecticTransfer.fvMeas
open MeasureTheory Matrix Filter ArtinGalois.EllipticWhittakerLocal
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.SplitMeanExchange

variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n r : ℕ}

theorem p_pos : (0 : ℝ) < ‖(D.ϖ : x.K)‖ := norm_pos_iff.2 D.ϖ.ne_zero

theorem p_lt_one : ‖(D.ϖ : x.K)‖ < 1 := by
  have h := D.unif
  have : Valued.v (D.ϖ : x.K) < 1 := by rw [h]; rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  exact Valued.toNormedField.norm_lt_one_iff.2 this

theorem q_ge : (1 : ℝ) ≤ x.q := by
  have : 1 < x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v
  exact_mod_cast this.le

def dd (μ : Fin r → ℤ) : ℝ := ∏ i, ‖(D.ϖ : x.K)‖ ^ μ i

theorem exponentWeight_pos (μ : Fin r → ℤ) : 0 < dd D μ := Finset.prod_pos fun _ _ => zpow_pos (p_pos D) _

def bd (M : ℕ) (B σ : ℝ) (μ : Fin r → ℤ) : ℝ :=
  if ∀ i, μ i ≤ M then B ^ (∑ i, (μ i).natAbs) * dd D μ ^ σ else 0

theorem bd_nonneg {M : ℕ} {B σ : ℝ} (hB : 0 ≤ B) (μ : Fin r → ℤ) : 0 ≤ bd D M B σ μ := by
  have := exponentWeight_pos D μ
  unfold bd; split_ifs <;> positivity

theorem bd_between {M : ℕ} {B σ σ₁ σ₂ : ℝ} (hB : 0 ≤ B) (h1 : σ₁ ≤ σ) (h2 : σ ≤ σ₂) (μ : Fin r → ℤ) :
    bd D M B σ μ ≤ bd D M B σ₁ μ + bd D M B σ₂ μ := by
  have hd := exponentWeight_pos D μ
  unfold bd
  split_ifs
  · rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hB _)
    rcases le_total (dd D μ) 1 with h | h
    · exact (Real.rpow_le_rpow_of_exponent_ge hd h h1).trans (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_le h h2).trans (le_add_of_nonneg_left (by positivity))
  · simp

theorem summable_prod' {f : ℤ → ℝ} (h0 : ∀ t, 0 ≤ f t) (hf : Summable f) :
    ∀ m : ℕ, Summable fun k : Fin m → ℤ => ∏ i, f (k i)
  | 0 => Summable.of_finite
  | m + 1 => by
    refine (Fin.consEquiv fun _ : Fin (m + 1) => ℤ).summable_iff.1 ?_
    refine (hf.mul_of_nonneg (summable_prod' h0 hf m) h0 fun k => Finset.prod_nonneg fun i _ => h0 _).congr fun p => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem summable_bd {B : ℝ} (hB : 1 ≤ B) :
    ∃ C : ℝ, ∀ (M : ℕ) (σ : ℝ), σ < C → Summable (bd (r := r) D M B σ) := by
  set p := ‖(D.ϖ : x.K)‖
  have hp : 0 < p := p_pos D
  have hp1 : p < 1 := p_lt_one D
  refine ⟨Real.logb p B, fun M σ hσ => ?_⟩
  set u := p ^ σ
  have hu : B < u := by
    calc B = p ^ Real.logb p B := (Real.rpow_logb hp hp1.ne (by linarith)).symm
      _ < u := Real.rpow_lt_rpow_of_exponent_gt hp hp1 hσ
  have hu1 : 1 ≤ u := hB.trans hu.le
  let g : ℤ → ℝ := fun m => if m ≤ M then B ^ m.natAbs * u ^ m else 0
  have g0 : ∀ m, 0 ≤ g m := fun m => by simp only [g]; split_ifs <;> positivity
  have hg : Summable g := by
    have h0 : 0 ≤ B / u := by positivity
    have h1 : B / u < 1 := (div_lt_one (by linarith)).2 hu
    have hs : Summable fun m : ℤ => (B / u) ^ m.natAbs * (u ^ 2) ^ M := by
      have h2 : Summable fun m : ℤ => (B / u) ^ m.natAbs := Summable.of_nat_of_neg
        ((summable_geometric_of_lt_one h0 h1).congr fun a => by rw [Int.natAbs_natCast])
        ((summable_geometric_of_lt_one h0 h1).congr fun a => by rw [Int.natAbs_neg, Int.natAbs_natCast])
      exact h2.mul_right _
    refine Summable.of_nonneg_of_le g0 (fun m => ?_) hs
    simp only [g]
    split_ifs with hm
    · have hne : u ≠ 0 := by positivity
      rcases le_total 0 m with h | h
      · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h
        rw [zpow_natCast, Int.natAbs_natCast,
          show B ^ a * u ^ a = (B / u) ^ a * (u ^ 2) ^ a by rw [← mul_pow, ← mul_pow]; congr 1; field_simp]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ hu1) (by omega)) (by positivity)
      · obtain ⟨a, rfl⟩ : ∃ a : ℕ, m = -(a : ℤ) := ⟨m.natAbs, by omega⟩
        rw [_root_.zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← div_eq_mul_inv, ← div_pow]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ hu1))
    · positivity
  refine (summable_prod' g0 hg r).congr fun μ => ?_
  unfold bd
  split_ifs with h
  · rw [Finset.prod_congr rfl fun i _ => if_pos (h i), Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    refine congrArg _ ?_
    rw [dd, ← Real.finsetProd_rpow _ _ fun i _ => (zpow_pos hp _).le]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le, mul_comm]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem norm_modulus_le_pow_sum_natAbs (μ : Fin r → ℤ) : ‖dl x μ‖ ≤ ((x.q : ℝ) ^ r) ^ ∑ i, (μ i).natAbs := by
  have hq : (1 : ℝ) ≤ x.q := q_ge
  rw [dl, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_zpow, Complex.norm_natCast, ← pow_mul, ← zpow_natCast]
  refine zpow_le_zpow_right₀ hq ?_
  have := i.isLt
  refine (le_abs_self _).trans ?_
  rw [abs_mul, Nat.cast_mul, Int.natCast_natAbs]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by omega, by omega⟩) (abs_nonneg _)

theorem gauge_bd (h : r < n) {Ω : Type} {V : Ω → x.G n → ℂ} {W : x.G r → ℂ} (hV : GaugeW D V)
    (hW : GaugeW D fun _ : Unit => W) : ∃ (M : ℕ) (C B : ℝ), 1 ≤ B ∧ ∀ (o : Ω) (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r)
      (z : ℂ), ‖dl x μ * (LocalCorrespondence.ev (V o) (blockShiftPermMatrix n r * upperLeftBlockEmbed n (el D μ k).val) * W (el D μ k)) * (dd D μ : ℂ) ^ z‖ ≤
        C * bd D M B z.re μ := by
  obtain ⟨c, C, A, hA, hb⟩ := hV
  obtain ⟨c', C', A', hA', hb'⟩ := hW
  have hq : (1 : ℝ) ≤ (x.q : ℝ) ^ r := one_le_pow₀ q_ge
  refine ⟨r * c, C * C', (x.q : ℝ) ^ r * (A * A'), one_le_mul_of_one_le_of_one_le hq
    (one_le_mul_of_one_le_of_one_le hA hA'), fun o μ k z => ?_⟩
  obtain ⟨h1, h2⟩ := hb o (mu' n r μ) (kk h.le k)
  have h3 := (hb' () μ k).2
  rw [← wwG_mul_ulG_el_eq_diagonal_mul D h.le μ k] at h1 h2
  rw [← val_iwasawaElement, ev_unit] at h3
  have hd := exponentWeight_pos D μ
  have hsum : ∑ i, (mu' n r μ i).natAbs = ∑ i, (μ i).natAbs := by
    symm
    refine Finset.sum_of_injOn (fun a : Fin r => (⟨a.val + (n - r), by omega⟩ : Fin n)) ?_ (by simp) ?_ ?_
    · intro a _ b _ e
      exact Fin.ext (by simpa using congrArg Fin.val e)
    · intro i _ hi
      have := i.isLt
      unfold mu'
      rw [dif_neg]
      · rfl
      · intro hi'
        exact hi ⟨⟨i.val - (n - r), by omega⟩, by simp, Fin.ext (by simp only; omega)⟩
    · intro a _
      simp [mu']
  rw [hsum] at h2
  by_cases hne : LocalCorrespondence.ev (V o) (blockShiftPermMatrix n r * upperLeftBlockEmbed n (el D μ k).val) = 0
  · rw [hne, zero_mul, mul_zero, zero_mul, norm_zero]
    refine mul_nonneg (mul_nonneg ?_ ?_) (bd_nonneg D (by positivity) μ)
    · exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h2) (by positivity)
    · exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h3) (by positivity)
  · have hM : ∀ m, ∀ i : Fin r, i.val = m → μ i ≤ ((m + 1) * c : ℕ) := by
      intro m
      induction m with
      | zero =>
        intro i hi
        have := h1 hne ⟨n - r - 1, by omega⟩ ⟨n - r, by omega⟩ (by simp only; omega)
        rw [mu', mu', dif_pos (le_refl _), dif_neg (by simp only; omega)] at this
        have e : (⟨n - r - (n - r), by omega⟩ : Fin r) = i := Fin.ext (by simp [hi])
        rw [e] at this
        push_cast; linarith
      | succ m ih =>
        intro i hi
        have := i.isLt
        have hp := h1 hne ⟨n - r + m, by omega⟩ ⟨n - r + (m + 1), by omega⟩ (by simp only; omega)
        rw [mu', mu', dif_pos (Nat.le_add_right _ _), dif_pos (Nat.le_add_right _ _)] at hp
        have e : (⟨n - r + (m + 1) - (n - r), by omega⟩ : Fin r) = i := Fin.ext (by simp [hi])
        rw [e] at hp
        have := ih ⟨n - r + m - (n - r), by omega⟩ (by simp)
        push_cast at this ⊢; linarith
    have hall : ∀ i, μ i ≤ ((r * c : ℕ) : ℤ) := fun i =>
      (hM _ i rfl).trans (Int.ofNat_le.2 (Nat.mul_le_mul_right c i.isLt))
    rw [bd, if_pos hall, norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hd, mul_pow, mul_pow]
    calc _ ≤ ((x.q : ℝ) ^ r) ^ (∑ i, (μ i).natAbs) *
          ((C * A ^ ∑ i, (μ i).natAbs) * (C' * A' ^ ∑ i, (μ i).natAbs)) * dd D μ ^ z.re := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (norm_modulus_le_pow_sum_natAbs μ) (mul_le_mul h2 h3 (norm_nonneg _)
            ((norm_nonneg _).trans h2)) (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring

end ArtinGaloisProofs.SplitMeanExchange
