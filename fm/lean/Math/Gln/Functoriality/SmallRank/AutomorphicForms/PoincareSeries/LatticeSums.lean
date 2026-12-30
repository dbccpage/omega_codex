import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Equivariance
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Abstract
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
theorem tsum_pi_pow (a : ℤ → ℝ≥0∞) (n : ℕ) :
    ∑' μ : Fin n → ℤ, ∏ i, a (μ i) = (∑' m, a m) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ℤ).tsum_eq, ENNReal.tsum_prod', pow_succ', ← ih]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
def halfPowMulPoly (D : ℕ) (t : ℝ) : ℝ := (1 / 2 : ℝ) ^ t * (1 + t) ^ D
theorem summable_halfPowMulPoly_abs (D : ℕ) : Summable fun m : ℤ => halfPowMulPoly D |(m : ℝ)| := by
  have h : Summable fun k : ℕ => halfPowMulPoly D k := by
    have := ((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one D
      (r := (1 / 2 : ℝ)) (by norm_num))).mul_left 2
    refine this.congr fun k => ?_
    simp only [halfPowMulPoly, Real.rpow_natCast]; push_cast; ring
  exact Summable.of_nat_of_neg (by simpa using h) (by simpa using h)
theorem halfPowMulPoly_nonneg (D : ℕ) {t : ℝ} (h : 0 ≤ t) : 0 ≤ halfPowMulPoly D t := by unfold halfPowMulPoly; positivity
theorem halfPowMulPoly_sum_le_prod {ι : Type} (D : ℕ) (s : Finset ι) (t : ι → ℝ) (h : ∀ i, 0 ≤ t i) :
    halfPowMulPoly D (∑ i ∈ s, t i) ≤ ∏ i ∈ s, halfPowMulPoly D (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [halfPowMulPoly]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0 : 0 ≤ ∑ i ∈ s, t i := Finset.sum_nonneg fun i _ => h i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (halfPowMulPoly_nonneg D (h a)))
    have h1 := h a
    unfold halfPowMulPoly
    rw [Real.rpow_add (by norm_num), mul_mul_mul_comm, ← mul_pow]
    gcongr
    nlinarith [mul_nonneg h0 h1]
theorem tsum_halfPowMulPoly_ne_top₂ (D n : ℕ) :
    ∑' μ : Fin n → ℤ, ENNReal.ofReal (halfPowMulPoly D (∑ i, |(μ i : ℝ)|)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (g := fun μ : Fin n → ℤ =>
    ∏ i, ENNReal.ofReal (halfPowMulPoly D |(μ i : ℝ)|)) fun μ => ?_)
  · rw [tsum_pi_pow fun m => ENNReal.ofReal (halfPowMulPoly D |(m : ℝ)|),
      ← ENNReal.ofReal_tsum_of_nonneg (fun m => halfPowMulPoly_nonneg D (abs_nonneg _)) (summable_halfPowMulPoly_abs D)]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  · rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => halfPowMulPoly_nonneg D (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (halfPowMulPoly_sum_le_prod D _ _ fun i => abs_nonneg _)
theorem dom_lower {m : ℕ} {μ : Fin (m + 1) → ℤ} {c : ℤ} {L : ℕ}
    (h : ∀ i j : Fin (m + 1), (j : ℕ) = i + 1 → μ j - c ≤ μ i) (hL : -(L : ℤ) ≤ μ (Fin.last m)) (i) :
    -((L : ℤ) + (m + 1) * |c|) ≤ μ i := by
  have key : ∀ i : Fin (m + 1), -((L : ℤ) + (m - (i : ℕ)) * |c|) ≤ μ i := by
    intro i
    induction i using Fin.reverseInduction with
    | last => simpa using hL
    | cast i ih =>
      have := h i.castSucc i.succ (by simp)
      have h2 := le_abs_self c
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
      push_cast at ih
      nlinarith
  have := key i
  have h3 : (0 : ℤ) ≤ ((i : ℕ) + 1) * |c| := by positivity
  nlinarith
theorem exponent_le_neg_three_halves_abs {n : ℕ} {b0 ς L : ℝ} (hς : b0 + n + 1 < ς) (hL : 0 ≤ L) {i : ℕ} (hi : i < n) {x : ℝ}
    (hx : -L ≤ x) : (n - i - 1 / 2 - ς) * x + b0 * |x| ≤ -(3 / 2) * |x| + (|ς| + |b0| + n + 2) * L := by
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi.le
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have h1 := le_abs_self ς
  have h2 := le_abs_self b0
  have h3 := abs_nonneg ς
  have h4 := abs_nonneg b0
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    have : 0 ≤ (|ς| + |b0| + n + 2) * L := by positivity
    nlinarith
  · rw [abs_of_nonpos h]
    have : (|ς| + |b0| + n + 2) * (-x) ≤ (|ς| + |b0| + n + 2) * L := by gcongr; linarith
    nlinarith
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle}
  {M : Mp n v χ} {P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)}
theorem norm_wPhi_m {s : ℂ} {f} (hf : IsSec M P s f) (Φ : SchwartzBruhatSpace n v) (a) (x : M.G) :
    ‖wPhi M Φ f (mS a * M.pr x)‖ =
      ‖a.val.det‖ ^ (s.re + 1 + n / 2) * ‖(M.ω x Φ).1 (eA n _ ᵥ* a.val)‖ * ‖f x a‖ := by
  have e : mS a * M.pr x = M.pr (M.mt a * M.nt 0 * x) := by simp [M.proj_auxMap_eq, M.proj_unipotentLift]
  have hd : 0 < ‖a.val.det‖ := norm_pos_iff.2 a.det_ne_zero
  have h1 := M.γψ_norm _ a.det_ne_zero
  rw [e, weilWhittakerProduct_proj M Φ hf.2.1, hf.2.2.1, map_mul, map_mul, Module.End.mul_apply,
    Module.End.mul_apply, M.ω_m, M.ω_n]
  simp only [Pi.smul_apply, rt, one_mul, smul_eq_mul, norm_mul, norm_inv, h1, Circle.norm_coe,
    Complex.norm_cpow_eq_rpow_re_of_pos hd, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hd _), inv_one]
  have : (s + ((n : ℂ) + 1) / 2).re = s.re + (n + 1) / 2 := by simp
  rw [this, show s.re + 1 + (n : ℝ) / 2 = 1 / 2 + (s.re + (n + 1) / 2) by ring, Real.rpow_add hd (1 / 2)]
  ring
theorem prod_eq_residueCard_rpow_exponent_sum (μ : Fin n → ℤ) (ς b0 : ℝ) : δinv n v μ * ‖(tμ n v μ).val.det‖ ^ (ς + 1 + n / 2) *
    δnh v μ * qv v ^ (b0 * ∑ i, |(μ i : ℝ)|) =
    qv v ^ (∑ i : Fin n, ((n - (i : ℕ) - 1 / 2 - ς) * μ i + b0 * |(μ i : ℝ)|)) := by
  have hq := residueCard_pos₃ v
  rw [norm_det_tμ, δinv, δnh]
  simp only [← Real.rpow_intCast, ← Real.rpow_sum_of_pos hq, ← Real.rpow_mul hq.le, ← Real.rpow_add hq]
  congr 1
  push_cast
  rw [neg_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem term_le (hn : 1 ≤ n) {s : ℂ} {f} (hf : IsSec M P s f) {b0 : ℝ} (hς : b0 + n + 1 < s.re)
    (Φ : SchwartzBruhatSpace n v) (x : M.G) {C CΦ : ℝ} {c : ℤ} {D L : ℕ} (hW : WhittakerSupportBound₂ v b0 C c D (f x))
    (h1 : ∀ y, ‖(M.ω x Φ).1 y‖ ≤ CΦ) (h2 : ∀ y, (M.ω x Φ).1 y ≠ 0 → ‖y‖ ≤ qv v ^ L) (μ) :
    δinv n v μ * ‖wPhi M Φ f (mS (tμ n v μ) * M.pr x)‖ ≤
      CΦ * |C| * qv v ^ (n * ((|s.re| + |b0| + n + 2) * (L + n * |(c : ℝ)|))) *
      (qv v ^ (-(3 / 2) * ∑ i, |(μ i : ℝ)|) * (1 + ∑ i, |(μ i : ℝ)|) ^ D) := by
  have hq := residueCard_pos₃ v
  have hC : 0 ≤ CΦ := (norm_nonneg _).trans (h1 0)
  have hS : 0 ≤ ∑ i, |(μ i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [norm_wPhi_m hf]
  obtain ⟨hd, hb⟩ := hW μ 1 (one_mem _)
  rw [mul_one] at hd hb
  by_cases z1 : (M.ω x Φ).1 (eA n _ ᵥ* (tμ n v μ).val) = 0
  · rw [z1]; simp only [norm_zero, mul_zero, zero_mul]; positivity
  by_cases z2 : f x (tμ n v μ) = 0
  · rw [z2]; simp only [norm_zero, mul_zero]; positivity
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hl : -(L : ℤ) ≤ μ (Fin.last m) := by
    have := (norm_le_pi_norm _ (Fin.last m)).trans (h2 _ z1)
    rw [eA_succ_eq_single_last, tμ, diagonalGL_val, vecMul_diagonal, Pi.single_eq_same, one_mul, norm_unif_zpow,
      ← zpow_natCast, zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ v)] at this
    omega
  have hlow := dom_lower (hd z2) hl
  have hδ : 0 ≤ δinv (m + 1) v μ := Finset.prod_nonneg fun i _ => (zpow_pos hq _).le
  have hn' : 0 ≤ δnh v μ := Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos hq _).le
  have hE := prod_eq_residueCard_rpow_exponent_sum (v := v) μ s.re b0
  have hle : qv v ^ (∑ i : Fin (m + 1), (((m + 1 : ℕ) - (i : ℕ) - 1 / 2 - s.re) * μ i + b0 * |(μ i : ℝ)|)) ≤
      qv v ^ ((m + 1 : ℕ) * ((|s.re| + |b0| + (m + 1 : ℕ) + 2) * (L + (m + 1 : ℕ) * |(c : ℝ)|))) *
      qv v ^ (-(3 / 2) * ∑ i, |(μ i : ℝ)|) := by
    rw [← Real.rpow_add hq]
    refine Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ v).le ?_
    refine (Finset.sum_le_sum fun i _ => exponent_le_neg_three_halves_abs (L := L + (m + 1 : ℕ) * |(c : ℝ)|) hς (by positivity)
      i.2 (by exact_mod_cast hlow i)).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, add_comm]
  calc _ ≤ δinv (m + 1) v μ * (‖(tμ (m + 1) v μ).val.det‖ ^ (s.re + 1 + (m + 1 : ℕ) / 2) * CΦ *
        (|C| * δnh v μ * qv v ^ (b0 * ∑ i, |(μ i : ℝ)|) * (1 + ∑ i, |(μ i : ℝ)|) ^ D)) := by
        gcongr
        · exact h1 _
        · exact hb.trans (by gcongr; exact le_abs_self C)
    _ = CΦ * |C| * (δinv (m + 1) v μ * ‖(tμ (m + 1) v μ).val.det‖ ^ (s.re + 1 + (m + 1 : ℕ) / 2) *
        δnh v μ * qv v ^ (b0 * ∑ i, |(μ i : ℝ)|)) * (1 + ∑ i, |(μ i : ℝ)|) ^ D := by ring
    _ ≤ _ := by
        rw [hE, mul_assoc _ _ (_ * _), ← mul_assoc (_ ^ _), ← mul_assoc (CΦ * |C|)]
        gcongr
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle}
  {M : Mp n v χ} {P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)}
theorem wPhi_sph {b0 : ℝ} {sg : ℤ} (_hsg : sg = 1 ∨ sg = -1) {f} (hf : HolSec M P b0 sg f) (ho : OddUnram v χ)
    (hs : SphSec M b0 sg f) {Φ : SchwartzBruhatSpace n v} (hΦ : Φ.1 = integralVectorIndicator n v)
    (iw : ∀ g : Sp n (Fv F v), ∃ x ∈ unipotentRadicalSp (wtB n) (Fv F v), ∃ μ, ∃ k ∈ Kv n v, g = x * mS (tμ n v μ) * k)
    {s : ℂ} (h : b0 + 1 < sg * s.re) {k} (hk : k ∈ Kv n v) :
    wPhi M Φ (f s) k = 1 ∧ ∀ g, wPhi M Φ (f s) (g * k) = wPhi M Φ (f s) g := by
  obtain ⟨h1, -, -, h2⟩ := M.good ho
  obtain ⟨W, hW, -, h3⟩ := hs
  have hz := (hf.1 s h).2.1
  constructor
  · have := weilWhittakerProduct_proj M Φ hz (M.s ⟨k, h1 ▸ hk⟩)
    rw [M.projSection] at this
    rw [this, h2 _ _ hΦ, h3 s h, hW.1, hΦ, mul_one, integralVectorIndicator, if_pos]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    unfold eA; split_ifs <;> simp
  intro g
  obtain ⟨x, hx, μ, k', hk', rfl⟩ := iw g
  obtain ⟨u, b, -, rfl⟩ := mem_borelRadical_iff_unipotent_mul_levi.1 hx
  have key : ∀ k₁ ∈ Kv n v, wPhi M Φ (f s) (nS b * mS u * mS (tμ n v μ) * k₁) =
      (M.ω (M.mt (u * tμ n v μ) * M.nt (symCongruence ((u * tμ n v μ)⁻¹).val b)) Φ).1 (eA n _) *
      ((M.γψ (u * tμ n v μ).val.det * (‖(u * tμ n v μ).val.det‖ : ℂ) ^ (sg * s + (n + 1) / 2)) •
        rt (u * tμ n v μ) W) 1 := fun k₁ hk₁ => by
    have := weilWhittakerProduct_proj M Φ hz (M.mt (u * tμ n v μ) * M.nt (symCongruence ((u * tμ n v μ)⁻¹).val b) *
      M.s ⟨k₁, h1 ▸ hk₁⟩)
    rw [map_mul, map_mul, M.projSection, M.proj_auxMap_eq, M.proj_unipotentLift, ← siegelUnipotent_mul_siegelLevi, siegelLevi_mul, ← mul_assoc,
      (hf.1 s h).2.2.1, h3 s h, map_mul M.ω, Module.End.mul_apply, h2 _ _ hΦ] at this
    exact this
  rw [mul_assoc _ k', key _ (mul_mem hk' hk), key _ hk']
theorem omega_bd (M : Mp n v χ) (Φ : SchwartzBruhatSpace n v) : ∃ L : ℕ, ∀ x, M.pr x ∈ Kv n v → ∀ y,
    ‖(M.ω x Φ).1 y‖ ≤ qv v ^ L ∧ ((M.ω x Φ).1 y ≠ 0 → ‖y‖ ≤ qv v ^ L) := by
  obtain ⟨m, hm⟩ := exists_Kvc (U := Subtype.val '' {k : M.K' | M.ω (M.s k) Φ = Φ})
    (IsOpen.mem_nhds (M.K'_open.isOpenMap_subtype_val _ (M.ω_smooth Φ)) ⟨1, by simp, rfl⟩)
  obtain ⟨T, -, hT⟩ := cover_cosets (Kvc_open (v := v) (n := n) m) isCompact_integralSp
  have one : ∀ Ψ : SchwartzBruhatSpace n v, ∀ᶠ L : ℕ in atTop, ∀ y, ‖Ψ.1 y‖ ≤ qv v ^ L ∧ (Ψ.1 y ≠ 0 → ‖y‖ ≤ qv v ^ L) := by
    intro Ψ
    obtain ⟨C, hC⟩ := Ψ.2.1.continuous.bounded_above_of_compact_support Ψ.2.2
    obtain ⟨R, hR⟩ := Ψ.2.2.isCompact.isBounded.exists_norm_le
    have ht := tendsto_pow_atTop_atTop_of_one_lt (one_lt_residueCard₇ v)
    filter_upwards [ht.eventually_ge_atTop C, ht.eventually_ge_atTop R] with L h1 h2 y
    exact ⟨(hC y).trans h1, fun h => (hR y (subset_tsupport _ h)).trans h2⟩
  obtain ⟨L, hL⟩ := ((eventually_all_finset T).2 fun t _ => one (M.ω (M.lift t) Φ)).exists
  refine ⟨L, fun x hx y => ?_⟩
  obtain ⟨t, ht, hk⟩ := hT _ hx
  obtain ⟨j, hj, e⟩ := hm _ hk
  have e1 : M.pr x = M.pr (M.lift t * M.s j) := by rw [map_mul, M.proj_lift₂, M.projSection, e, mul_inv_cancel_left]
  have e2 : M.ω (M.lift t * M.s j) Φ = M.ω (M.lift t) Φ := by rw [map_mul, Module.End.mul_apply, hj]
  rcases M.eq_or_eq_central_mul_of_proj_eq e1 with rfl | rfl
  · rw [e2]; exact hL t ht y
  · rw [map_mul, Module.End.mul_apply, e2, M.weilRep_central_eq_neg]
    simpa using hL t ht y
theorem nrm_le {w : Sp n (Fv F v) → ℂ} {b : (Fin n → ℤ) → ℝ≥0∞}
    (h : ∀ μ, ∀ k ∈ Kv n v, ENNReal.ofReal (δinv n v μ * ‖w (mS (tμ n v μ) * k)‖) ≤ b μ) :
    iwasawaLOneNorm n v w ≤ ∑' μ, b μ := by
  refine ENNReal.tsum_le_tsum fun μ => ?_
  have hδ : 0 ≤ δinv n v μ := Finset.prod_nonneg fun i _ => (zpow_pos (residueCard_pos₃ v) _).le
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono (g := fun _ => b μ) fun k => ?_).trans (by simp)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hδ]
  exact h μ k.1 k.2
theorem q_half (v : Pl F) {t : ℝ} (ht : 0 ≤ t) : qv v ^ (-(3 / 2) * t) ≤ (1 / 2 : ℝ) ^ t := by
  have h2 := two_le_residueCard₃ v
  calc qv v ^ (-(3 / 2) * t) ≤ qv v ^ (-t) :=
        Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ v).le (by linarith)
    _ = (qv v)⁻¹ ^ t := by rw [Real.rpow_neg (residueCard_pos₃ v).le, Real.inv_rpow (residueCard_pos₃ v).le]
    _ ≤ _ := by rw [one_div]; gcongr
theorem nrm_bad (hn : 1 ≤ n) {b0 ς : ℝ} {sg : ℤ} (hς : b0 + n + 1 < ς) {f} (hf : HolSec M P b0 sg f)
    (Φ : SchwartzBruhatSpace n v) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, sg * s.re = ς →
      iwasawaLOneNorm n v (wPhi M Φ (f s)) ≤ ENNReal.ofReal B := by
  have h1 : b0 + 1 < ς := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  obtain ⟨C, c, D, hW⟩ := hf.2.2.2 ς h1
  obtain ⟨L, hL⟩ := omega_bd M Φ
  set A := qv v ^ L * |C| * qv v ^ (n * ((|ς| + |b0| + n + 2) * (L + n * |(c : ℝ)|))) with hA
  have hq := residueCard_pos₃ v
  have hA0 : 0 ≤ A := by positivity
  refine ⟨(ENNReal.ofReal A * ∑' μ : Fin n → ℤ, ENNReal.ofReal (halfPowMulPoly D (∑ i, |(μ i : ℝ)|))).toReal,
    ENNReal.toReal_nonneg, fun s hs => ?_⟩
  rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (tsum_halfPowMulPoly_ne_top₂ D n)),
    ← ENNReal.tsum_mul_left]
  refine nrm_le fun μ k hk => ?_
  have hre : ((sg : ℂ) * s).re = ς := by simpa using hs
  have hx : M.pr (M.lift k) ∈ Kv n v := by rwa [M.proj_lift₂]
  have := term_le hn (hf.1 s (hs ▸ h1)) (hre ▸ hς) Φ (M.lift k) (hW s hs _ hx)
    (fun y => (hL _ hx y).1) (fun y => (hL _ hx y).2) μ
  rw [M.proj_lift₂, hre] at this
  rw [← ENNReal.ofReal_mul hA0]
  refine ENNReal.ofReal_le_ofReal (this.trans ?_)
  have hS : 0 ≤ ∑ i, |(μ i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  unfold halfPowMulPoly
  gcongr
  exact q_half v hS
theorem nrm_good (hn : 1 ≤ n) {b0 ς : ℝ} {sg : ℤ} (hς : b0 + n + 1 < ς) {f} (hf : HolSec M P b0 sg f)
    (ho : OddUnram v χ) (hs : SphSec M b0 sg f) {Φ : SchwartzBruhatSpace n v} (hΦ : Φ.1 = integralVectorIndicator n v) (s : ℂ)
    (hs' : sg * s.re = ς) : iwasawaLOneNorm n v (wPhi M Φ (f s)) ≤ ENNReal.ofReal (1 + 2 * (∑' μ : Fin n → ℤ,
      ENNReal.ofReal (halfPowMulPoly (n * (n - 1) / 2) (∑ i, |(μ i : ℝ)|))).toReal * qv v ^ (-3 / 2 : ℝ)) := by
  classical
  have h1 : b0 + 1 < ς := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  have hq := residueCard_pos₃ v
  obtain ⟨e1, -, -, h2⟩ := M.good ho
  obtain ⟨W, -, hW, h3⟩ := hs
  have hx : 0 ≤ 2 * qv v ^ (-3 / 2 : ℝ) := by positivity
  refine (nrm_le (b := fun μ => (if μ = 0 then 1 else 0) + ENNReal.ofReal (2 * qv v ^ (-3 / 2 : ℝ)) *
    ENNReal.ofReal (halfPowMulPoly (n * (n - 1) / 2) (∑ i, |(μ i : ℝ)|))) fun μ k hk => ?_).trans (le_of_eq ?_)
  · have hre : ((sg : ℂ) * s).re = ς := by simpa using hs'
    have := term_le (CΦ := 1) (L := 0) hn (hf.1 s (hs' ▸ h1)) (hre ▸ hς) Φ (M.s ⟨k, e1 ▸ hk⟩)
      (by rw [h3 s (hs' ▸ h1)]; exact hW)
      (fun y => by rw [h2 _ _ hΦ, hΦ, integralVectorIndicator]; split_ifs <;> simp)
      (fun y => by rw [h2 _ _ hΦ, hΦ, integralVectorIndicator]; split_ifs <;> simp [*]) μ
    rw [M.projSection] at this
    simp only [abs_one, mul_one, Nat.cast_zero, Int.cast_zero, abs_zero, mul_zero, add_zero,
      Real.rpow_zero, one_mul] at this
    refine (ENNReal.ofReal_le_ofReal this).trans ?_
    split_ifs with h0
    · subst h0; simp
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    have h4 : (1 : ℝ) ≤ ∑ i, |(μ i : ℝ)| := le_trans (by exact_mod_cast Int.one_le_abs hi)
      (Finset.single_le_sum (f := fun i => |(μ i : ℝ)|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
    rw [zero_add, ← ENNReal.ofReal_mul hx, halfPowMulPoly, ← mul_assoc]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    generalize ∑ i, |(μ i : ℝ)| = t at h4
    have h5 := q_half v (sub_nonneg.2 h4)
    rw [Real.rpow_sub (by norm_num), Real.rpow_one] at h5
    rw [show -(3 / 2) * t = -3 / 2 + -(3 / 2) * (t - 1) by ring, Real.rpow_add hq]
    calc _ ≤ qv v ^ (-3 / 2 : ℝ) * ((1 / 2) ^ t / (1 / 2)) := by gcongr
      _ = _ := by ring
  · rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, tsum_ite_eq, ENNReal.ofReal_add zero_le_one (by positivity),
      mul_right_comm, ENNReal.ofReal_mul hx, ENNReal.ofReal_toReal (tsum_halfPowMulPoly_ne_top₂ _ n), ENNReal.ofReal_one]
end
theorem localL1Norm_holds : LocalL1NormObligation := by
  classical
  intro F _ _ _ S0 n κ ψ m σ0 hn I M b0 P sg f Φ ς hsg hς hf hΦ
  choose B hB0 hB using fun v => nrm_bad hn hς (hf.1 v).1 (Φ v)
  set S := (∑' μ : Fin n → ℤ, ENNReal.ofReal (halfPowMulPoly (n * (n - 1) / 2) (∑ i, |(μ i : ℝ)|))).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  refine ⟨fun v => if (OddUnram v.1 (ψ.loc v) ∧ SphSec (M v) b0 sg (f v)) ∧ (Φ v).1 = integralVectorIndicator n v.1 then
    1 + 2 * S * qv v.1 ^ (-3 / 2 : ℝ) else B v, fun v => ?_, ⟨2 * S, ?_⟩, fun v s hs => ?_⟩
  · have := residueCard_pos₃ v.1
    dsimp only
    split_ifs
    · positivity
    · exact hB0 v
  · filter_upwards [hf.2.and hΦ] with v hv
    rw [if_pos hv]
  · dsimp only
    split_ifs with hv
    · exact nrm_good hn hς (hf.1 v).1 hv.1.1 hv.1.2 hv.2 s hs
    · exact hB v s hs
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
def IsFiniteAdelicBruhatFunction (β : FiniteAdelicSymplecticGroup F S0 n → ℝ) : Prop := Continuous β ∧ (∀ g, 0 ≤ β g) ∧
  (∀ g, ∀ k ∈ Kf S0 n, β (g * k) = β g) ∧
  ∀ g, ∫⁻ a : unipotentRadicalSp (wtB n) (Af F S0), ENNReal.ofReal (β (a.1 * g)) ∂haarAny _ = 1
def IsLevelEquivariantL1Bounded (ψ : GlobalAddCharacter F S0) (β : FiniteAdelicSymplecticGroup F S0 n → ℝ) (lv : Pf F S0 → ℕ) (K : ℝ≥0∞) (wf : FiniteAdelicSymplecticGroup F S0 n → ℂ) : Prop :=
  (∀ g, ∀ k ∈ KfG S0 n lv, wf (g * k) = wf g) ∧
  (∀ x ∈ unipotentRadicalSp (wtB n) (Af F S0), ∀ g, wf (x * g) = ψ.N ((1, x) : GA F S0 n) * wf g) ∧
  ∫⁻ g, ‖(β g : ℂ) * wf g‖ₑ ∂haarAny (FiniteAdelicSymplecticGroup F S0 n) ≤ K
variable {κ : ℝ} {σ0 : Sigma0 F S0 n κ}
def mT2 (t : TestVec σ0) (φ : FiniteAdelicSymplecticGroup F S0 n → ℂ) (g : GA F S0 n) : ℂ := t.mR g.1 * φ g.2
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
section gen
variable {ι κ : Type} [Fintype ι] [Fintype κ] {A : ι → Type} {B : κ → Type} {C : Type}
  [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, IsTopologicalGroup (A i)]
  [∀ i, LocallyCompactSpace (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
  [∀ i, SecondCountableTopology (A i)]
  [∀ i, Group (B i)] [∀ i, TopologicalSpace (B i)] [∀ i, IsTopologicalGroup (B i)]
  [∀ i, LocallyCompactSpace (B i)] [∀ i, MeasurableSpace (B i)] [∀ i, BorelSpace (B i)]
  [∀ i, SecondCountableTopology (B i)]
  [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [LocallyCompactSpace C] [MeasurableSpace C]
  [BorelSpace C] [SecondCountableTopology C]
theorem tri_integral (μ : Measure (((∀ i, A i) × ∀ k, B k) × C)) [μ.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ∀ i, A i → ℂ) (b : ∀ k, B k → ℂ) (φ : C → ℂ),
      ∫ x, (∏ i, a i (x.1.1 i)) * (∏ k, b k (x.1.2 k)) * φ x.2 ∂μ =
      c * ((∏ i, ∫ x, a i x ∂haarAny _) * (∏ k, ∫ x, b k x ∂haarAny _) * ∫ x, φ x ∂haarAny _) := by
  have i1 : (Measure.pi fun i => haarAny (A i)).IsHaarMeasure := inferInstance
  have i2 : (Measure.pi fun k => haarAny (B k)).IsHaarMeasure := inferInstance
  obtain ⟨c', hc', e'⟩ := haar_prod (haarAny ((∀ i, A i) × ∀ k, B k)) (Measure.pi fun i => haarAny (A i))
    (Measure.pi fun k => haarAny (B k))
  obtain ⟨c'', hc'', e⟩ := haar_prod μ (haarAny ((∀ i, A i) × ∀ k, B k)) (haarAny C)
  refine ⟨(c'' * c' : ℝ≥0), NNReal.coe_pos.2 (pos_iff_ne_zero.2 (mul_ne_zero hc'' hc')), fun a b φ => ?_⟩
  rw [e, integral_smul_nnreal_measure,
    integral_prod_mul (fun x : (∀ i, A i) × ∀ k, B k => (∏ i, a i (x.1 i)) * ∏ k, b k (x.2 k)) φ,
    e', integral_smul_nnreal_measure,
    integral_prod_mul (fun x : ∀ i, A i => ∏ i, a i (x i)) (fun x : ∀ k, B k => ∏ k, b k (x k)),
    integral_fintype_prod_eq_prod, integral_fintype_prod_eq_prod]
  simp [NNReal.smul_def, mul_assoc]
end gen
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {σ0 : Sigma0 F S0 n κ}
theorem co_cont' {H : Type} [Group H] [TopologicalSpace H] (σ : URep H) (u u' : σ.E) :
    Continuous (σ.co u u') := continuous_const.inner (σ.cont u)
theorem continuous_mR (t : TestVec σ0) : Continuous t.mR := by
  unfold TestVec.mR
  refine Complex.continuous_conj.comp (Continuous.mul (continuous_finsetProd _ fun w _ => ?_)
    (continuous_finsetProd _ fun v _ => ?_))
  · exact (co_cont' _ _ _).comp ((continuous_apply w).comp continuous_fst)
  · exact (co_cont' _ _ _).comp ((continuous_apply v).comp continuous_snd)
theorem mR_eq_prod_conj_co (t : TestVec σ0) (g : SAdicSymplecticGroup F S0 n) : t.mR g =
    (∏ w, starRingEnd ℂ ((σ0.re w).co (t.u w) (t.u' w) (g.1 w))) *
      ∏ v, starRingEnd ℂ ((σ0.fin v).co (t.x v) (t.x' v) (g.2 v)) := by
  simp [TestVec.mR]
def adelicUnipotentRadicalEquivProd (S0 : Finset (Pl F)) (wt : Fin n ⊕ Fin n → ℤ) : adelicUnipotentRadicalSp S0 wt ≃ₜ*
    (((InfinitePlace F → unipotentRadicalSp wt ℝ) × ((v : S0) → unipotentRadicalSp wt (Fv F v.1))) × unipotentRadicalSp wt (Af F S0)) where
  toFun x := ((fun w => ⟨x.1.1.1 w, (mem_adelicRadicalSp_iff_unipotentRadicalSp.1 x.2).1 w⟩, fun v => ⟨x.1.1.2 v, (mem_adelicRadicalSp_iff_unipotentRadicalSp.1 x.2).2.1 v⟩),
    ⟨x.1.2, (mem_adelicRadicalSp_iff_unipotentRadicalSp.1 x.2).2.2⟩)
  invFun p := ⟨((fun w => (p.1.1 w).1, fun v => (p.1.2 v).1), p.2.1),
    mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun w => (p.1.1 w).2, fun v => (p.1.2 v).2, p.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by
    refine (Continuous.prodMk (continuous_pi fun w => Continuous.subtype_mk ?_ _)
      (continuous_pi fun v => Continuous.subtype_mk ?_ _)).prodMk (Continuous.subtype_mk ?_ _)
    all_goals fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
theorem integral_adelicUnipotentRadical_eq_prod (wt : Fin n ⊕ Fin n → ℤ) (ν : Measure (adelicUnipotentRadicalSp (F := F) S0 wt)) [ν.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : InfinitePlace F → Sp n ℝ → ℂ) (b : (v : S0) → Sp n (Fv F v.1) → ℂ)
      (φ : FiniteAdelicSymplecticGroup F S0 n → ℂ), ∫ x, (∏ w, a w (x.1.1.1 w)) * (∏ v, b v (x.1.1.2 v)) * φ x.1.2 ∂ν =
      c * ((∏ w, ∫ x : unipotentRadicalSp wt ℝ, a w x.1 ∂haarAny _) * (∏ v, ∫ x : unipotentRadicalSp wt (Fv F v.1), b v x.1 ∂haarAny _) *
        ∫ x : unipotentRadicalSp wt (Af F S0), φ x.1 ∂haarAny _) := by
  have := (adelicUnipotentRadicalEquivProd S0 wt).isHaarMeasure_map ν
  obtain ⟨c, hc, h⟩ := tri_integral (ν.map (adelicUnipotentRadicalEquivProd S0 wt))
  refine ⟨c, hc, fun a b φ => ?_⟩
  rw [← h (fun w x => a w x.1) (fun v x => b v x.1) fun x => φ x.1]
  exact (integral_map_equiv (adelicUnipotentRadicalEquivProd S0 wt).toHomeomorph.toMeasurableEquiv
    (fun x => (∏ w, a w (x.1.1 w).1) * (∏ v, b v (x.1.2 v).1) * φ x.2.1)).symm
theorem exists_lintegral_enorm_tensor_eq_mul (m : SymplecticMeasureData F S0 n) (t : TestVec σ0) (ht : Integrable t.mR (haarAny (SAdicSymplecticGroup F S0 n))) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ φ : FiniteAdelicSymplecticGroup F S0 n → ℂ, Measurable φ →
      ∫⁻ g, ‖mT2 t φ g‖ₑ ∂m.μ = c * ∫⁻ y, ‖φ y‖ₑ ∂haarAny _ := by
  have := m.haar
  obtain ⟨c, -, e⟩ := haar_prod m.μ (haarAny (SAdicSymplecticGroup F S0 n)) (haarAny (FiniteAdelicSymplecticGroup F S0 n))
  refine ⟨c * ∫⁻ x, ‖t.mR x‖ₑ ∂haarAny _, ENNReal.mul_ne_top ENNReal.coe_ne_top ht.2.ne, fun φ hφ => ?_⟩
  rw [e, lintegral_smul_measure, mul_assoc, ← lintegral_prod_mul ht.1.enorm hφ.enorm.aemeasurable]
  simp only [mT2, enorm_mul]
  rfl
theorem SmoothC.cont' {α : Sp n ℝ → ℂ} (h : SmoothC α) : Continuous α := by
  obtain ⟨-, a, ha, e⟩ := h
  rw [funext e]
  exact ha.continuous.comp (continuous_pi fun i => continuous_pi fun j => continuous_symplectic_entry i j)
theorem SmoothC.conj' {α : Sp n ℝ → ℂ} (h : SmoothC α) : SmoothC fun g => starRingEnd ℂ (α g) := by
  obtain ⟨h, a, ha, e⟩ := h
  exact ⟨h.comp_left (g := starRingEnd ℂ) (map_zero _), fun x => Complex.conjCLE (a x),
    Complex.conjCLE.contDiff.comp ha, fun g => by simp [e]⟩
theorem IsAdelicTestFunction.bd {α : GA F S0 n → ℂ} (h : IsAdelicTestFunction α) : Measurable α ∧ ∃ (Ω : Set (GA F S0 n)) (c : ℝ≥0∞),
    IsCompact Ω ∧ c ≠ ⊤ ∧ ∀ x, ‖α x‖ₑ ≤ Ω.indicator (fun _ => c) x := by
  obtain ⟨a, J, ha, ho, hc, e⟩ := h
  have c1 : Continuous fun g : GA F S0 n => ∏ w, a w (g.1.1 w) := continuous_finsetProd _ fun w _ =>
    (ha w).cont'.comp ((continuous_apply w).comp (continuous_fst.comp continuous_fst))
  have c2 : Continuous fun g : GA F S0 n => (g.1.2, g.2) := by fun_prop
  refine ⟨?_, ?_⟩
  · rw [funext e]
    exact c1.measurable.mul ((measurable_one.indicator ho.measurableSet).comp c2.measurable)
  have c3 : Continuous fun p : (InfinitePlace F → Sp n ℝ) × (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n) =>
    (((p.1, p.2.1), p.2.2) : GA F S0 n) := by fun_prop
  have hΩ := ((isCompact_univ_pi fun w => (ha w).1.isCompact).prod hc).image c3
  obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn c1.continuousOn
  refine ⟨_, ENNReal.ofReal C, hΩ, ENNReal.ofReal_ne_top, fun x => ?_⟩
  by_cases h0 : α x = 0
  · simp [h0]
  rw [e] at h0
  have hJ : (x.1.2, x.2) ∈ (J : Set _) := Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul h0)
  have hx : x ∈ (fun p : (InfinitePlace F → Sp n ℝ) × (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n) =>
      (((p.1, p.2.1), p.2.2) : GA F S0 n)) '' ((Set.univ.pi fun w => tsupport (a w)) ×ˢ (J : Set _)) :=
    ⟨(x.1.1, (x.1.2, x.2)), ⟨fun w _ => subset_tsupport _
      (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h0) w (Finset.mem_univ _)), hJ⟩, rfl⟩
  rw [Set.indicator_of_mem hx, e, Set.indicator_of_mem hJ, Pi.one_apply, mul_one, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC x hx)
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
section gen
variable {G : Type} [TopologicalSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
theorem exists_rightInvariant_bruhat_function [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] {N K : Subgroup G} [CompactSpace K]
    (ν : Measure N) [SFinite ν] {β : G → ℝ≥0} (hc : Continuous β) (hβ : ∀ x, ∫⁻ a, β (a.1 * x) ∂ν = 1) :
    ∃ β' : G → ℝ, Continuous β' ∧ (∀ g, 0 ≤ β' g) ∧ (∀ g, ∀ k ∈ K, β' (g * k) = β' g) ∧
      ∀ g, ∫⁻ a, ENNReal.ofReal (β' (a.1 * g)) ∂ν = 1 := by
  have c1 : Continuous fun p : G × K => (β (p.1 * p.2.1) : ℝ) :=
    NNReal.continuous_coe.comp (hc.comp (by fun_prop))
  refine ⟨fun g => ∫ k : K, (β (g * k.1) : ℝ) ∂normalizedHaar _ Set.univ, ?_,
    fun g => integral_nonneg fun k => NNReal.coe_nonneg _, fun g k hk => ?_, fun g => ?_⟩
  · simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := normalizedHaar K Set.univ) (f := fun g (k : K) => (β (g * k.1) : ℝ)) c1 isCompact_univ
  · have := integral_mul_left_eq_self (μ := normalizedHaar K Set.univ) (fun j : K => (β (g * j.1) : ℝ)) ⟨k, hk⟩
    simpa only [mul_assoc, Subgroup.coe_mul] using this
  · have e : ∀ y, ENNReal.ofReal (∫ k : K, (β (y * k.1) : ℝ) ∂normalizedHaar _ Set.univ) =
        ∫⁻ k : K, β (y * k.1) ∂normalizedHaar _ Set.univ := fun y => by
      rw [ofReal_integral_eq_lintegral_ofReal (f := fun k : K => (β (y * k.1) : ℝ))
        (AbstractUnfolding.cont_int (c1.comp (Continuous.prodMk_right y))) (ae_of_all _ fun k => NNReal.coe_nonneg _)]
      simp
    have c2 : Continuous fun p : N × K => β (p.1.1 * g * p.2.1) := hc.comp (by fun_prop)
    simp only [e]
    rw [lintegral_lintegral_swap (f := fun (a : N) (k : K) =>
      (β (a.1 * g * k.1) : ℝ≥0∞)) c2.measurable.coe_nnreal_ennreal.aemeasurable]
    simp only [mul_assoc, hβ]
    simp
theorem l1_line (μ : Measure G) [SFinite μ] {b : G → ℂ} {w : ℝ → G → ℂ} {h : ℝ → ℂ} (hh : Integrable h)
    (hb : Continuous b) (hw : Continuous fun p : ℝ × G => w p.1 p.2) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hL : ∀ τ, ∫⁻ g, ‖b g * w τ g‖ₑ ∂μ ≤ K) (c : ℂ) :
    ∫⁻ g, ‖b g * (c * ∫ τ, h τ * w τ g)‖ₑ ∂μ ≤ ‖c‖ₑ * ((∫⁻ τ, ‖h τ‖ₑ) * K) :=
  have c1 : Continuous fun p : G × ℝ => b p.1 * w p.2 p.1 :=
    (hb.comp continuous_fst).mul (hw.comp continuous_swap)
  calc _ ≤ ∫⁻ g, ‖c‖ₑ * ∫⁻ τ, ‖h τ‖ₑ * ‖b g * w τ g‖ₑ ∂volume ∂μ := by
        refine lintegral_mono fun g => ?_
        dsimp only
        rw [mul_left_comm, enorm_mul, ← integral_const_mul]
        refine mul_le_mul_right ((enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)) _
        refine lintegral_congr fun τ => ?_
        rw [mul_left_comm, enorm_mul]
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ enorm_ne_top, lintegral_lintegral_swap
          (f := fun g τ => ‖h τ‖ₑ * ‖b g * w τ g‖ₑ)
          ((hh.1.enorm.comp_snd).mul c1.measurable.enorm.aemeasurable), ← lintegral_mul_const' _ _ hK]
        refine mul_le_mul_right (lintegral_mono fun τ => ?_) _
        dsimp only
        rw [lintegral_const_mul' _ _ enorm_ne_top]
        exact mul_le_mul_right (hL τ) _
end gen
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem exists_isFiniteAdelicBruhatFunction {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} (I : InputsAB ψ m) :
    ∃ β : FiniteAdelicSymplecticGroup F S0 n → ℝ, IsFiniteAdelicBruhatFunction β := by
  obtain ⟨β, hc, hβ⟩ := I.bruhat (FiniteAdelicSymplecticGroup F S0 n) (unipotentRadicalSp (wtB n) (Af F S0)) (unipotentRadicalSp_closed _) (haarAny _)
    inferInstance (I.meas.2.2.2.2.2.2.2.1 _ _ inferInstance)
  exact exists_rightInvariant_bruhat_function (K := Kf S0 n) _ hc hβ
theorem levelEquivariantL1Bounded_contour_integral {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} (I : InputsAB ψ m) {M : Mps ψ n} {b0 : ℝ}
    (hl : LocalL1NormBound ψ M b0) {P sg f Φ} {ς : ℝ} (hsg : sg = 1 ∨ sg = -1) (hς : b0 + n + 1 < ς)
    (hf : GlobSec M P b0 sg f) (hΦ : IsPureSchwartzTensor Φ) {β : FiniteAdelicSymplecticGroup F S0 n → ℝ} (hβ : IsFiniteAdelicBruhatFunction β) :
    ∃ (lv : Pf F S0 → ℕ) (K : ℝ≥0∞), (∀ᶠ v in cofinite, lv v = 0) ∧ K ≠ ⊤ ∧
      (∀ τ : ℝ, IsLevelEquivariantL1Bounded ψ β lv K (wF M Φ f (sg * ς + τ * Complex.I))) ∧
      ∀ h : ℝ → ℂ, Integrable h → ∃ K' ≠ ⊤, IsLevelEquivariantL1Bounded ψ β lv K' fun g =>
        (2 * Real.pi : ℂ)⁻¹ * ∫ τ : ℝ, h τ * wF M Φ f (sg * ς + τ * Complex.I) g := by
  have hς' : b0 + 1 < ς := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨lv, h0, hlv⟩ := AbstractUnfolding.wF_level hf hΦ I.meas.2.2.2.2.2.2.2.2
  obtain ⟨K, hK, hL⟩ := AbstractUnfolding.wF_L1 I.adelicIwasawaIntegration₂ hl hsg hς hf hΦ
  have hL := hL β ⟨hβ.1, hβ.2.1, hβ.2.2.2⟩
  have hre : ∀ τ : ℝ, b0 + 1 < (sg : ℝ) * ((sg : ℂ) * ς + τ * Complex.I).re := fun τ => by
    rwa [AbstractUnfolding.line_re hsg]
  refine ⟨lv, K, h0, hK, fun τ => ⟨hlv _ (hre τ), fun x hx g => AbstractUnfolding.wF_N hf hΦ (hre τ) hx g, hL τ⟩,
    fun h hh => ⟨‖(2 * Real.pi : ℂ)⁻¹‖ₑ * ((∫⁻ τ, ‖h τ‖ₑ) * K),
      ENNReal.mul_ne_top enorm_ne_top (ENNReal.mul_ne_top hh.2.ne hK), fun g k hk => ?_, fun x hx g => ?_, ?_⟩⟩
  · simp only [fun τ => hlv _ (hre τ) g k hk]
  · simp only [fun τ => AbstractUnfolding.wF_N hf hΦ (hre τ) hx g]
    rw [mul_left_comm, ← integral_const_mul (ψ.N _)]
    congr 2; ext τ; ring
  · exact l1_line _ (b := fun g => (β g : ℂ)) (w := fun τ g => wF M Φ f (sg * ς + τ * Complex.I) g) hh
      (Complex.continuous_ofReal.comp hβ.1) (AbstractUnfolding.wF_cont hf hΦ hsg hς') hK hL _
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {σ0 : Sigma0 F S0 n κ}
theorem w_formula {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} (I : InputsAB ψ m) : ∃ c : ℂ,
    ∀ (t : TestVec σ0) (β : FiniteAdelicSymplecticGroup F S0 n → ℝ) (wf : FiniteAdelicSymplecticGroup F S0 n → ℂ), IsFiniteAdelicBruhatFunction β →
    (∀ x ∈ unipotentRadicalSp (wtB n) (Af F S0), ∀ g, wf (x * g) = ψ.N ((1, x) : GA F S0 n) * wf g) → ∀ g : GA F S0 n,
    semilocalProductFunction (t.wre ψ) (t.wS ψ) g.1 * wf g.2 =
      ∫ x, mT2 t (fun y => c * ((β y : ℂ) * wf y)) (x.1⁻¹ * g) * ψ.N x.1 ∂m.ν := by
  have := m.q.1
  have := I.meas.2.1 _ m.ν this
  have := haar_inv_of_right m.ν
  obtain ⟨c, hc, h⟩ := integral_adelicUnipotentRadical_eq_prod (wtB n) m.ν
  refine ⟨(c : ℂ)⁻¹, fun t β wf hβ hw g => ?_⟩
  have h1 := h (fun w a => starRingEnd ℂ ((σ0.re w).co (t.u w) (t.u' w) (a * g.1.1 w)) *
      (ψ.re w (genericCharacterArg 2⁻¹ a))⁻¹) (fun v a => starRingEnd ℂ ((σ0.fin v).co (t.x v) (t.x' v) (a * g.1.2 v)) *
      (ψ.ψS v (genericCharacterArg 2⁻¹ a) : ℂ)⁻¹)
      fun a => (c : ℂ)⁻¹ * ((β (a * g.2) : ℂ) * wf (a * g.2)) * (ψ.N ((1, a) : GA F S0 n))⁻¹
  have h2 : ∫ a : unipotentRadicalSp (wtB n) (Af F S0), (c : ℂ)⁻¹ * ((β (a.1 * g.2) : ℂ) * wf (a.1 * g.2)) *
      (ψ.N ((1, a.1) : GA F S0 n))⁻¹ ∂haarAny _ = (c : ℂ)⁻¹ * wf g.2 := by
    have e (a : unipotentRadicalSp (wtB n) (Af F S0)) : (c : ℂ)⁻¹ * ((β (a.1 * g.2) : ℂ) * wf (a.1 * g.2)) *
        (ψ.N ((1, a.1) : GA F S0 n))⁻¹ = (c : ℂ)⁻¹ * wf g.2 * (β (a.1 * g.2) : ℂ) := by
      rw [hw _ a.2]; have := ψ.N_ne ((1, a.1) : GA F S0 n); field_simp
    have hc' : Continuous fun a : unipotentRadicalSp (wtB n) (Af F S0) => β (a.1 * g.2) :=
      hβ.1.comp (continuous_subtype_val.mul continuous_const)
    simp only [e]
    rw [integral_const_mul, integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun a => hβ.2.1 _) hc'.aestronglyMeasurable, hβ.2.2.2]
    simp
  rw [← integral_inv_eq_self]
  refine Eq.trans ?_ (h1.symm.trans (integral_congr_ae (ae_of_all _ fun x => ?_)))
  · have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [h2, semilocalProductFunction]
    simp only [TestVec.wre, TestVec.wS, dif_pos (g.1.1 _).2, dif_pos (g.1.2 _).2, Subtype.coe_eta]
    field_simp
  · show _ = mT2 t _ ((x.1⁻¹)⁻¹ * g) * ψ.N x.1⁻¹
    rw [inv_inv, ψ.N_inv x.2, mT2, mR_eq_prod_conj_co]
    simp only [GlobalAddCharacter.N, Finset.prod_mul_distrib, Finset.prod_inv_distrib, Prod.fst_mul, Prod.snd_mul,
      Pi.mul_apply, Prod.fst_one, Prod.snd_one, Pi.one_apply, genericCharacterArg_one, GlobalAddCharacter.re_zero,
      AddChar.map_zero_eq_one, Circle.coe_one, Finset.prod_const_one, one_mul, mul_inv]
    ring
theorem integral_unipotent_tensor_eq_zero {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} (I : InputsAB ψ m) (hn : 1 ≤ n) (hκ : (n : ℝ) < κ)
    (t : TestVec σ0) (φ : FiniteAdelicSymplecticGroup F S0 n → ℂ) {U} (hU : U ∈ 𝒩G S0 n) (ν : Measure U) [ν.IsHaarMeasure]
    (x y : GA F S0 n) : ∫ u, mT2 t φ (x * u.1 * y) ∂ν = 0 := by
  obtain ⟨j, h1, h2, rfl⟩ := hU
  obtain ⟨c, -, h⟩ := integral_adelicUnipotentRadical_eq_prod (maximalParabolicWeight n j) ν
  have h3 := h (fun w a => starRingEnd ℂ ((σ0.re w).co (t.u w) (t.u' w) (x.1.1 w * a * y.1.1 w)))
    (fun v a => starRingEnd ℂ ((σ0.fin v).co (t.x v) (t.x' v) (x.1.2 v * a * y.1.2 v)))
    fun a => φ (x.2 * a * y.2)
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have h4 : ∫ a : unipotentRadicalSp (maximalParabolicWeight n j) ℝ, (σ0.re w).co (t.u w) (t.u' w) (x.1.1 w * a.1 * y.1.1 w)
      ∂haarAny _ = 0 := by
    exact (I.hccusp (σ0.re w) (haarAny _) inferInstance
      (fun _ _ a b => WhittakerL2Bounds.co_re_int I.xi hn hκ σ0 w a b _) _ _ (t.hu w).1 (t.hu w).2 j h1 h2
      _ inferInstance _ _).2
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun u => ?_)) (h3.trans ?_)
  · show mT2 t φ _ = _
    rw [mT2, mR_eq_prod_conj_co]; rfl
  · rw [Finset.prod_eq_zero (Finset.mem_univ w) (by rw [integral_conj, h4, map_zero])]
    simp
theorem rep_re {σ : URep (Sp n ℝ)} {u : σ.E} {α : Sp n ℝ → ℂ} (hα : SmoothC α)
    (h : ∫ g, α g • σ.ρ g u ∂haarAny _ = u) (u' : σ.E) (g : Sp n ℝ) :
    ∫ x, starRingEnd ℂ (α x) * starRingEnd ℂ (σ.co u u' (g * x)) ∂haarAny _ =
      starRingEnd ℂ (σ.co u u' g) := by
  have hi : Integrable (fun g => α g • σ.ρ g u) (haarAny _) :=
    (hα.cont'.smul (σ.cont u)).integrable_of_hasCompactSupport hα.1.smul_right
  have := ((innerSL ℂ u').comp (σ.ρ g).toContinuousLinearEquiv.toContinuousLinearMap).integral_comp_comm hi
  rw [h] at this
  simp only [← map_mul, integral_conj]
  congr 1
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) this
  simp [URep.co]
theorem rep_ind {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] {J : Subgroup H} (ho : IsOpen (J : Set H)) {f : H → ℂ} {g : H}
    (hf : ∀ k ∈ J, f (g * k) = f g) :
    ∫ x, (J : Set H).indicator 1 x * f (g * x) ∂haarAny H = (haarAny H).real J * f g := by
  have : (fun x => (J : Set H).indicator 1 x * f (g * x)) = (J : Set H).indicator fun _ => f g := by
    ext x
    by_cases hx : x ∈ (J : Set H)
    · simp [hx, hf x hx]
    · simp [hx]
  rw [this, integral_indicator_const _ ho.measurableSet, Complex.real_smul]
theorem vol_ne {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] {J : Subgroup H} (ho : IsOpen (J : Set H))
    (hc : IsCompact (J : Set H)) : (((haarAny H).real J : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2
    ⟨(ho.measure_pos _ ⟨1, J.one_mem⟩).ne', hc.measure_lt_top.ne⟩)
theorem exists_test_function_reproducing_tensor {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} (I : InputsAB ψ m) (sm : KFiniteVectorsSmooth₂ F n) (t : TestVec σ0)
    {lv : Pf F S0 → ℕ} (hlv : ∀ᶠ v in cofinite, lv v = 0) : ∃ (α : GA F S0 n → ℂ) (c : ℂ), IsAdelicTestFunction α ∧
    ∀ φ : FiniteAdelicSymplecticGroup F S0 n → ℂ, (∀ g, ∀ k ∈ KfG S0 n lv, φ (g * k) = φ g) → ∀ g,
      mT2 t φ g = ∫ x, c * α x * mT2 t φ (g * x) ∂m.μ := by
  have := m.haar
  obtain ⟨c, hc, h⟩ := tri_integral m.μ
  choose a ha ha' using fun w => (I.kFinite₂ (σ0.re w) (t.u w) (t.hu w).1).2 (haarAny _) inferInstance
  choose l hl using fun v : S0 => exists_Kvc (((sm v.1 (σ0.fin v) (t.x v)).1 (t.hx v).1).mem_nhds
    (show (σ0.fin v).ρ 1 (t.x v) = t.x v by simp))
  set J : Subgroup (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n) :=
    (Subgroup.pi Set.univ fun v : S0 => Kvc n v.1 (l v)).prod (KfG S0 n lv) with hJ
  have hJ' : (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)) =
      (Set.univ.pi fun v : S0 => (Kvc n v.1 (l v) : Set _)) ×ˢ (KfG S0 n lv : Set _) := rfl
  set d : ℂ := c * ((∏ v : S0, (((haarAny _).real (Kvc n v.1 (l v) : Set (Sp n (Fv F v.1))) : ℝ) : ℂ)) *
    ((haarAny _).real (KfG S0 n lv : Set (FiniteAdelicSymplecticGroup F S0 n)) : ℝ)) with hd
  have hd0 : d ≠ 0 := mul_ne_zero (by exact_mod_cast hc.ne') (mul_ne_zero
    (Finset.prod_ne_zero_iff.2 fun v _ => vol_ne (Kvc_open _) (Kvc_compact _))
    (vol_ne (isOpen_adelicCongruenceSp hlv) (isCompact_adelicCongruenceSp _)))
  refine ⟨fun g => (∏ w, starRingEnd ℂ (a w (g.1.1 w))) * (J : Set _).indicator 1 (g.1.2, g.2), d⁻¹,
    ⟨fun w g => starRingEnd ℂ (a w g), J, fun w => (ha w).conj', ?_, ?_, fun _ => rfl⟩, fun φ hφ g => ?_⟩
  · rw [hJ']
    exact (isOpen_set_pi Set.finite_univ fun v _ => Kvc_open _).prod (isOpen_adelicCongruenceSp hlv)
  · rw [hJ']
    exact (isCompact_univ_pi fun v => Kvc_compact _).prod (isCompact_adelicCongruenceSp _)
  have h1 := h (fun w x => starRingEnd ℂ (a w x) * starRingEnd ℂ ((σ0.re w).co (t.u w) (t.u' w) (g.1.1 w * x)))
    (fun v x => (Kvc n v.1 (l v) : Set _).indicator 1 x *
      starRingEnd ℂ ((σ0.fin v).co (t.x v) (t.x' v) (g.1.2 v * x)))
    fun x => (KfG S0 n lv : Set _).indicator 1 x * φ (g.2 * x)
  have h2 (v : S0) := rep_ind (Kvc_open (l v)) (g := g.1.2 v)
    (f := fun y => starRingEnd ℂ ((σ0.fin v).co (t.x v) (t.x' v) y)) fun k hk => by
      have : (σ0.fin v).ρ k (t.x v) = t.x v := hl v k hk
      simp [URep.co, this]
  simp only [rep_re (ha _) (ha' _), h2, rep_ind (isOpen_adelicCongruenceSp hlv) (hφ g.2)] at h1
  simp only [mul_assoc d⁻¹]
  rw [integral_const_mul, eq_inv_mul_iff_mul_eq₀ hd0]
  refine Eq.trans ?_ (h1.symm.trans (integral_congr_ae (ae_of_all _ fun x => ?_)))
  · rw [hd, mT2, mR_eq_prod_conj_co, Finset.prod_mul_distrib]; ring
  · have e : (J : Set _).indicator (1 : GS F S0 n × FiniteAdelicSymplecticGroup F S0 n → ℂ) (x.1.2, x.2) =
        (∏ v : S0, (Kvc n v.1 (l v) : Set _).indicator 1 (x.1.2 v)) *
          (KfG S0 n lv : Set _).indicator 1 x.2 := by
      by_cases hx : (x.1.2, x.2) ∈ (J : Set _)
      · have a1 : x.2 ∈ (KfG S0 n lv : Set _) := hx.2
        have a2 (v : S0) : x.1.2 v ∈ (Kvc n v.1 (l v) : Set _) := hx.1 v trivial
        simp only [Set.indicator_of_mem hx, Set.indicator_of_mem a1, Set.indicator_of_mem (a2 _)]
        simp
      · rw [Set.indicator_of_notMem hx]
        by_cases h2 : x.2 ∈ (KfG S0 n lv : Set _)
        · obtain ⟨v, hv⟩ : ∃ v : S0, x.1.2 v ∉ (Kvc n v.1 (l v) : Set _) :=
            not_forall.1 fun h' => hx ⟨fun v _ => h' v, h2⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ v) (Set.indicator_of_notMem hv _), zero_mul]
        · rw [Set.indicator_of_notMem h2, mul_zero]
    show _ = _ * _ * mT2 t φ (g * x)
    rw [e, mT2, mR_eq_prod_conj_co]
    simp only [Finset.prod_mul_distrib, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
    ring
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.PoincareSeriesBound
open AdelicSymplecticBasics AbstractUnfolding
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {σ0 : Sigma0 F S0 n κ} {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n}
theorem repsOf' {Rp : Set (Sp n F)} (h : IsRepsN Rp) :
    RepsOf (ΓG S0 n) (adelicUnipotentRadicalSp S0 (wtB n)) fun γ : Rp => ιG S0 γ.1 := by
  refine ⟨fun γ => mem_ΓG.2 ⟨_, rfl⟩, fun g hg => ?_⟩
  obtain ⟨γ, rfl⟩ := mem_ΓG.1 hg
  obtain ⟨r, ⟨h1, x, hx, e⟩, hu⟩ := h γ
  simp only [← ιG_inv, ← ιG_mul, rationalEmbedding_mem_adelicUnipotentRadicalSp]
  exact ⟨⟨r, h1⟩, by simpa [e] using hx, fun r' hr' => Subtype.ext (hu _ ⟨r'.2, _, hr', by simp⟩)⟩
theorem count (h : StCount (F := F) S0 n) {Ω : Set (GA F S0 n)} (hΩ : IsCompact Ω) : ∃ C r : ℝ, 0 ≤ C ∧
    ∀ g y : GA F S0 n, ∑' γ : ΓG S0 n, {y | g⁻¹ * y ∈ Ω}.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1⁻¹ * y) ≤
      ENNReal.ofReal (C * |(1 + htA g) ^ r|) := by
  obtain ⟨C, r, h⟩ := h Ω hΩ
  refine ⟨|C|, r, abs_nonneg _, fun g y => ?_⟩
  let e : Sp n F ≃ ΓG S0 n := Equiv.ofBijective (fun γ => ⟨ιG S0 γ⁻¹, mem_ΓG.2 ⟨_, rfl⟩⟩)
    ⟨fun a b e => inv_injective (ιG_injective (congrArg Subtype.val e)), fun γ => by
      obtain ⟨a, ha⟩ := mem_ΓG.1 γ.2
      exact ⟨a⁻¹, Subtype.ext (by simpa using ha)⟩⟩
  rw [← e.tsum_eq]
  have : ∀ γ, {y | g⁻¹ * y ∈ Ω}.indicator (fun _ => (1 : ℝ≥0∞)) ((e γ).1⁻¹ * y) =
      {γ : Sp n F | g⁻¹ * ιG S0 γ * y ∈ Ω}.indicator (fun _ => 1) γ := fun γ => by
    show Set.indicator _ _ ((ιG S0 γ⁻¹)⁻¹ * y) = _
    rw [ιG_inv, inv_inv]
    exact Set.indicator_eq_indicator (by rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, mul_assoc]) rfl
  simp only [this]
  rw [← tsum_subtype, ENNReal.tsum_set_one, ← (h g y).1.cast_ncard_eq, ENat.toENNReal_coe,
    ← ENNReal.ofReal_natCast, ← abs_mul]
  exact ENNReal.ofReal_le_ofReal ((h g y).2.trans (le_abs_self _))
theorem htA_nonneg (g : GA F S0 n) : 0 ≤ htA g :=
  mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (finprod_nonneg fun _ => norm_nonneg _)
theorem continuous_of_isLevelEquivariantL1Bounded {β : FiniteAdelicSymplecticGroup F S0 n → ℝ} {lv K wf} (h : IsLevelEquivariantL1Bounded ψ β lv K wf) (hlv : ∀ᶠ v in cofinite, lv v = 0) :
    Continuous wf :=
  (smooth_iff_exists_open_subgroup.2 ⟨KfG S0 n lv, isOpen_adelicCongruenceSp hlv, fun j hj => funext fun g => h.1 g j hj⟩).isLocallyConstant.continuous
theorem core (I : InputsAB ψ m) (hn : 1 ≤ n) (hκ : (n : ℝ) < κ) (sm : KFiniteVectorsSmooth₂ F n) (cnt : StCount (F := F) S0 n)
    (t : TestVec σ0) (ht : Integrable t.mR (haarAny (SAdicSymplecticGroup F S0 n))) {β : FiniteAdelicSymplecticGroup F S0 n → ℝ} (hβ : IsFiniteAdelicBruhatFunction β)
    {lv : Pf F S0 → ℕ} (hlv : ∀ᶠ v in cofinite, lv v = 0) :
    ∃ (𝔐 : (FiniteAdelicSymplecticGroup F S0 n → ℂ) → GA F S0 n → ℂ) (α : GA F S0 n → ℂ) (c : ℂ), IsAdelicTestFunction α ∧
    (∀ K wf, IsLevelEquivariantL1Bounded ψ β lv K wf → Measurable (𝔐 wf) ∧ (∀ g, 𝔐 wf g = ∫ x, c * α x * 𝔐 wf (g * x) ∂m.μ) ∧
      (∀ g, semilocalProductFunction (t.wre ψ) (t.wS ψ) g.1 * wf g.2 = wN m.ν (fun x => ψ.N x.1) (𝔐 wf) g) ∧
      ∀ U ∈ 𝒩G S0 n, ∀ ν : Measure U, ν.IsHaarMeasure → ∀ x y, ∫ u, 𝔐 wf (x * u.1 * y) ∂ν = 0) ∧
    ∀ V, IsCompact V → ∃ (C r : ℝ) (B : ℝ≥0∞), B ≠ ∞ ∧ 0 ≤ C ∧ ∀ K wf, IsLevelEquivariantL1Bounded ψ β lv K wf → ∀ g0,
      ∃ Mj : ΓG S0 n → ℝ≥0∞, ∑' γ, Mj γ ≤ B * K * ENNReal.ofReal (C * (1 + htA g0) ^ r) ∧
        ∀ g, g0⁻¹ * g ∈ V → ∀ γ : ΓG S0 n, bP m.ν m.E (𝔐 wf) (γ.1 * g) ≤ Mj γ := by
  have := m.haar
  have := m.q.1
  have := I.meas.2.1 _ m.ν m.q.1
  have := haar_inv_of_right m.ν
  obtain ⟨c0, h0⟩ := w_formula (σ0 := σ0) I
  obtain ⟨α, c, hα, h1⟩ := exists_test_function_reproducing_tensor I sm t hlv
  obtain ⟨c2, hc2, h2⟩ := exists_lintegral_enorm_tensor_eq_mul m t ht
  obtain ⟨mα, Ω, c3, hΩ, hc3, h3⟩ := hα.bd
  have hφ {K wf} (h : IsLevelEquivariantL1Bounded ψ β lv K wf) : Measurable fun y => c0 * ((β y : ℂ) * wf y) :=
    (continuous_const.mul ((Complex.continuous_ofReal.comp hβ.1).mul (continuous_of_isLevelEquivariantL1Bounded h hlv))).measurable
  have hM {K wf} (h : IsLevelEquivariantL1Bounded ψ β lv K wf) : Measurable (mT2 t fun y => c0 * ((β y : ℂ) * wf y)) :=
    ((continuous_mR t).measurable.comp measurable_fst).mul ((hφ h).comp measurable_snd)
  have hR {K wf} (h : IsLevelEquivariantL1Bounded ψ β lv K wf) := h1 (fun y => c0 * ((β y : ℂ) * wf y)) fun g k hk => by
    rw [h.1 g k hk, hβ.2.2.1 g k (mem_Kf.2 (mem_adelicCongruenceSp_zero_iff.1 (antitone_adelicCongruenceSp zero_le hk)))]
  refine ⟨fun wf => mT2 t fun y => c0 * ((β y : ℂ) * wf y), α, c, hα, fun K wf h =>
    ⟨hM h, hR h, h0 t β wf hβ h.2.1, fun U hU ν hν => integral_unipotent_tensor_eq_zero I hn hκ t _ hU ν⟩, fun V hV => ?_⟩
  obtain ⟨C, r, hC, h4⟩ := count cnt (hV.mul hΩ)
  refine ⟨C, r, ‖c‖ₑ * c3 * c2 * ‖c0‖ₑ, by finiteness, hC, fun K wf h g0 => ?_⟩
  obtain ⟨Mj, e1, e2⟩ := exists_summable_majorant (Γ := ΓG S0 n) (μ := m.μ) (Ω := Ω) (c := ‖c‖ₑ * c3) m.q.2.2.1 (hM h)
    (mα.const_mul c) (hR h) (fun x => by
      rw [enorm_mul, Set.indicator_mul_right Ω (fun _ => ‖c‖ₑ) fun _ => c3]
      exact mul_le_mul_right (h3 x) _)
    ((hV.mul hΩ).isClosed.preimage (continuous_const_mul g0⁻¹)).measurableSet (h4 g0)
  refine ⟨Mj, e1.trans ?_, fun g hg => e2 g fun x hx => ?_⟩
  · rw [h2 _ (hφ h), abs_of_nonneg (Real.rpow_nonneg (by linarith [htA_nonneg g0]) _)]
    simp only [enorm_mul c0]
    rw [lintegral_const_mul' _ _ enorm_ne_top]
    calc _ ≤ ‖c‖ₑ * c3 * (ENNReal.ofReal (C * (1 + htA g0) ^ r) * (c2 * (‖c0‖ₑ * K))) := by
          gcongr; exact h.2.2
      _ = _ := by ring
  · rw [Set.mem_preimage, ← mul_assoc]; exact Set.mul_mem_mul hg hx
theorem enorm_le_toReal {z : ℂ} {a : ℝ≥0∞} (h : ‖z‖ₑ ≤ a) (ha : a ≠ ∞) : ‖z‖ ≤ a.toReal := by
  rw [← toReal_enorm]; exact ENNReal.toReal_mono ha h
end SymplecticTransfer.PoincareSeriesBound
namespace SymplecticTransfer
open AdelicSymplecticBasics AbstractUnfolding PoincareSeriesBound
theorem t35 : UniformBoundObligation := by
  intro F _ _ _ S0 n κ ψ m σ0 hn I M b0 sm cnt h34 hl hκ t P sg f Φ ς Rp hsg hς hf hΦ hRp
  have := m.haar
  have := m.q.1
  have := I.meas.2.1 _ m.ν m.q.1
  have := haar_inv_of_right m.ν
  obtain ⟨-, -, wc, ht, -⟩ := h34 hκ t
  obtain ⟨β, hβ⟩ := exists_isFiniteAdelicBruhatFunction I
  obtain ⟨lv, K, hlv, hK, gτ, gh⟩ := levelEquivariantL1Bounded_contour_integral I hl hsg hς hf hΦ hβ
  obtain ⟨𝔐, α, c, hα, h1, h2⟩ := core I hn hκ sm cnt t ht hβ hlv
  have hr := repsOf' (S0 := S0) hRp
  have χ1 : ∀ x : adelicUnipotentRadicalSp S0 (wtB n), ‖ψ.N x.1‖ = 1 := fun x => ψ.N_norm _
  have χm : Measurable fun x : adelicUnipotentRadicalSp (F := F) S0 (wtB n) => ψ.N x.1 :=
    (ψ.N_cont.comp continuous_subtype_val).measurable
  have loc (g0 : GA F S0 n) : ∃ U ∈ 𝓝 g0, ∃ B ≠ ∞, ∀ K wf, IsLevelEquivariantL1Bounded ψ β lv K wf → ∃ M' : Rp → ℝ≥0∞,
      ∑' i, M' i ≤ B * K ∧ ∀ g ∈ U, ∀ i : Rp, ‖semilocalProductFunction (t.wre ψ) (t.wS ψ) (ιG S0 i.1 * g).1 *
        wf (ιG S0 i.1 * g).2‖ₑ ≤ M' i := by
    obtain ⟨V, hV, hV1⟩ := exists_compact_mem_nhds (1 : GA F S0 n)
    obtain ⟨C, r, B, hB, -, h3⟩ := h2 V hV
    refine ⟨{g | g0⁻¹ * g ∈ V}, (continuous_const_mul g0⁻¹).continuousAt (by simpa using hV1),
      B * ENNReal.ofReal (C * (1 + htA g0) ^ r), by finiteness, fun K wf h => ?_⟩
    obtain ⟨Mj, e1, e2⟩ := h3 K wf h g0
    obtain ⟨M', e3, e4⟩ := exists_majorant_wN (m := 𝔐 wf) m.q.2.1 χ1 hr Mj
    refine ⟨M', by rw [e3, mul_right_comm]; exact e1, fun g hg i => ?_⟩
    rw [(h1 K wf h).2.2.1]
    exact e4 g (e2 g hg) i
  refine ⟨fun g0 => ?_, fun h hh => ?_⟩
  · obtain ⟨U, hU, B, hB, h3⟩ := loc g0
    refine ⟨U, hU, (B * K).toReal, fun τ g hg s => ?_⟩
    obtain ⟨M', e1, e2⟩ := h3 K _ (gτ τ)
    have : ‖((∑ γ ∈ s, ‖globalProductFunction t M Φ f (sg * ς + τ * Complex.I) (ιG S0 γ.1 * g)‖ : ℝ) : ℂ)‖ₑ ≤ B * K := by
      rw [Complex.ofReal_sum]
      refine (enorm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_)
        ((ENNReal.sum_le_tsum s).trans e1))
      refine le_trans (le_of_eq ?_) (e2 g hg i)
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, norm_norm]; rfl
    have := enorm_le_toReal this (by finiteness)
    rw [Complex.norm_real] at this
    exact (le_abs_self _).trans this
  obtain ⟨K', hK', gw⟩ := gh h hh
  set wf : FiniteAdelicSymplecticGroup F S0 n → ℂ := fun g =>
    (2 * Real.pi : ℂ)⁻¹ * ∫ τ : ℝ, h τ * wF M Φ f (sg * ς + τ * Complex.I) g with hwf
  have ew : wInt t M Φ f sg ς h = fun g => semilocalProductFunction (t.wre ψ) (t.wS ψ) g.1 * wf g.2 := by
    funext g
    simp only [wInt, globalProductFunction, hwf, mul_left_comm (h _), integral_const_mul]
    ring
  rw [ew]
  set w : GA F S0 n → ℂ := fun g => semilocalProductFunction (t.wre ψ) (t.wS ψ) g.1 * wf g.2 with hw
  have wcont : Continuous w := (wc.comp continuous_fst).mul ((continuous_of_isLevelEquivariantL1Bounded gw hlv).comp continuous_snd)
  have loc' (g0 : GA F S0 n) : ∃ U ∈ 𝓝 g0, ∃ u : Rp → ℝ, Summable u ∧
      ∀ i : Rp, ∀ g ∈ U, ‖w (ιG S0 i.1 * g)‖ ≤ u i := by
    obtain ⟨U, hU, B, hB, h3⟩ := loc g0
    obtain ⟨M', e1, e2⟩ := h3 K' _ gw
    have e3 : ∑' i, M' i ≠ ∞ := ne_top_of_le_ne_top (by finiteness) e1
    exact ⟨U, hU, _, ENNReal.summable_toReal e3, fun i g hg =>
      enorm_le_toReal (e2 g hg i) (ENNReal.ne_top_of_tsum_ne_top e3 i)⟩
  refine ⟨⟨fun g => ∑' γ : Rp, ‖w (ιG S0 γ.1 * g)‖, fun u hu g0 => ?_⟩, ?_⟩
  · obtain ⟨U, hU, u', e1, e2⟩ := loc' g0
    exact ⟨U, hU, tendstoUniformlyOn_tsum (f := fun (i : Rp) g => ‖w (ιG S0 i.1 * g)‖) e1
      (fun i g hg => by rw [norm_norm]; exact e2 i g hg) u hu⟩
  have Ac : Continuous (poincareSeries Rp w) := continuous_iff_continuousAt.2 fun g0 => by
    obtain ⟨U, hU, u', e1, e2⟩ := loc' g0
    exact (continuousOn_tsum (f := fun (i : Rp) g => w (ιG S0 i.1 * g))
      (fun i => (wcont.comp (continuous_const_mul _)).continuousOn) e1 e2).continuousAt hU
  obtain ⟨mM, rep, wf', cu⟩ := h1 K' wf gw
  have Ub (V) (hV : IsCompact V) : ∃ (C r : ℝ) (B : ℝ≥0∞), B ≠ ∞ ∧ 0 ≤ C ∧ ∀ g0 g, g0⁻¹ * g ∈ V →
      UP (ΓG S0 n) m.ν m.E (𝔐 wf) g ≤ B * ENNReal.ofReal (C * (1 + htA g0) ^ r) := by
    obtain ⟨C, r, B, hB, hC, h3⟩ := h2 V hV
    refine ⟨C, r, B * K', by finiteness, hC, fun g0 g hg => ?_⟩
    obtain ⟨Mj, e1, e2⟩ := h3 K' wf gw g0
    exact (ENNReal.tsum_le_tsum (e2 g hg)).trans e1
  obtain ⟨C, r, B, hB, hC, U1⟩ := Ub {1} isCompact_singleton
  have U2 (g) := U1 g g (by simp)
  have eA : poincareSeries Rp w = fun g => ∑' γ : ΓG S0 n, bC m.ν m.E (fun x => ψ.N x.1) (𝔐 wf) (γ.1 * g) := by
    funext g
    rw [← A_eq m.q.2.1 hr mM χm χ1 (fun δ hδ x => by
      rw [Subgroup.coe_mul, ψ.N_mul δ.2 x.2, ψ.N_Γ hδ, one_mul])
      (ne_top_of_le_ne_top (by finiteness) (U2 g))]
    exact tsum_congr fun i => wf' _
  have AΓ : ∀ γ ∈ ΓG S0 n, ∀ g, poincareSeries Rp w (γ * g) = poincareSeries Rp w g := fun γ hγ g => by
    rw [eA]
    refine (tsum_congr fun δ => ?_).trans ((Equiv.mulRight (⟨γ, hγ⟩ : ΓG S0 n)).tsum_eq _)
    rw [← mul_assoc]; rfl
  have Acu : Cuspidal (ΓG S0 n) (𝒩G S0 n) (poincareSeries Rp w) := fun U hU ν E q g => by
    have := q.1
    have : LocallyCompactSpace U := by obtain ⟨j, -, -, rfl⟩ := hU; infer_instance
    obtain ⟨K0, hK0, hE⟩ := q.2.2.2
    obtain ⟨C, r, B, hB, -, h3⟩ := Ub _ (hK0.image (f := fun u : U => u.1 * g) (by fun_prop))
    rw [eA]
    refine A_cusp q.2.1 mM χm χ1 (cu U hU ν q.1) (ne_top_of_le_ne_top ?_ (lintegral_mono_ae
      ((ae_restrict_mem₀ q.2.1.nullMeasurableSet).mono fun u hu => h3 1 _ ⟨u, hE hu, by simp⟩)))
    rw [lintegral_const, Measure.restrict_apply_univ, q.2.2.1]
    finiteness
  have Amod : Moderate (poincareSeries Rp w) := by
    refine ⟨B.toReal * C, r, fun g => ?_⟩
    rw [eA]
    refine (enorm_le_toReal (enorm_tsum_le_tsum_enorm.trans ((ENNReal.tsum_le_tsum fun γ =>
      enorm_bC_le_bP χ1 _).trans (U2 g))) (by finiteness)).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC
      (Real.rpow_nonneg (by linarith [htA_nonneg g]) _)), mul_assoc]
  obtain ⟨C', hC'⟩ := I.bdd _ α Ac AΓ Acu Amod hα
  obtain ⟨mα, Ω, c3, hΩ, hc3, h3⟩ := hα.bd
  obtain ⟨C1, r1, B1, hB1, -, U3⟩ := Ub Ω hΩ
  have Arep (g) : poincareSeries Rp w g = c * ∫ x, α x * poincareSeries Rp w (g * x) ∂m.μ := by
    rw [eA, ← integral_const_mul]
    simp only [← mul_assoc c]
    refine A_rep mM (mα.const_mul c) rep χm χ1 (ne_top_of_le_ne_top ?_ (lintegral_mono (g :=
      Ω.indicator fun _ => ‖c‖ₑ * c3 * (B1 * ENNReal.ofReal (C1 * (1 + htA g) ^ r1))) fun x => ?_))
    · rw [lintegral_indicator_const hΩ.measurableSet]
      have := hΩ.measure_ne_top (μ := m.μ)
      finiteness
    · have := h3 x
      by_cases hx : x ∈ Ω
      · rw [Set.indicator_of_mem hx] at this ⊢
        rw [enorm_mul]
        gcongr
        exact U3 g _ (by simpa using hx)
      · rw [Set.indicator_of_notMem hx] at this
        simp [le_zero_iff.1 this]
  have : IsFiniteMeasure (m.μ.restrict m.D) := ⟨by simpa using I.meas.2.2.1⟩
  refine ⟨Ac, AΓ, MemLp.of_bound Ac.aestronglyMeasurable (‖c‖ * C') (ae_of_all _ fun g => ?_), Acu⟩
  rw [Arep, norm_mul]
  exact mul_le_mul_of_nonneg_left (hC' g) (norm_nonneg _)
end SymplecticTransfer
end
end
