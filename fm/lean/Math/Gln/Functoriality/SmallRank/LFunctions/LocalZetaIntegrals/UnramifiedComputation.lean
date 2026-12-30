import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.LaurentMatrices
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.CompactIntegration
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.ConeSum
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LC
open AdelicSymplecticBasics
theorem hc_mul {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℂ} (y : ι → ℂ) (k : ℤ) :
    hc (fun i => c * y i) k = c ^ k * hc y k := by
  unfold hc
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp only [Int.toNat_natCast, MvPolynomial.hsymm, map_sum, map_multiset_prod, Multiset.map_map,
      Function.comp_def, MvPolynomial.eval_X, Finset.mul_sum, zpow_natCast]
    exact Finset.sum_congr rfl fun s _ => by simp [Multiset.prod_map_mul]
  · simp
theorem zpow_sum' {ι : Type} {c : ℂ} (h : c ≠ 0) (s : Finset ι) (k : ι → ℤ) :
    c ^ ∑ i ∈ s, k i = ∏ i ∈ s, c ^ k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ h, ih]
theorem schur_mul {n : ℕ} {c : ℂ} (h : c ≠ 0) (μ : Fin n → ℤ) (y : Fin n → ℂ) :
    schur μ (fun i => c * y i) = c ^ (∑ i, μ i) * schur μ y := by
  have : (Matrix.of fun i j : Fin n => hc (fun i => c * y i) (μ i - lastZ μ - i + j)) =
      Matrix.of fun i j => c ^ (μ i - lastZ μ - i) * (Matrix.of fun i j : Fin n => c ^ (j : ℤ) *
        (Matrix.of fun i j : Fin n => hc y (μ i - lastZ μ - i + j)) i j) i j := by
    ext i j; simp [hc_mul, zpow_add₀ h, mul_assoc]
  rw [schur, this, det_mul_column, det_mul_row, schur, Finset.prod_mul_distrib, mul_zpow,
    ← Finset.prod_zpow fun _ => c, ← zpow_sum' h, ← zpow_sum' h, ← zpow_sum' h]
  have e : ∑ i, μ i = ∑ _i : Fin n, lastZ μ + ∑ i, (μ i - lastZ μ - i) + ∑ i : Fin n, (i : ℤ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, zpow_add₀ h, zpow_add₀ h]; ring
theorem schur_zero {n : ℕ} (y : Fin n → ℂ) : schur 0 y = 1 := by
  have l : lastZ (0 : Fin n → ℤ) = 0 := by simp [lastZ]
  rw [schur, l, det_of_isUpperTriangular fun i j (h : j < i) => by
    have : ¬ i ≤ j := not_le.2 h
    simp [hc, this]]
  simp [hc]
theorem laurent_zpow {σ : Type} [Fintype σ] {q : ℝ} {G : (σ → ℂ) → ℂ} (h : Laurent q G)
    (h' : Laurent q fun z => (G z)⁻¹) (k : ℤ) : Laurent q fun z => G z ^ k := by
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using h.pow k
  · simpa using h'.pow k
theorem laurent_schur {σ : Type} [Fintype σ] {q : ℝ} {n : ℕ} {y : (σ → ℂ) → Fin n → ℂ}
    (h : ∀ i, Laurent q fun z => y z i) (h' : ∀ i, Laurent q fun z => (y z i)⁻¹) (μ) :
    Laurent q fun z => schur μ (y z) := by
  refine (laurent_zpow (laurent_finset_prod₂ _ fun i _ => h i) (by simpa using laurent_finset_prod₂ _ fun i _ => h' i) _).mul
    (IsLaurentMatrix.det fun i j => ?_)
  simp only [of_apply, hc]
  split_ifs
  · generalize MvPolynomial.hsymm (Fin n) ℂ _ = P
    induction P using MvPolynomial.induction_on with
    | C a => simpa using Laurent.const a
    | add p p' a b => simpa using a.add b
    | mul_X p i a => simpa using a.mul (h i)
  · exact Laurent.const 0
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
theorem ly (𝔣 : Fam n v) (χ : 𝔣.Z) (μ) : Laurent (qv v) fun z => schur μ (𝔣.y χ z) :=
  laurent_schur (fun i => (Laurent.const _).mul (by
    simpa [powerPoint, Complex.cpow_neg] using Laurent.inv_var (one_lt_residueCard₇ v) (𝔣.β.blk i))) (fun i => by
    simpa [Fam.y, powerPoint, Complex.cpow_neg] using
      (Laurent.poly (q := qv v) (MvPolynomial.X (𝔣.β.blk i))).mul (Laurent.const (χ (𝔣.β.blk i))⁻¹)) μ
theorem IsCasselmanShalika.t {y} {W : GL (Fin n) (Fv F v) → ℂ} (h : IsCasselmanShalika ψ y W) (μ) :
    W (tμ n v μ) = if Antitone μ then (δnh v μ : ℂ) * schur μ y else 0 := by
  simpa using h 1 μ 1 (one_mem _) UniT.one
theorem stCSd (𝔣 : Fam n v) : DualCasselmanShalikaLaurent 𝔣 ψ := by
  intro _ hd
  refine ⟨fun y W hy h => ⟨⟨?_, fun k hk => funext fun g => ?_⟩, fun u μ k hk hu => ?_⟩,
    fun χ W' hχ h => ⟨fun a => ?_, fun z s a => ?_⟩⟩
  · have := IsCasselmanShalika.t h 0
    simpa [schur_zero, δnh, show Antitone (0 : Fin n → ℤ) from antitone_const] using this
  · obtain ⟨u, μ, k', hk', hu, rfl⟩ := iwasawa_GL g
    rw [rightTranslate_apply₂, mul_assoc _ k', h u μ _ (mul_mem hk' hk) hu, h u μ _ hk' hu]
  · have e : dSign n _ * starGL (u * tμ n v μ * k) = dSign n _ * starGL u * (dSign n _)⁻¹ *
        tμ n v (fun i => -μ i.rev) * (dSign n _ * starGL k) := by
      have : dSign n (Fv F v) * tμ n v (fun i => -μ i.rev) = tμ n v (fun i => -μ i.rev) * dSign n _ :=
        diagonalGL_comm₂ _ _
      simp only [starGL_mul, starGL_tμ, mul_assoc]
      rw [← mul_assoc (tμ _ _ _), ← this]; simp [mul_assoc]
    rw [dualWhittaker₂, e, h _ _ _ (mul_mem dSign_mem_integralGLSubgroup (starGL_mem_integralGLSubgroup.2 hk)) 
      (show UniT (dSign n _ * starGL u * (dSign n _)⁻¹) from hu.star.conj_diagonalGL _),
      superdiagonalSum_signDiagonal_conj, superdiagonalSum_starGL hu, neg_neg]
    have a : Antitone (fun i => -μ (Fin.rev i)) ↔ Antitone μ := ⟨fun h i j hij => by
      simpa using h (Fin.rev_le_rev.2 hij), fun h i j hij => by simpa using h (Fin.rev_le_rev.2 hij)⟩
    have d : δnh v (fun i => -μ (Fin.rev i)) = δnh v μ := by
      rw [δnh_eq, δnh_eq, ← Equiv.sum_comp Fin.revPerm]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
      rw [Nat.cast_sub i.2]; push_cast; ring
    simp only [a, d]
    split_ifs with hμ
    · rw [(hd μ y hμ hy).1]
    · rfl
  · obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL a
    simp only [fun z => h z u μ k hk hu]
    refine (Laurent.const _).mul ?_
    split_ifs
    · exact (Laurent.const _).mul (ly 𝔣 χ μ)
    · exact Laurent.const 0
  · obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL a
    have e : 𝔣.y χ (fun i => z i + s) = fun i => (qv v : ℂ) ^ (-s) * 𝔣.y χ z i := funext fun i => by
      simp only [Fam.y, neg_add, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 (residueCard_ne_zero₄ v))]; ring
    have d : ((‖(u * tμ n v μ * k).val.det‖ : ℝ) : ℂ) ^ s = ((qv v : ℂ) ^ (-s)) ^ ∑ i, μ i := by
      simp only [Units.val_mul, det_mul, norm_mul, hu.det, one_mul, norm_det_K hk, mul_one,
        norm_det_tμ]
      rw [← Real.rpow_intCast, ← Complex.cpow_mul_int, Complex.ofReal_cpow (residueCard_pos₃ v).le,
        ← Complex.cpow_mul] 
      · congr 1; push_cast; ring
      all_goals
        rw [← Complex.ofReal_log (residueCard_pos₃ v).le, ← Complex.ofReal_mul, Complex.ofReal_im]
        linarith [Real.pi_pos]
    rw [h _ u μ k hk hu, h _ u μ k hk hu, e, schur_mul (q_ne (one_lt_residueCard₇ v) _), d]
    split_ifs <;> ring
theorem sat_unique {𝔣 : Fam n v} {χ χ'} (h : 𝔣.IsSat χ) (h' : 𝔣.IsSat χ') : χ = χ' := by
  funext i
  obtain ⟨a, ha⟩ := 𝔣.β.surj i
  let t : 𝔣.β.B i → (Fv F v)ˣ := Pi.mulSingle ⟨a, ha⟩ (unif v)
  let g : GL (𝔣.β.B i) (Fv F v) :=
    ⟨diagonal fun j => (t j).val, diagonal fun j => ((t j)⁻¹).val, by simp, by simp⟩
  have d : g.val.det = (unif v).val := by
    simp only [g, det_diagonal, ← Units.coe_prod, t]; simp
  obtain ⟨x, hx⟩ := have := (𝔣.δ i).irr.1; exists_ne (0 : (𝔣.δ i).V)
  have := LinearMap.congr_fun ((h i g d).symm.trans (h' i g d)) x
  exact smul_left_injective ℂ hx (by simpa using this)
theorem unramifiedIntertwiningFormula_of_gindikinKarpelevich {M : Mp n v ψ} (hc : Continuous ψ) (hS : SecAll M) (𝔣 : Fam n v) (hA : InAdm 𝔣)
    (hG : GindikinKarpelevichFactorisation M 𝔣) : UnramifiedIntertwiningFormula M 𝔣 := by
  intro hg χ hχ du
  obtain ⟨X, hX⟩ := hG hg χ hχ du
  obtain ⟨χ', h1, h2⟩ := ((hS.2.1 hg.1).2 𝔣 hg.2 hA).1
  obtain rfl := sat_unique hχ h1
  refine ⟨max X 1, fun z hz W f f' a1 a2 a3 x a => ?_⟩
  have H := hX z (fun i => (le_max_left _ _).trans_lt (hz i)) W f f' a1 a2 a3 x a
  intro y
  have q1 := one_lt_residueCard₇ v
  have q0 : (qv v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (residueCard_ne_zero₄ v)
  have ny : ∀ i, ‖y i‖ < qv v ^ (-1 : ℝ) ∧ y i ≠ 0 := fun i => by
    have := (le_max_right _ _).trans_lt (hz (𝔣.β.blk i))
    have e : ‖y i‖ = qv v ^ (-((if du then -1 else 1) * (z (𝔣.β.blk i)).re)) := by
      cases du <;>
        simp [y, Fam.y, h2, Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v), Real.rpow_neg (residueCard_pos₃ v).le]
    exact ⟨e ▸ Real.rpow_lt_rpow_of_exponent_lt q1 (by linarith),
      norm_pos_iff.1 (e ▸ Real.rpow_pos_of_pos (residueCard_pos₃ v) _)⟩
  choose s hs using fun i => q_surj q1 (ny i).2
  have H := H (fun i => -s i) (by simpa using hs)
  have mp := (mp2 (Fv F v) (localFieldHaar v) (qv v) ψ q1 (fun b => exists_norm_zpow)
    (fun j => ⟨_, by rw [norm_unif_zpow v (-j), neg_neg]⟩) (fun j => by
      have : Metric.closedBall (0 : Fv F v) (qv v ^ j) = {x | ‖x‖ ≤ qv v ^ j} := by ext; simp
      rw [this, Measure.real, localVolume_ball, ENNReal.toReal_ofReal (zpow_pos (residueCard_pos₃ v) _).le])
    hg.1.1 hc hg.1.2.1 (by
      obtain ⟨b, h1, h2⟩ := hg.1.2.2
      exact ⟨b, h1.antisymm ((one_lt_norm_iff b).1 (not_le.1 fun h => h2 (hg.1.2.1 b h))), h2⟩)).2.2.2
  have e : ∀ i, ((1 : ℂ) - (qv v : ℂ) ^ (-(2 * -s i)))⁻¹ / (1 - (qv v : ℂ) ^ (-(1 + 2 * -s i)))⁻¹ =
      (1 - y i * y i / qv v) / (1 - y i * y i) := fun i => by
    rw [show -(1 + 2 * -s i) = s i + s i - 1 by ring, show -(2 * -s i) = s i + s i by ring,
      Complex.cpow_sub _ _ q0, Complex.cpow_add _ _ q0, hs, Complex.cpow_one, inv_div_inv]
  have r : ∀ i, 1 / 2 < (-s i).re := fun i => by
    have := (ny i).1
    rw [← hs, Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v), Real.rpow_lt_rpow_left_iff q1] at this
    simp only [Complex.neg_re]; linarith
  simp only [fun i => (mp _ (r i)).2, e] at H
  have n1 : ∀ i j, 1 - y i * y j ≠ 0 := fun i j h => by
    have l : ∀ i, ‖y i‖ < 1 := fun i => (ny i).1.trans (Real.rpow_lt_one_of_one_lt_of_neg q1 (by simp))
    have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (l i) (l j).le
    rw [← norm_mul, ← sub_eq_zero.1 h] at this
    simp at this
  rw [H, ← mul_assoc]
  congr 1
  simp only [iSym, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change _ * ((∏ j ∈ Finset.Ioi i, (1 - y i * y j / qv v) / (1 - y i * y j)) * _) = _
  rw [mul_comm (∏ j ∈ Finset.Ioi i, _), ← Finset.prod_insert (f := fun j =>
    (1 - y i * y j / qv v) / (1 - y i * y j)) Finset.notMem_Ioi_self, Finset.Ioi_insert,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [mul_one, mul_div_cancel₀ _ (n1 i j), div_eq_mul_inv]
end SymplecticTransfer.LC
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LC
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
theorem term_sph {M : Mp n v ψ} (h : SectionIntegrandEquivariance M) {W' f} (hf : IsSph M W' f) (Φ : SchwartzBruhatSpace n v)
    (W : Sp n (Fv F v) → ℂ) (μ) (k : M.K') :
    (δinv n v μ : ℂ) * (W (mS (tμ n v μ) * k.1) * wPhi M Φ f (mS (tμ n v μ) * k.1)) =
      (qv v ^ ex n μ : ℝ) * W (mS (tμ n v μ) * k.1) *
        (M.ω (M.s k) Φ).1 (eA n _ ᵥ* (tμ n v μ).val) * W' (tμ n v μ) := by
  have := term h hf.1 Φ W μ (M.s k)
  rwa [M.projSection, ← one_mul (M.s k), hf.2.2, hf.2.1, one_mul] at this
theorem unramifiedZetaComputation_of_secAll {M : Mp n v ψ} (hn : 1 ≤ n) (hS : SecAll M) (𝒲) : UnramifiedZetaComputation M 𝒲 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro ho hH _ _ W _ hW t y W' f Φ ht hy y0 hf hΦ hb
  obtain ⟨hK, -, -, hω⟩ := M.good ho
  have q1 := one_lt_residueCard₇ v
  have q0 := residueCard_pos₃ v
  set c : ℂ := (qv v : ℂ) ^ (-1 / 2 : ℂ) with hc
  have hc' : c = (qv v ^ (-1 / 2 : ℝ) : ℝ) := by rw [hc, Complex.ofReal_cpow q0.le]; norm_num
  have H := hH t (fun i => c * y i) fun a i => by
    have := hb a i
    rw [mul_left_comm, norm_mul, hc', Complex.norm_real, Real.norm_of_nonneg (by positivity),
      neg_div, Real.rpow_neg q0.le, inv_mul_lt_iff₀ (by positivity)]
    simpa using this
  have e : ∀ μ, (δinv _ v μ : ℂ) * ∫ k : Kv _ v, W (mS (tμ _ v μ) * k.1) *
      wPhi M Φ f (mS (tμ _ v μ) * k.1) ∂normalizedHaar (Kv _ v) Set.univ =
      {μ : Fin (m + 1) → ℤ | Antitone μ ∧ 0 ≤ lastZ μ}.indicator
        (fun μ => oddOrthogonalCharacter μ (soEig t) * schur μ fun i => c * y i) μ := fun μ => by
    have : ∀ k : Kv _ v, (δinv _ v μ : ℂ) * (W (mS (tμ _ v μ) * k.1) *
        wPhi M Φ f (mS (tμ _ v μ) * k.1)) = (qv v ^ ex _ μ : ℝ) * W (mS (tμ _ v μ)) *
        Φ.1 (eA _ _ ᵥ* (tμ _ v μ).val) * W' (tμ _ v μ) := fun k => by
      rw [term_sph hS.1 hf Φ W μ ⟨k.1, hK.ge k.2⟩, hω _ Φ hΦ]
      exact congrArg (_ * · * _ * _) (congrFun (hW.2 k.1 k.2) _)
    rw [← integral_const_mul]
    simp only [this, integral_const, probReal_univ, one_smul]
    rw [ht μ, IsCasselmanShalika.t hy]
    by_cases h : Antitone μ ∧ 0 ≤ lastZ μ
    · have o : Φ.1 (eA _ _ ᵥ* (tμ _ v μ).val) = 1 := by
        rw [hΦ, eA_vecMul_torus_eq_single, integralVectorIndicator, if_pos]
        rw [Pi.norm_single, norm_unif_zpow]
        exact zpow_le_one_of_nonpos₀ q1.le (by rw [← lastZ_eq_apply_last m μ]; linarith [h.2])
      have d : c ^ ∑ i, μ i = (qv v ^ ex _ μ * δBh _ v μ * δnh v μ : ℝ) := by
        rw [δ_all, hc', ← Complex.ofReal_zpow, ← Real.rpow_intCast, ← Real.rpow_mul q0.le]
        push_cast; rfl
      rw [Set.indicator_of_mem (by exact h), if_pos h, if_pos h.1, o, schur_mul (q_ne q1 _), d]
      push_cast; ring
    · rw [Set.indicator_of_notMem (by exact h), if_neg h]; simp
  have n0 : ∏ a, ∏ i, (1 - soEig t a * (c * y i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun i _ h => by
      have := hb a i
      have h' : soEig t a * y i = (qv v ^ (1 / 2 : ℝ) : ℝ) := by
        have c0 : c ≠ 0 := q_ne q1 _
        refine mul_left_cancel₀ c0 ?_
        rw [mul_left_comm, ← sub_eq_zero.1 h, hc', ← Complex.ofReal_mul, ← Real.rpow_add q0]; norm_num
      rw [h', Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
      exact lt_irrefl _ this
  have c2 : c * c = (qv v : ℂ)⁻¹ := by
    rw [hc', ← Complex.ofReal_mul, ← Real.rpow_add q0, ← Complex.ofReal_inv, ← Real.rpow_neg_one]
    norm_num
  simp only [Zeta, iwasawaIntegral, e, ← tsum_subtype, mul_assoc, mul_comm (y _) c]
  refine (congrArg (· * _) H.tsum_eq).trans ?_
  rw [div_mul_cancel₀ _ n0, iSym]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [← c2]; ring
theorem poly_le (μ : Fin n → ℤ) (h : Antitone μ) : ∏ i, ∏ j ∈ Finset.Ioi i, (1 + (μ i : ℝ) - μ j) ≤
    (1 + ∑ i, |(μ i : ℝ)|) ^ (2 * n * n) := by
  set S := ∑ i, |(μ i : ℝ)|
  have a : ∀ i, |(μ i : ℝ)| ≤ S := fun i =>
    Finset.single_le_sum (f := fun i => |(μ i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have p : ∀ i, ∀ j ∈ Finset.Ioi i, 0 ≤ 1 + (μ i : ℝ) - μ j := fun i j hj => by
    have : (μ j : ℝ) ≤ μ i := by exact_mod_cast h (Finset.mem_Ioi.1 hj).le
    linarith
  refine (Finset.prod_le_prod₀ (g := fun _ => (1 + S) ^ (2 * n))
    (fun i _ => Finset.prod_nonneg (p i)) fun i _ => ?_).trans (by simp [← pow_mul])
  refine (Finset.prod_le_prod₀ (g := fun _ => (1 + S) ^ 2) (p i) fun j _ => ?_).trans ?_
  · nlinarith [abs_le.1 (a i), abs_le.1 (a j)]
  · rw [Finset.prod_const, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ (by simpa using Finset.card_le_univ (Finset.Ioi i)))
theorem bd {m : ℕ} {𝒲 : Submodule ℂ (Sp (m + 1) (Fv F v) → ℂ)} {𝔣 : Fam (m + 1) v} {θ : ℝ}
    (hG : WhittakerBoundSp 𝒲 ψ) (hB : InSchurBd (m + 1)) (h1 : IsWhittakerModel₂ ψ 𝒲) (h2 : JacquetExponentBoundSp 𝒲 θ) {χ : 𝔣.Z}
    (hχ : ∀ i, ‖χ i‖ = 1) {W' : 𝔣.Z → _} (hW' : ∀ z, IsCasselmanShalika ψ (𝔣.y χ z) (W' z)) {W} (hW : W ∈ 𝒲)
    (k : Kv (m + 1) v) (Φ : SchwartzBruhatSpace (m + 1) v) {η : ℝ} (hη : 0 < η) (Y : ℝ) :
    ∃ u : (Fin (m + 1) → ℤ) → ℝ, Summable u ∧ ∀ μ, ∀ z : 𝔣.Z,
      (∀ i, (z i).re + 1 / 2 - θ ∈ Set.Ioo η Y) → ‖((qv v ^ ex _ μ : ℝ) : ℂ) *
        W (mS (tμ _ v μ) * k.1) * Φ.1 (eA _ _ ᵥ* (tμ _ v μ).val) * W' z (tμ _ v μ)‖ ≤ u μ := by
  obtain ⟨C, c, D, hC⟩ := hG θ h1 h2 W hW
  obtain ⟨B, hΦ⟩ := Φ.2.1.continuous.bounded_above_of_compact_support Φ.2.2
  obtain ⟨u, hu, hu'⟩ := coneSum m (D + 2 * (m + 1) * (m + 1)) c (qv v) η Y (one_lt_residueCard₇ v) hη
  have q0 := residueCard_pos₃ v
  refine ⟨fun μ => |C * B * u μ|, (hu.mul_left _).abs, fun μ z hz => ?_⟩
  obtain ⟨s, b⟩ := hC μ k.1 k.2
  by_cases h0 : W (mS (tμ _ v μ) * k.1) = 0
  · simp [h0]; positivity
  rw [IsCasselmanShalika.t (hW' z)]
  split_ifs with hμ
  swap
  · simp; positivity
  have ny : ∀ i, ‖𝔣.y χ z i‖ = qv v ^ (-(z (𝔣.β.blk i)).re) := fun i => by
    simp [Fam.y, hχ, Complex.norm_cpow_eq_rpow_re_of_pos q0]
  obtain ⟨π, hπ⟩ := hB μ (𝔣.y χ z) hμ fun i => norm_pos_iff.1 (by rw [ny]; positivity)
  have U := hu' μ (fun i => (s h0).2 _ _ (by simp)) (by rw [← lastZ_eq_apply_last m μ]; exact (s h0).1)
    (fun i => (z (𝔣.β.blk i)).re + 1 / 2 - θ) (fun i => ⟨(hz _).1.le, (hz _).2.le⟩) π
  have d0 : 0 < δnh v μ := by rw [δnh_eq]; positivity
  have d1 : 0 < δBh _ v μ := by rw [δBh_eq]; positivity
  have S0 : 0 < 1 + ∑ i, |(μ i : ℝ)| := by positivity
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hΦ 0)
  have C0 : 0 ≤ C := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (not_le.1 hc) d1)
      (Real.rpow_pos_of_pos q0 (θ * ∑ i, (μ i : ℝ)))) (pow_pos S0 D)
    linarith [norm_nonneg (W (mS (tμ _ v μ) * k.1))]
  have hs := hπ.trans (mul_le_mul_of_nonneg_right (poly_le μ hμ) (by positivity))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left U (mul_nonneg C0 B0)).trans (le_abs_self _))
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg d0.le,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos q0 _).le]
  refine le_of_le_of_eq (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left b (by positivity)) (hΦ _)
    (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left hs d0.le) (by positivity)
    (by positivity)) ?_
  have e : ∏ i, (qv v ^ (-μ i : ℝ)) ^ ((z (𝔣.β.blk (π i))).re + 1 / 2 - θ) =
      (qv v ^ ex _ μ * δBh _ v μ * δnh v μ) * qv v ^ (θ * ∑ i, (μ i : ℝ)) *
        ∏ i, ‖𝔣.y χ z (π i)‖ ^ μ i := by
    simp only [δ_all, ny, ← Real.rpow_intCast, ← Real.rpow_mul q0.le, ← Real.rpow_sum_of_pos q0,
      ← Real.rpow_add q0, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  rw [e, pow_add]; ring
theorem zetaIntegralSphericalSection_holds {M : Mp n v ψ} (hn : 1 ≤ n) (hS : SecAll M) (hM : MatAll n ψ) (𝔣 : Fam n v) (𝒲) :
    ZetaIntegralSphericalSection M 𝔣 𝒲 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro θ _ ho hB h1 h2 χ hχ W' f hf W hW Φ
  have hK := (M.good ho).1
  obtain ⟨N, k, w, H⟩ := red _ (level M W (h1.1.2.2.1 W hW) Φ f (fun z => (hf z).2.1.2.1) (by
    simp [fun z => (hf z).2.2.2]))
  have te := fun z j μ => term_sph hS.1 (hf z).2 Φ W μ ⟨(k j).1, hK.ge (k j).2⟩
  simp only [te] at H
  have b := fun j η hη Y => bd (hM.1 𝒲).2 hB h1 h2 hχ (fun z => (hf z).1) hW (k j)
    (M.ω (M.s ⟨(k j).1, hK.ge (k j).2⟩) Φ) (η := η) hη Y
  have nb : ∀ z₀ ∈ shiftedOrthantTubeDomain (Fin 𝔣.β.r) θ, ∃ η > 0, ∃ Y,
      {z : 𝔣.Z | ∀ i, (z i).re + 1 / 2 - θ ∈ Set.Ioo η Y} ∈ nhds z₀ := fun z₀ hz => by
    obtain ⟨η, η0, hη⟩ := Pi.exists_forall_pos_add_lt hz
    obtain ⟨Y, hY⟩ := (Set.finite_range fun i => (z₀ i).re + 1 / 2 - θ).bddAbove
    refine ⟨η, η0, Y + 1, eventually_all.2 fun i => ContinuousAt.eventually_mem
      (f := fun z : 𝔣.Z => (z i).re + 1 / 2 - θ) (Continuous.continuousAt (by fun_prop)) (Ioo_mem_nhds ?_ ?_)⟩
    · linarith [hη i]
    · linarith [hY ⟨i, rfl⟩]
  have H' := fun z hz => H z fun j => by
    obtain ⟨η, η0, Y, h⟩ := nb z hz
    obtain ⟨u, hu, hu'⟩ := b j η η0 Y
    exact hu.of_norm_bounded fun μ => hu' μ z (mem_of_mem_nhds h)
  refine ⟨fun z hz => (H' z hz).1, ContinuousOn.congr ?_ fun z hz => (H' z hz).2⟩
  refine continuousOn_finsetSum _ fun j _ => continuousOn_const.mul fun z hz => ?_
  obtain ⟨η, η0, Y, h⟩ := nb z hz
  obtain ⟨u, hu, hu'⟩ := b j η η0 Y
  refine ((continuousOn_tsum (fun μ => Continuous.continuousOn (continuous_const.mul ?_)) hu
    hu').continuousAt h).continuousWithinAt
  simp only [fun z => IsCasselmanShalika.t (hf z).1 μ]
  split_ifs
  · exact continuous_const.mul ((ly 𝔣 χ μ).cont (one_lt_residueCard₇ v))
  · exact continuous_const
end SymplecticTransfer.LC
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LC
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
theorem cum_injective (c : ℕ) : Function.Injective (cumulativeExponent (n := n) c) := fun a a' h => by
  funext j
  induction j using WellFoundedGT.induction with
  | ind j ih =>
    have := congrFun h j
    simp only [cumulativeExponent, ← Finset.Ioi_insert, Finset.sum_insert Finset.notMem_Ioi_self] at this
    rw [Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_Ioi.1 hi)]] at this
    omega
theorem ex_cum_eq_sum (c : ℕ) (a : Fin n → ℕ) :
    ex n (cumulativeExponent c a) = ∑ i : Fin n, ((a i : ℝ) - c) * ex n (om n (i + 1)) := by
  simp only [ex, cumulativeExponent, om, Finset.mul_sum, Int.cast_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.Ici j)) fun i _ hi => ?_]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have : (j : ℕ) < i + 1 := Nat.lt_succ_of_le (Fin.le_def.1 (Finset.mem_Ici.1 hi))
    simp only [this, if_true]; push_cast; ring
  · have : ¬ (j : ℕ) < i + 1 := fun h => hi (Finset.mem_Ici.2 (Nat.le_of_lt_succ h))
    simp [this]
theorem sum_fundamentalCoweight₂ (i : Fin n) : ∑ j, (om n (i + 1) j : ℝ) = i + 1 := by
  have : ∀ j, (om n (i + 1) j : ℝ) = if j ∈ Finset.Iic i then 1 else 0 := fun j => by
    simp only [om, Finset.mem_Iic, Nat.lt_succ_iff, Fin.le_def]; split_ifs <;> simp
  simp only [this, Finset.sum_ite_mem, Finset.univ_inter]; simp
theorem sgn_sgn (𝔣 : Fam n v) (du z) : sgn 𝔣 du (sgn 𝔣 du z) = z := by cases du <;> simp [sgn]
theorem laurent_comp_sign {𝔣 : Fam n v} (du) {G : 𝔣.Z → ℂ} (h : Laurent (qv v) G) :
    Laurent (qv v) fun z => G (sgn 𝔣 du z) := by
  cases du
  · exact h
  · exact laurent_comp_neg₂ (one_lt_residueCard₇ v) h
theorem ev_const {m : ℕ} (Φ : SchwartzBruhatSpace (m + 1) v) (c : ℕ) : ∃ N : ℕ, ∀ a ≥ N,
    Φ.1 (Pi.single (Fin.last m) (unif v ^ ((a : ℤ) - c)).val) = Φ.1 0 := by
  have h1 : Tendsto (fun a : ℕ => (unif v ^ ((a : ℤ) - c)).val) atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (unif v).val)
      (by rw [norm_unif]; exact inv_residueCard_lt_one₂ v)).mul_const (unif v ^ (-(c : ℤ))).val
    simpa [sub_eq_add_neg, _root_.zpow_add] using this
  have h2 := ((continuous_single (A := fun _ => Fv F v) (Fin.last m)).tendsto 0).comp h1
  rw [Pi.single_zero] at h2
  exact eventually_atTop.1 (h2.eventually (Φ.2.1.eventually_eq 0))
theorem core {m : ℕ} {𝒲 : Submodule ℂ (Sp (m + 1) (Fv F v) → ℂ)} {𝔣 : Fam (m + 1) v} {θ : ℝ}
    (hG : StMatG 𝒲 ψ) (hL : StMatGL 𝔣 ψ) (h1 : IsWhittakerModel₂ ψ 𝒲) (h2 : JacquetExponentBoundSp 𝒲 θ) (h3 : InAdm 𝔣)
    (h4 : InExpGL 𝔣) {Λ} (hΛ : 𝔣.Jac ψ Λ) (du) {W} (hW : W ∈ 𝒲) (k : Kv (m + 1) v)
    (Φ : SchwartzBruhatSpace (m + 1) v) {ξ} (hξ : 𝔣.Flat ξ) :
    let t := fun z μ => ((qv v ^ ex _ μ : ℝ) : ℂ) * W (mS (tμ _ v μ) * k.1) *
        Φ.1 (eA _ _ ᵥ* (tμ _ v μ).val) * Λ (sgn 𝔣 du z) (rt (signedDualTwist du (tμ _ v μ)) (ξ (sgn 𝔣 du z)))
    ∃ P Q, Laurent (qv v) P ∧ Laurent (qv v) Q ∧ ∀ z ∈ shiftedOrthantTubeDomain _ θ, Q z ≠ 0 ∧ Summable (t z) ∧
      (∑' μ, t z μ) * Q z = P z := by
  intro t
  obtain ⟨c1, hc1⟩ := hG θ h1 h2 W hW
  obtain ⟨c2, hc2⟩ := hL h3 h4 Λ hΛ du ξ hξ
  obtain ⟨D, U, l, u, -, hU, hW'⟩ := hc1 _ (le_max_left c1 c2)
  obtain ⟨D', U', l', u', -, L1, L2, L3, hU', hξ'⟩ := hc2 _ (le_max_right c1 c2)
  generalize max c1 c2 = c at *
  have q0 := residueCard_pos₃ v
  let x : Fin (m + 1) → ℂ := fun i => (qv v ^ ex _ (om (m + 1) (i + 1)) : ℝ)
  let C : ℂ := (qv v ^ (∑ i : Fin (m + 1), -(c : ℝ) * ex _ (om (m + 1) (i + 1))) : ℝ)
  let φ : Fin (m + 1) → ℕ → ℂ := fun i a => if i = Fin.last m then
    Φ.1 (Pi.single (Fin.last m) (unif v ^ ((a : ℤ) - c)).val) else 1
  obtain ⟨P, Q, hP, hQ, H⟩ := ser (q := qv v) (φ := φ) (U := shiftedOrthantTubeDomain _ θ)
    (T := fun i z => x i • U i ⊗ₖ U' i (sgn 𝔣 du z))
    (l := fun z p => (C * l p.1) * l' (sgn 𝔣 du z) p.2)
    (v := fun z p => u k p.1 * u' 1 (sgn 𝔣 du z) p.2) (fun i => by
      by_cases hi : i = Fin.last m
      · obtain ⟨N, hN⟩ := ev_const Φ c
        exact ⟨N, _, fun a ha => by simp only [φ, hi, if_true]; exact hN a ha⟩
      · exact ⟨0, 1, fun a _ => by simp [φ, hi]⟩)
    (fun i => IsLaurentMatrix.smul (Laurent.const _) fun j j' => (Laurent.const _).mul (laurent_comp_sign du (L1 i j.2 j'.2)))
    (fun j => (Laurent.const _).mul (laurent_comp_sign du (L2 _)))
    (fun j => (Laurent.const _).mul (laurent_comp_sign du (L3 _ _))) (fun z hz i => by
      obtain ⟨η, η0, hη⟩ := Pi.exists_forall_pos_add_lt hz
      have d0 : ∀ μ : Fin (m + 1) → ℤ, 0 < δnh v μ := fun μ => by rw [δnh_eq]; positivity
      refine kron_sum _ _ _ (β := δnh v (om (m + 1) (i + 1)) *
        qv v ^ (-(((i : ℕ) + 1 : ℝ) * (-1 / 2 + θ + η))))
        (by rw [δBh_eq]; positivity) (mul_pos (d0 _) (by positivity)) (hU i) (fun e he => ?_) ?_
      · obtain ⟨I, hI, he⟩ := hU' i _ e he
        refine he.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
          (one_lt_residueCard₇ v).le (neg_le_neg ?_)) (d0 _).le)
        rw [sgn_sgn]
        have := Finset.card_nsmul_le_sum I (fun a => (z (𝔣.β.blk a)).re) _ fun a _ => (hη _).le
        rw [hI, nsmul_eq_mul] at this
        push_cast at this; exact this
      · have e := δ_all (v := v) (om (m + 1) (i + 1))
        rw [sum_fundamentalCoweight₂] at e
        simp only [x, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos q0 _).le]
        rw [← mul_assoc, ← mul_assoc, mul_right_comm _ _ (δnh _ _), e, ← Real.rpow_add q0,
          ← Real.rpow_add q0]
        refine Real.rpow_lt_one_of_one_lt_of_neg (one_lt_residueCard₇ v) ?_
        have : (0 : ℝ) < (i : ℕ) + 1 := by positivity
        nlinarith [mul_pos this η0])
  refine ⟨P, Q, hP, hQ, fun z hz => ?_⟩
  obtain ⟨a1, a2, a3⟩ := H z hz
  have z0 : ∀ μ ∉ Set.range (cumulativeExponent c), t z μ = 0 := fun μ hμ => by
    simp only [t]; rw [(hW' k).2 μ fun a ha => hμ ⟨a, ha.symm⟩]; simp
  have e : ∀ a : Fin (m + 1) → ℕ, (∏ i, φ i (a i)) * ((fun p : Fin D × Fin D' => (C * l p.1) *
      l' (sgn 𝔣 du z) p.2) ⬝ᵥ (List.ofFn fun i => (x i • U i ⊗ₖ U' i (sgn 𝔣 du z)) ^ a i).prod *ᵥ
      fun p => u k p.1 * u' 1 (sgn 𝔣 du z) p.2) = t z (cumulativeExponent c a) := fun a => by
    have b1 := (hξ' (sgn 𝔣 du z) 1).1 a
    rw [OneMemClass.coe_one, mul_one] at b1
    have b2 : ∏ i, φ i (a i) = Φ.1 (eA _ _ ᵥ* (tμ _ v (cumulativeExponent c a)).val) := by
      rw [eA_vecMul_torus_eq_single, Finset.prod_eq_single (Fin.last m) (fun i _ hi => by simp [φ, hi]) (by simp)]
      have : Finset.Ici (Fin.last m) = {Fin.last m} := Finset.Ici_top
      simp [φ, cumulativeExponent, this]
    have b3 : ((qv v ^ ex _ (cumulativeExponent c a) : ℝ) : ℂ) = C * ∏ i, x i ^ a i := by
      simp only [C, x, ← Complex.ofReal_pow, ← Complex.ofReal_prod, ← Complex.ofReal_mul,
        ← Real.rpow_mul_natCast q0.le, ← Real.rpow_sum_of_pos q0, ← Real.rpow_add q0,
        ← Finset.sum_add_distrib, ex_cum_eq_sum]
      exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun i _ => by ring))
    simp only [t, smul_pow, kron_pow, ofFn_smul, kron_ofFn, smul_mulVec, dotProduct_smul]
    rw [kron_dot _ _ (fun j => C * l j), b1, (hW' k).1 a, b2, b3]
    have : ∀ y, (fun j => C * l j) ⬝ᵥ y = C * (l ⬝ᵥ y) := fun y => smul_dotProduct C l y
    rw [this, smul_eq_mul]; ring
  simp only [e] at a2 a3
  refine ⟨a1, ((cum_injective c).summable_iff z0).1 a2, ?_⟩
  rw [← a3, (cum_injective c).tsum_eq (Function.support_subset_iff'.2 z0)]
theorem localZetaRationality_holds {M : Mp n v ψ} (hn : 1 ≤ n) (hS : SecAll M) (hM : MatAll n ψ) (𝔣 : Fam n v) (𝒲) :
    LocalZetaRationality M 𝔣 𝒲 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro θ _ h1 h2 h3 h4 Λ hΛ du W hW Φ f hf
  have fl := (hS.2.2 𝔣).1
  have sec := fun z => ((fl.2.2.2.2.2.2 Λ hΛ).1 du z (f z) (hf.1 z)).1
  obtain ⟨N, k, w, H⟩ := red _ (level M W (h1.1.2.2.1 W hW) Φ (fun z => wh M 𝔣 Λ du z (f z))
    (fun z => (sec z).2.1) (by
      have o := (fl.2.2.2.2.2.1 du f hf).1
      let J : Subgroup M.K' := ⨅ z, M.compactStabilizer (f z)
      let J' : Subgroup M.K' := ⨅ z, M.compactStabilizer (wh M 𝔣 Λ du z (f z))
      have e : ∀ {X : Type} (g : 𝔣.Z → M.G → X) k, k ∈ ⨅ z, M.compactStabilizer (g z) ↔
          ∀ z x, g z (x * M.s k) = g z x := fun g k => by
        rw [Subgroup.mem_iInf]
        exact forall_congr' fun z => Set.ext_iff.1 (M.coe_compactStabilizer (g z)) k
      have : IsOpen (J' : Set M.K') := Subgroup.isOpen_mono (H₁ := J) (fun k hk => (e _ k).2
        fun z x => by funext a; simp only [wh]; rw [(e _ k).1 hk]) (by
          convert o using 1; ext k; exact e _ k)
      convert this using 1; ext k; exact (e _ k).symm))
  have co := fun j => core (hM.1 𝒲).1 (hM.2 𝔣).1 h1 h2 h3 h4 hΛ du hW (k j) (M.ω (M.lift (k j).1) Φ)
    (hf.2 (M.lift (k j).1) (by rw [M.proj_lift₂]; exact (k j).2))
  choose P Q hP hQ co using co
  have te := fun z j μ => term hS.1 (sec z) Φ W μ (M.lift (k j).1)
  simp only [M.proj_lift₂] at te
  simp only [te] at H
  have H' := fun z hz => H (sgn 𝔣 du z) fun j => (co j z hz).2.1
  have R : ∃ P Q : 𝔣.Z → ℂ, Laurent (qv v) P ∧ Laurent (qv v) Q ∧ ∀ z ∈ shiftedOrthantTubeDomain _ θ,
      Q z ≠ 0 ∧ VectorSectionZeta M 𝔣 Λ du W Φ f (sgn 𝔣 du z) * Q z = P z := by
    refine ⟨fun z => ∑ j, w j * (P j z * ∏ i ∈ Finset.univ.erase j, Q i z), fun z => ∏ j, Q j z,
      lsum _ fun j _ => (Laurent.const _).mul ((hP j).mul (laurent_finset_prod₂ _ fun i _ => hQ i)),
      laurent_finset_prod₂ _ fun i _ => hQ i, fun z hz => ⟨Finset.prod_ne_zero_iff.2 fun j _ => (co j z hz).1, ?_⟩⟩
    refine (congrArg (· * _) (H' z hz).2).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    beta_reduce
    rw [← (co j z hz).2.2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [wh, mul_assoc]
  refine ⟨fun z hz => ?_, ?_, R⟩
  · simpa [sgn_sgn] using (H' _ hz).1
  · obtain ⟨P, Q, hP, hQ, h⟩ := R
    exact ((hP.cont (one_lt_residueCard₇ v)).continuousOn.div (hQ.cont (one_lt_residueCard₇ v)).continuousOn
      fun z hz => (h z hz).1).congr fun z hz => eq_div_of_mul_eq (h z hz).1 (h z hz).2
end SymplecticTransfer.LC
end
end
