import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.LocalDecay
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.FourierInjectivity
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.ArchimedeanSubgroup
section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.Operator NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Jac
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem rho_re (a : Fin n) : (rhoB n a).re = ((n : ℝ) - 1) / 2 - a.val := by simp [rhoB]
theorem log_localGauge_eq_sum {k : ℕ} (σ : Fin (k + 1) → ℝ) (T : ℕ → ℝ) (hT : ∀ a : Fin (k + 1), T a = dk 𝕜 * (σ a + (rhoB (k + 1) a).re))
    (h : G 𝕜 (k + 1)) : Real.log (ph σ h) = ∑ a ∈ range (k + 1), T a * (Real.log (RowExteriorNorm a h) - Real.log (RowExteriorNorm (a + 1) h)) := by
  rw [← Fin.sum_univ_eq_sum_range (fun a => T a * (Real.log (RowExteriorNorm a h) - Real.log (RowExteriorNorm (a + 1) h))) (k + 1), ph,
    Real.log_prod (fun a _ => (Real.rpow_pos_of_pos (B.iwasawaDiag_pos h a) _).ne')]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.log_rpow (B.iwasawaDiag_pos h a), hT a, B.rowExteriorNorm_eq_mul_succ a h, Real.log_mul (B.iwasawaDiag_pos h a).ne' (B.zero_lt_rowExteriorNorm _ h).ne']
  ring
theorem loc (J : G 𝕜 n) (hJ : ∀ r c, J.val r c = if c = r.rev then 1 else 0) (σ : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i j : Fin n, i < j → c ≤ σ i - σ j) : ∃ (C : ℝ) (r : ℕ), 0 ≤ C ∧ ∀ (y : AboveDiagonalIndex₃ n → 𝕜) (g : G 𝕜 n),
      ph σ (J * uG y * g) ≤ C * hL g ^ r * (1 + ‖y‖) ^ (-c) := by
  rcases n with _ | k
  · refine ⟨1, 0, zero_le_one, fun y g => ?_⟩
    have : y = 0 := funext fun p => p.1.1.elim0
    simp [ph, this]
  let T : ℕ → ℝ := fun a => if h : a < k + 1 then dk 𝕜 * (σ ⟨a, h⟩ + (rhoB (k + 1) ⟨a, h⟩).re) else 0
  have hT : ∀ a : Fin (k + 1), T a = dk 𝕜 * (σ a + (rhoB (k + 1) a).re) := fun a => dif_pos a.2
  have hTd : ∀ a, a < k → c ≤ T a - T (a + 1) := fun a ha => by
    have h1 : a < k + 1 := by omega
    have h2 : a + 1 < k + 1 := by omega
    have e1 : T a = dk 𝕜 * (σ ⟨a, h1⟩ + (rhoB (k + 1) ⟨a, h1⟩).re) := dif_pos h1
    have e2 : T (a + 1) = dk 𝕜 * (σ ⟨a + 1, h2⟩ + (rhoB (k + 1) ⟨a + 1, h2⟩).re) := dif_pos h2
    have hσ := h ⟨a, h1⟩ ⟨a + 1, h2⟩ (Fin.lt_def.2 (by simp))
    have hd : (1 : ℝ) ≤ dk 𝕜 := by exact_mod_cast L.realDegree_pos₁₁ (𝕜 := 𝕜)
    have e3 : T a - T (a + 1) = dk 𝕜 * (σ ⟨a, h1⟩ - σ ⟨a + 1, h2⟩ + 1) := by
      rw [e1, e2, rho_re, rho_re]; push_cast; ring
    rw [e3]
    nlinarith
  set E : ℝ := |T 0| + ∑ a ∈ range k, (T a - T (a + 1)) with hE
  have E0 : 0 ≤ E := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun a ha => hc.trans (hTd a (mem_range.1 ha)))
  refine ⟨(1 + ((k + 1 : ℕ) : ℝ)) ^ ((k + 1) * ⌈E⌉₊) * Real.exp (c * Real.log 2), (k + 1) * ⌈E⌉₊, by positivity, fun y g => ?_⟩
  set x : G 𝕜 (k + 1) := J * uG y with hx
  let l : ℕ → ℝ := fun i => Real.log (RowExteriorNorm i (x * g))
  let m : ℕ → ℝ := fun i => Real.log (RowExteriorNorm i x)
  set A : ℝ := Real.log (Bd g) with hA
  have hB0 : 0 < Bd g := lt_of_lt_of_le one_pos (Bd_ge g)
  have A0 : 0 ≤ A := Real.log_nonneg (Bd_ge g)
  have h1 : ∀ i, l i ≤ m i + A := fun i => by
    simp only [l, m, hA]
    rw [← Real.log_mul (B.zero_lt_rowExteriorNorm _ _).ne' hB0.ne']
    exact Real.log_le_log (B.zero_lt_rowExteriorNorm _ _) (Dl_mul_le_Dl_mul_Bd x g i)
  have h2 : ∀ i, m i ≤ l i + A := fun i => by
    simp only [l, m, hA]
    rw [← Real.log_mul (B.zero_lt_rowExteriorNorm _ _).ne' hB0.ne']
    exact Real.log_le_log (B.zero_lt_rowExteriorNorm _ _) (Dl_le_Dl_mul_mul_Bd x g i)
  have hm : ∀ i, 0 ≤ m i := fun i => Real.log_nonneg (one_le_lowerRowsVolume_antidiagonal_mul J hJ (unitriangularOf_unipotent y) i)
  have hm0 : m 0 = 0 := by simp only [m, hx]; rw [lowerRowsVolume_zero_antidiagonal_mul J hJ, Real.log_one]
  have hl : l (k + 1) = 0 := by simp only [l]; rw [L.Dl_top_eq_one, Real.log_one]
  have e : Real.log (ph σ (x * g)) = ∑ a ∈ range (k + 1), T a * (l a - l (a + 1)) := log_localGauge_eq_sum σ T hT _
  rw [abel T l k, hl, mul_zero, sub_zero] at e
  have b1 : T 0 * l 0 ≤ |T 0| * A := by
    have : |l 0| ≤ A := abs_le.2 ⟨by have := h2 0; rw [hm0] at this; linarith, by have := h1 0; rw [hm0] at this; linarith⟩
    calc T 0 * l 0 ≤ |T 0 * l 0| := le_abs_self _
      _ = |T 0| * |l 0| := abs_mul _ _
      _ ≤ |T 0| * A := mul_le_mul_of_nonneg_left this (abs_nonneg _)
  have b2 : ∀ a ∈ range k, c * m (a + 1) - (T a - T (a + 1)) * A ≤ (T a - T (a + 1)) * l (a + 1) := fun a ha => by
    have d := hTd a (mem_range.1 ha)
    have lo := h2 (a + 1)
    have mm := hm (a + 1)
    have p1 : 0 ≤ (T a - T (a + 1)) * (l (a + 1) + A - m (a + 1)) := mul_nonneg (hc.trans d) (by linarith)
    have p2 : 0 ≤ (T a - T (a + 1) - c) * m (a + 1) := mul_nonneg (by linarith) mm
    nlinarith
  set S : ℝ := ∑ a ∈ range k, m (a + 1) with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun a _ => hm (a + 1)
  have b3 : Real.log (ph σ (x * g)) ≤ E * A - c * S := by
    have := Finset.sum_le_sum b2
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at this
    rw [e, hE, add_mul]
    linarith
  have hy : ‖y‖ ≤ Real.exp S := (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun p => by
    have e1 : (uG y).val p.1.1 p.1.2 = y p := by
      rw [unitriangularOf_val, Matrix.add_apply, Matrix.one_apply_ne p.2.ne, zero_add, strictUpper_apply]
    have e2 := ent_le J hJ (unitriangularOf_unipotent y) p.2
    rw [e1] at e2
    have hi : p.1.1.val < k := by have := Fin.lt_def.1 p.2; have := p.1.2.2; omega
    have hb : k + 1 - 1 - p.1.1.val = (k - 1 - p.1.1.val) + 1 := by omega
    rw [hb] at e2
    have e3 : m (k - 1 - p.1.1.val + 1) ≤ S :=
      Finset.single_le_sum (f := fun a => m (a + 1)) (fun a _ => hm (a + 1)) (mem_range.2 (by omega))
    refine e2.trans ?_
    rw [← Real.exp_log (B.zero_lt_rowExteriorNorm _ (J * uG y))]
    exact Real.exp_le_exp.2 e3
  have b4 : Real.log (1 + ‖y‖) ≤ Real.log 2 + S := by
    have p : (0 : ℝ) < 1 + ‖y‖ := by positivity
    rw [← Real.log_exp S, ← Real.log_mul two_ne_zero (Real.exp_pos _).ne']
    refine Real.log_le_log p ?_
    have := Real.one_le_exp S0
    linarith
  have p : (0 : ℝ) < 1 + ‖y‖ := by positivity
  have b5 : Real.exp (E * A) ≤ (1 + ((k + 1 : ℕ) : ℝ)) ^ ((k + 1) * ⌈E⌉₊) * hL g ^ ((k + 1) * ⌈E⌉₊) := by
    have : Real.exp (E * A) ≤ Real.exp (⌈E⌉₊ * A) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.le_ceil E) A0)
    refine this.trans (le_of_eq ?_)
    rw [mul_comm, Real.exp_mul, Real.exp_log hB0, Real.rpow_natCast, Bd, Qb, ← pow_mul, mul_pow]
  have b6 : ph σ (x * g) ≤ Real.exp (E * A) * Real.exp (c * Real.log 2) * (1 + ‖y‖) ^ (-c) := by
    rw [Real.rpow_def_of_pos p, ← Real.exp_add, ← Real.exp_add, ← Real.exp_log (L.sphericalFunction_pos σ (x * g))]
    refine Real.exp_le_exp.2 (b3.trans ?_)
    nlinarith
  refine b6.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b5 (Real.exp_pos _).le) (Real.rpow_nonneg p.le _)).trans (le_of_eq ?_))
  ring
end ArchimedeanWhittakerTheory.Jac
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Jac
open AutomorphicRepresentationsGL RankinSelbergTheory
open AutomorphicRepresentationsGL.BadulescuRenardClassification (iwasawa_decomposition₂)
open AutomorphicRepresentationsGL.Loc (tri_ne)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
section loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem norm_cB_eq_ph_mul {χ : Fin n → 𝕜 → ℂ} {ν : Fin n → ℝ} (h : LocalHarmonicAnalysis.Lr.L.HasRealExponents χ ν) {b k : GL (Fin n) 𝕜} (hb : b.val.BlockTriangular id)
    (hk : k ∈ LocalHarmonicAnalysis.Lr.MaximalCompactGL 𝕜 n) : ‖AutomorphicRepresentationsGL.BadulescuRenardClassification.cB χ b‖ = LocalHarmonicAnalysis.Lr.ph ν (b * k) := by
  rw [AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, norm_prod, LocalHarmonicAnalysis.Lr.ph]
  refine Finset.prod_congr rfl fun a _ => ?_
  have p := norm_pos_iff.2 (tri_ne hb a)
  rw [LocalHarmonicAnalysis.Lr.B.dI_triangular_mul_compact hb hk, norm_mul, h a _ (tri_ne hb a), Complex.norm_cpow_eq_rpow_re_of_pos p, ← Real.rpow_add p]
  congr 1; simp; ring
theorem nmR (e : Fin n → ℕ) (u : Fin n → ℂ) : LocalHarmonicAnalysis.Lr.L.HasRealExponents (fun i => chR (e i) (u i)) (fun i => (u i).re) := fun i x hx => by
  have p : 0 < |x| := abs_pos.2 hx
  have s : ‖((SignType.sign x : ℝ) : ℂ)‖ = 1 := by
    rcases lt_or_gt_of_ne hx with h | h
    · simp [sign_neg h]
    · simp [sign_pos h]
  simp only [chR, norm_mul, norm_pow, s, one_pow, one_mul]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos p]
  simp [LocalHarmonicAnalysis.Lr.dk]
theorem nmC (k : Fin n → ℤ) (u : Fin n → ℂ) : LocalHarmonicAnalysis.Lr.L.HasRealExponents (fun i => chC (k i) (u i)) (fun i => (u i).re) := fun i x hx => by
  have p := norm_pos_iff.2 hx
  simp only [chC, norm_mul, norm_zpow, norm_div, Complex.norm_real, norm_norm, div_self p.ne', _root_.one_zpow, one_mul]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos p]
  simp [LocalHarmonicAnalysis.Lr.dk]
end loc
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem sect_bd {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {μ : ArchimedeanWhittakerTheory.Par K m} {f : ArchimedeanGL₃ K m → ℂ} (hf : ArchimedeanWhittakerTheory.Sect e l μ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ArchimedeanGL₃ K m, ‖f g‖ ≤ C * ((∏ w, LocalHarmonicAnalysis.Lr.ph (fun i => (μ.1 w i).re) (g.1 w)) *
      ∏ w, LocalHarmonicAnalysis.Lr.ph (fun i => (μ.2 w i).re) (g.2 w)) := by
  have hK : IsCompact ({κ : ArchimedeanGL₃ K m | (∀ w, κ.1 w ∈ LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ m) ∧ ∀ w, κ.2 w ∈ LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ m}) := by
    have := (isCompact_univ_pi fun _ : RP K => AutomorphicRepresentationsGL.Loc.isCompact_unitaryMaximalCompact (𝕜 := ℝ) (ι := Fin m)).prod
      (isCompact_univ_pi fun _ : CP K => AutomorphicRepresentationsGL.Loc.isCompact_unitaryMaximalCompact (𝕜 := ℂ) (ι := Fin m))
    convert this using 1
    ext κ
    simp [Set.mem_prod, Set.mem_pi]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.1.continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 1 ⟨fun w => one_mem _, fun w => one_mem _⟩), fun g => ?_⟩
  choose b1 k1 hk1 hb1 e1 using fun w => iwasawa_decomposition₂ (g.1 w)
  choose b2 k2 hk2 hb2 e2 using fun w => iwasawa_decomposition₂ (g.2 w)
  have eg : g = ((b1, b2) : ArchimedeanGL₃ K m) * (k1, k2) := Prod.ext (funext e1) (funext e2)
  have hB : ArchimedeanWhittakerTheory.InArchimedeanBorel ((b1, b2) : ArchimedeanGL₃ K m) := ⟨hb1, hb2⟩
  have := hf.2 _ (k1, k2) hB
  rw [← eg] at this
  have p1 : ∀ w, ‖AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (fun i => chR (e w i) (μ.1 w i)) (b1 w)‖ = LocalHarmonicAnalysis.Lr.ph (fun i => (μ.1 w i).re) (g.1 w) := fun w => by
    rw [e1 w]; exact norm_cB_eq_ph_mul (nmR _ _) (hb1 w) (hk1 w)
  have p2 : ∀ w, ‖AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (fun i => chC (l w i) (μ.2 w i)) (b2 w)‖ = LocalHarmonicAnalysis.Lr.ph (fun i => (μ.2 w i).re) (g.2 w) := fun w => by
    rw [e2 w]; exact norm_cB_eq_ph_mul (nmC _ _) (hb2 w) (hk2 w)
  rw [this, norm_mul, ArchimedeanWhittakerTheory.cBI, norm_mul, norm_prod, norm_prod]
  simp only [p1, p2]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _ ⟨hk1, hk2⟩)
    (mul_nonneg (Finset.prod_nonneg fun w _ => (LocalHarmonicAnalysis.Lr.L.sphericalFunction_pos _ _).le) (Finset.prod_nonneg fun w _ => (LocalHarmonicAnalysis.Lr.L.sphericalFunction_pos _ _).le))
theorem ht_ge (g : ArchimedeanGL₃ K m) : 1 ≤ ArchimedeanWhittakerTheory.ht g := by
  have := norm_nonneg (rI g)
  have := norm_nonneg (rI g⁻¹)
  unfold ArchimedeanWhittakerTheory.ht; linarith
theorem hL_fst_le_ht (g : ArchimedeanGL₃ K m) (w) : hL (g.1 w) ≤ ArchimedeanWhittakerTheory.ht g := by
  have h1 : ‖(g.1 w).val‖ ≤ ‖rI g‖ := (norm_le_pi_norm (rI g).1 w).trans (norm_fst_le (rI g))
  have h2 : ‖((g.1 w)⁻¹).val‖ ≤ ‖rI g⁻¹‖ := (norm_le_pi_norm (rI g⁻¹).1 w).trans (norm_fst_le (rI g⁻¹))
  unfold hL ArchimedeanWhittakerTheory.ht; linarith
theorem hL_snd_le_ht (g : ArchimedeanGL₃ K m) (w) : hL (g.2 w) ≤ ArchimedeanWhittakerTheory.ht g := by
  have h1 : ‖(g.2 w).val‖ ≤ ‖rI g‖ := (norm_le_pi_norm (rI g).2 w).trans (norm_snd_le (rI g))
  have h2 : ‖((g.2 w)⁻¹).val‖ ≤ ‖rI g⁻¹‖ := (norm_le_pi_norm (rI g⁻¹).2 w).trans (norm_snd_le (rI g⁻¹))
  unfold hL ArchimedeanWhittakerTheory.ht; linarith
theorem prod_aux {ι : Type} [Fintype ι] {p C a h : ι → ℝ} {r : ι → ℕ} {H : ℝ} (hH : 1 ≤ H) (p0 : ∀ w, 0 ≤ p w) (C0 : ∀ w, 0 ≤ C w)
    (a0 : ∀ w, 0 ≤ a w) (h1 : ∀ w, 1 ≤ h w) (h2 : ∀ w, h w ≤ H) (hp : ∀ w, p w ≤ C w * h w ^ r w * a w) :
    ∏ w, p w ≤ (∏ w, C w) * H ^ (∑ w, r w) * ∏ w, a w := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun w _ => p0 w) fun w _ => (hp w).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (C0 w)) (a0 w)
  exact pow_le_pow_left₀ (by linarith [h1 w]) (h2 w) _
theorem le_prod_one {ι : Type} [Fintype ι] {x : ι → ℝ} (h : ∀ i, 1 ≤ x i) (i : ι) : x i ≤ ∏ j, x j := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)]
  have : 1 ≤ ∏ j ∈ Finset.univ.erase i, x j := by
    have := Finset.prod_le_prod₀ (s := Finset.univ.erase i) (f := fun _ => (1 : ℝ)) (g := x) (fun _ _ => zero_le_one) fun j _ => h j
    simpa using this
  nlinarith [h i]
theorem Y_aux (Y : ArchimedeanWhittakerTheory.Jac.ArchimedeanUnipotentCoordinates K m) {M : ℝ} (hM : 0 ≤ M) :
    (∏ w, (1 + ‖Y.1 w‖) ^ (-M)) * ∏ w, (1 + ‖Y.2 w‖) ^ (-M) ≤ (1 + ‖Y‖) ^ (-M) := by
  have a1 : ∀ w, 1 ≤ 1 + ‖Y.1 w‖ := fun w => by have := norm_nonneg (Y.1 w); linarith
  have a2 : ∀ w, 1 ≤ 1 + ‖Y.2 w‖ := fun w => by have := norm_nonneg (Y.2 w); linarith
  set P1 := ∏ w, (1 + ‖Y.1 w‖)
  set P2 := ∏ w, (1 + ‖Y.2 w‖)
  have q1 : 1 ≤ P1 := by simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) fun j _ => a1 j
  have q2 : 1 ≤ P2 := by simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) fun j _ => a2 j
  have hY : 1 + ‖Y‖ ≤ P1 * P2 := by
    have b1 : ‖Y.1‖ ≤ P1 * P2 - 1 := (pi_norm_le_iff_of_nonneg (by nlinarith)).2 fun w => by
      have := le_prod_one a1 w
      nlinarith
    have b2 : ‖Y.2‖ ≤ P1 * P2 - 1 := (pi_norm_le_iff_of_nonneg (by nlinarith)).2 fun w => by
      have := le_prod_one a2 w
      nlinarith
    have : ‖Y‖ ≤ P1 * P2 - 1 := by rw [Prod.norm_def]; exact max_le b1 b2
    linarith
  rw [Real.finsetProd_rpow _ _ (fun w _ => by linarith [a1 w]), Real.finsetProd_rpow _ _ (fun w _ => by linarith [a2 w]),
    ← Real.mul_rpow (by linarith) (by linarith)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hY (by linarith)
end ArchimedeanWhittakerTheory.Jac
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator ComplexConjugate NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory.Jac
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem lrow_emI_eq_lrow_one (h' : ArchimedeanGL₃ K n) : lastRow₂ (archimedeanEmbedding (Nat.le_succ n) h') = lastRow₂ (1 : ArchimedeanGL₃ K (n + 1)) := by
  refine Prod.ext (funext fun w => funext fun j => ?_) (funext fun w => funext fun j => ?_)
  · simp only [lastRow₂, RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_fst]
    induction j using Fin.lastCases with
    | last => rw [blockEmbedding_last_last]; simp
    | cast j => rw [blockEmbedding_last_castSucc]; simp [Matrix.one_apply, (Fin.castSucc_ne_last j).symm]
  · simp only [lastRow₂, RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_snd]
    induction j using Fin.lastCases with
    | last => rw [blockEmbedding_last_last]; simp
    | cast j => rw [blockEmbedding_last_castSucc]; simp [Matrix.one_apply, (Fin.castSucc_ne_last j).symm]

theorem chz_aC_emI (h' : ArchimedeanGL₃ K n) (z : ArchimedeanColumn K (n + 1)) : auxChoiceValue (aC (archimedeanEmbedding (Nat.le_succ n) h') z) = auxChoiceValue z := by
  have e : auxChoiceValue (aC (archimedeanEmbedding (Nat.le_succ n) h') z) =
      (Circle.exp (2 * Real.pi * pr (lastRow₂ (archimedeanEmbedding (Nat.le_succ n) h')) z) : ℂ) := by
    simp only [auxChoiceValue, cb, Bool.false_eq_true, if_false, Complex.conj_conj]; rw [chi_aC]
  rw [e, lrow_emI_eq_lrow_one, chz_eq_circle_exp]

theorem norm_conj_unipotentCharacter_le_one {m : ℕ} (u : ArchimedeanGL₃ K m) : ‖conj (cb false u)‖ ≤ 1 := by
  have : ‖genericUnipotentCharacter u‖ = 1 := by unfold LocalHarmonicAnalysis.StrongMultiplicityOne₂.genericUnipotentCharacter; exact Circle.norm_coe _
  simp [cb, this]

theorem conj_unipotentCharacter_embedding_mul_column (v : ArchUnipotent K (n + 1)) (z : ArchimedeanColumn K (n + 1)) :
    conj (cb false (archimedeanEmbedding (Nat.le_succ (n + 1)) v.1 * (Jac.uC z).1)) = conj (cb false v.1) * auxChoiceValue z := by
  simp only [cb, Bool.false_eq_true, if_false, Complex.conj_conj, auxChoiceValue]
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.chi_mul (RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_unipotent _ (L1.mem_archimedeanUnipotent_iff.1 v.2)) (L1.mem_archimedeanUnipotent_iff.1 (Jac.uC z).2)]
  congr 1
  have := RankinSelbergTheory.LocalIntegrandEulerProduct.cb_emI_eq (K := K) (Nat.le_succ (n + 1)) true v.1
  simpa [cb] using this

theorem jac_split (lN : Measure (ArchUnipotent K (n + 1 + 1))) [lN.IsHaarMeasure] (f : ArchimedeanGL₃ K (n + 1 + 1) → ℂ)
    (hi : ∀ g, Integrable (fun u : ArchUnipotent K (n + 1 + 1) => f (ArchimedeanAntidiagonal K (n + 1 + 1) * u.1 * g)) lN) (h' : ArchimedeanGL₃ K n) :
    ∃ c : ℝ, c ≠ 0 ∧ ArchimedeanWhittakerTheory.Jac lN f (archimedeanEmbedding (Nat.le_succ (n + 1)) (archimedeanEmbedding (Nat.le_succ n) h')) =
      (c : ℂ) * ArchimedeanWhittakerTheory.Jac (lY K (n + 1)) (AntidiagonalTranslatedSection f) (archimedeanEmbedding (Nat.le_succ n) h') := by
  obtain ⟨c0, hc0, hs⟩ := split (lY K (n + 1)) lN
  obtain ⟨H, hH⟩ : ∃ H, H = archimedeanEmbedding (Nat.le_succ n) h' := ⟨_, rfl⟩
  rw [← hH]
  obtain ⟨cH, hcH, hv⟩ := cv (H⁻¹)
  refine ⟨c0 * cH, mul_ne_zero (by exact_mod_cast hc0) hcH.ne', ?_⟩
  have hF : Integrable (fun u : ArchUnipotent K (n + 1 + 1) =>
      f (ArchimedeanAntidiagonal K (n + 1 + 1) * u.1 * archimedeanEmbedding (Nat.le_succ (n + 1)) H) * conj (cb false u.1)) lN :=
    (hi _).mul_bdd ((Complex.continuous_conj.comp ((RankinSelbergTheory.A1.continuous_cb false).comp continuous_subtype_val)).aestronglyMeasurable)
      (.of_forall fun u => norm_conj_unipotentCharacter_le_one _)
  have inner : ∀ v : ArchUnipotent K (n + 1), ∫ z : ArchimedeanColumn K (n + 1), f (ArchimedeanAntidiagonal K (n + 1 + 1) * (eN v * Jac.uC z).1 * archimedeanEmbedding (Nat.le_succ (n + 1)) H) *
      conj (cb false (eN v * Jac.uC z).1) = (cH : ℂ) * (AntidiagonalTranslatedSection f (ArchimedeanAntidiagonal K (n + 1) * v.1 * H) * conj (cb false v.1)) := fun v => by
    have e1 : ∀ z : ArchimedeanColumn K (n + 1), f (ArchimedeanAntidiagonal K (n + 1 + 1) * (eN v * Jac.uC z).1 * archimedeanEmbedding (Nat.le_succ (n + 1)) H) * conj (cb false (eN v * Jac.uC z).1) =
        conj (cb false v.1) * (P f (v.1 * H) (aC H⁻¹ z) * auxChoiceValue (aC H⁻¹ z)) := fun z => by
      have m1 : (eN v * Jac.uC z).1 = archimedeanEmbedding (Nat.le_succ (n + 1)) v.1 * (Jac.uC z).1 := rfl
      have ch : auxChoiceValue (aC H⁻¹ z) = auxChoiceValue z := by
        have := chz_aC_emI h' (aC H⁻¹ z)
        rw [← hH, aC_inv'] at this
        exact this.symm
      have k := archimedeanEmbedding_mul_columnUnipotent H (aC H⁻¹ z)
      rw [aC_inv'] at k
      rw [m1, conj_unipotentCharacter_embedding_mul_column, ch, P, archimedeanEmbedding_mul₂]
      simp only [mul_assoc]
      rw [k]
      ring
    simp only [e1, integral_const_mul]
    rw [hv (fun z => P f (v.1 * H) z * auxChoiceValue z)]
    have g1 : AntidiagonalTranslatedSection f (ArchimedeanAntidiagonal K (n + 1) * v.1 * H) = Phi f (v.1 * H) := by simp only [AntidiagonalTranslatedSection, mul_assoc, inv_mul_cancel_left]
    rw [g1, Phi, Complex.real_smul]
    ring
  rw [ArchimedeanWhittakerTheory.Jac, split_int hc0 hs hF]
  simp only [inner, integral_const_mul, ArchimedeanWhittakerTheory.Jac]
  rw [Complex.real_smul]
  push_cast
  ring

end ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator NNReal ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Jac
open AutomorphicRepresentationsGL RankinSelbergTheory
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem J_val1 (w) (r c : Fin m) : ((ArchimedeanAntidiagonal K m).1 w).val r c = if c = r.rev then 1 else 0 := by
  have : (ArchimedeanAntidiagonal K m).1 w = SymplecticTransfer.Jn m ℝ := SymplecticTransfer.map_antidiagonalMatrix _
  rw [this, SymplecticTransfer.Jn_val]
theorem J_val2 (w) (r c : Fin m) : ((ArchimedeanAntidiagonal K m).2 w).val r c = if c = r.rev then 1 else 0 := by
  have : (ArchimedeanAntidiagonal K m).2 w = SymplecticTransfer.Jn m ℂ := SymplecticTransfer.map_antidiagonalMatrix _
  rw [this, SymplecticTransfer.Jn_val]
theorem dec {M : ℝ} (hM : 0 ≤ M) {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {μ : Par K m} {f : ArchimedeanGL₃ K m → ℂ} (hc : Cone M μ)
    (hf : Sect e l μ f) : ∃ (C : ℝ) (r : ℕ), 0 ≤ C ∧ ∀ (Y : ArchimedeanUnipotentCoordinates K m) (g : ArchimedeanGL₃ K m),
      ‖f (ArchimedeanAntidiagonal K m * unipotentOfCoordinates₃ Y * g)‖ ≤ C * ht g ^ r * (1 + ‖Y‖) ^ (-M) := by
  obtain ⟨C0, h0, hC0⟩ := sect_bd hf
  choose C1 r1 h1 b1 using fun w : RP K => loc ((ArchimedeanAntidiagonal K m).1 w) (J_val1 w) (fun i => (μ.1 w i).re) M hM (fun i j hij => (hc i j hij).1 w)
  choose C2 r2 h2 b2 using fun w : CP K => loc ((ArchimedeanAntidiagonal K m).2 w) (J_val2 w) (fun i => (μ.2 w i).re) M hM (fun i j hij => (hc i j hij).2 w)
  have n1 : 0 ≤ ∏ w, C1 w := Finset.prod_nonneg fun w _ => h1 w
  have n2 : 0 ≤ ∏ w, C2 w := Finset.prod_nonneg fun w _ => h2 w
  refine ⟨C0 * ((∏ w, C1 w) * ∏ w, C2 w), ∑ w, r1 w + ∑ w, r2 w, mul_nonneg h0 (mul_nonneg n1 n2), fun Y g => ?_⟩
  have H := ht_ge g
  have a1 : ∀ w, 0 ≤ (1 + ‖Y.1 w‖) ^ (-M) := fun w => Real.rpow_nonneg (by positivity) _
  have a2 : ∀ w, 0 ≤ (1 + ‖Y.2 w‖) ^ (-M) := fun w => Real.rpow_nonneg (by positivity) _
  have P1 := prod_aux (p := fun w => LocalHarmonicAnalysis.Lr.ph (fun i => (μ.1 w i).re) ((ArchimedeanAntidiagonal K m * unipotentOfCoordinates₃ Y * g).1 w)) (C := C1)
    (a := fun w => (1 + ‖Y.1 w‖) ^ (-M)) (h := fun w => hL (g.1 w)) (r := r1) H (fun w => (LocalHarmonicAnalysis.Lr.L.sphericalFunction_pos _ _).le) h1 a1
    (fun w => one_le_hL₂ _) (hL_fst_le_ht g) (fun w => b1 w (Y.1 w) (g.1 w))
  have P2 := prod_aux (p := fun w => LocalHarmonicAnalysis.Lr.ph (fun i => (μ.2 w i).re) ((ArchimedeanAntidiagonal K m * unipotentOfCoordinates₃ Y * g).2 w)) (C := C2)
    (a := fun w => (1 + ‖Y.2 w‖) ^ (-M)) (h := fun w => hL (g.2 w)) (r := r2) H (fun w => (LocalHarmonicAnalysis.Lr.L.sphericalFunction_pos _ _).le) h2 a2
    (fun w => one_le_hL₂ _) (hL_snd_le_ht g) (fun w => b2 w (Y.2 w) (g.2 w))
  have hY := Y_aux Y hM
  have H0 : 0 ≤ ht g := by linarith
  refine (hC0 _).trans ?_
  calc _ ≤ C0 * (((∏ w, C1 w) * ht g ^ (∑ w, r1 w) * ∏ w, (1 + ‖Y.1 w‖) ^ (-M)) *
        ((∏ w, C2 w) * ht g ^ (∑ w, r2 w) * ∏ w, (1 + ‖Y.2 w‖) ^ (-M))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul P1 P2 (Finset.prod_nonneg fun w _ => (LocalHarmonicAnalysis.Lr.L.sphericalFunction_pos _ _).le)
          (mul_nonneg (mul_nonneg n1 (by positivity)) (Finset.prod_nonneg fun w _ => a1 w))) h0
    _ = C0 * ((∏ w, C1 w) * ∏ w, C2 w) * ht g ^ (∑ w, r1 w + ∑ w, r2 w) *
        ((∏ w, (1 + ‖Y.1 w‖) ^ (-M)) * ∏ w, (1 + ‖Y.2 w‖) ^ (-M)) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hY (mul_nonneg (mul_nonneg h0 (mul_nonneg n1 n2)) (by positivity))
theorem norm_unipotentCharacter (b : Bool) (u : ArchimedeanGL₃ K m) : ‖cb b u‖ = 1 := by
  unfold cb genericUnipotentCharacter
  split_ifs
  · exact Circle.norm_coe _
  · rw [RCLike.norm_conj]; exact Circle.norm_coe _
theorem ht_cont : Continuous (ht : ArchimedeanGL₃ K m → ℝ) := by
  have c : Continuous (rI : ArchimedeanGL₃ K m → ArchimedeanMatrixAlgebra₂ K m) := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) m).emb.continuous
  unfold ht
  exact (continuous_const.add c.norm).add (c.comp continuous_inv).norm
theorem conj_unipotentCharacter_mul_inv {u v : ArchimedeanGL₃ K m} (hu : IsArchimedeanUnitriangular u) (hv : IsArchimedeanUnitriangular v) : conj (cb false (u * v⁻¹)) = conj (cb false u) * cb false v := by
  have hi := LocalHarmonicAnalysis.StrongMultiplicityOne₂.chi_inv hv
  have e : genericUnipotentCharacter v⁻¹ = conj (genericUnipotentCharacter v) := by rw [← hi, Complex.conj_conj]
  simp only [cb, Bool.false_eq_true, if_false, Complex.conj_conj]
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.chi_mul hu hv.inv, e]
theorem jacquetIntegral_converges_in_cone : JacquetIntegralConeConvergence := by
  intro K _ _ m lN hl
  have M0 : (0 : ℝ) ≤ (Module.finrank ℝ (ArchimedeanUnipotentCoordinates K m) : ℝ) + 1 := by positivity
  refine ⟨(Module.finrank ℝ (ArchimedeanUnipotentCoordinates K m) : ℝ) + 1, fun e l μ f hc hf => ?_⟩
  set M : ℝ := (Module.finrank ℝ (ArchimedeanUnipotentCoordinates K m) : ℝ) + 1 with hMdef
  obtain ⟨C, r, h0, hb⟩ := dec M0 hc hf
  obtain ⟨c, hc0, hlN⟩ := haar_eq lN
  let B : ArchUnipotent K m → ℝ := fun u => (1 + ‖eY.symm u‖) ^ (-M)
  have iB : Integrable B lN := by
    rw [hlN]
    refine Integrable.smul_measure_nnreal ?_
    rw [integrable_unipotentCoordinateMeasure_iff]
    have e1 : (fun Y : ArchimedeanUnipotentCoordinates K m => B (eY Y)) = fun Y => (1 + ‖Y‖) ^ (-M) := funext fun Y => by simp only [B, eY.symm_apply_apply]
    rw [e1]
    exact integrable_one_add_norm (by rw [hMdef]; linarith)
  have B0 : ∀ u, 0 ≤ B u := fun u => Real.rpow_nonneg (by positivity) _
  have hbu : ∀ (u : ArchUnipotent K m) g, ‖f (ArchimedeanAntidiagonal K m * u.1 * g)‖ ≤ C * ht g ^ r * B u := fun u g => by
    obtain ⟨Y, rfl⟩ := eY.surjective u
    have := hb Y g
    simpa only [B, eY.symm_apply_apply, eY_val_eq_uY] using this
  have cf : ∀ g, Continuous fun u : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * u.1 * g) := fun g =>
    hf.1.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have hi : ∀ g, Integrable (fun u : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * u.1 * g)) lN := fun g =>
    (iB.const_mul (C * ht g ^ r)).mono' (cf g).aestronglyMeasurable (.of_forall fun u => hbu u g)
  have cc : Continuous fun u : ArchUnipotent K m => conj (cb false u.1) :=
    Complex.continuous_conj.comp ((RankinSelbergTheory.A1.continuous_cb false).comp continuous_subtype_val)
  have n1 : ∀ u : ArchUnipotent K m, ‖conj (cb false u.1)‖ = 1 := fun u => by rw [RCLike.norm_conj, norm_unipotentCharacter]
  refine ⟨?_, ?_, C * ∫ u, B u ∂lN, r, fun g => ⟨hi g, ?_⟩⟩
  · have : SecondCountableTopology (GL (Fin m) ℝ) := LocalHarmonicAnalysis.NumberFieldFlath.val_emb.secondCountableTopology
    have : SecondCountableTopology (GL (Fin m) ℂ) := LocalHarmonicAnalysis.NumberFieldFlath.val_emb.secondCountableTopology
    refine continuous_iff_continuousAt.2 fun g₀ => ?_
    have hnear : ∀ᶠ g in 𝓝 g₀, ht g < ht g₀ + 1 := ht_cont.continuousAt.eventually (Iio_mem_nhds (lt_add_one _))
    refine continuousAt_of_dominated (bound := fun u => C * (ht g₀ + 1) ^ r * B u) (.of_forall fun g => ((cf g).mul cc).aestronglyMeasurable)
      (hnear.mono fun g hg => .of_forall fun u => ?_) (iB.const_mul _) (.of_forall fun u => ?_)
    · rw [norm_mul, n1, mul_one]
      refine (hbu u g).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h0) (B0 u))
      exact pow_le_pow_left₀ (by linarith [ht_ge g]) hg.le r
    · refine Continuous.continuousAt ?_
      exact (hf.1.comp (continuous_const.mul continuous_id)).mul continuous_const
  · intro u hu g
    let v : ArchUnipotent K m := ⟨u, L1.mem_archimedeanUnipotent_iff.2 hu⟩
    have := L1.archimedeanUnipotent_haar_isMulRightInvariant lN
    have : MeasurableMul (ArchUnipotent K m) := ⟨fun c => (continuous_const_mul c).measurable, fun c => (continuous_mul_const c).measurable⟩
    have e := integral_mul_right_eq_self (μ := lN)
      (fun x : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * x.1 * g) * conj (cb false (x.1 * u⁻¹))) v
    have e2 : (fun x : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * (x * v).1 * g) * conj (cb false ((x * v).1 * u⁻¹))) =
        fun x : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * x.1 * (u * g)) * conj (cb false x.1) := funext fun x => by
      have : (x * v).1 = x.1 * u := rfl
      rw [this, mul_inv_cancel_right]; simp only [mul_assoc]
    rw [e2] at e
    show (∫ x : ArchUnipotent K m, f (ArchimedeanAntidiagonal K m * x.1 * (u * g)) * conj (cb false x.1) ∂lN) = cb false u * ∫ x : ArchUnipotent K m, f (ArchimedeanAntidiagonal K m * x.1 * g) * conj (cb false x.1) ∂lN
    rw [e, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    show f (ArchimedeanAntidiagonal K m * x.1 * g) * conj (cb false (x.1 * u⁻¹)) = cb false u * (f (ArchimedeanAntidiagonal K m * x.1 * g) * conj (cb false x.1))
    rw [conj_unipotentCharacter_mul_inv (L1.mem_archimedeanUnipotent_iff.1 x.2) hu]
    ring
  · calc ∫ u, ‖f (ArchimedeanAntidiagonal K m * u.1 * g)‖ ∂lN ≤ ∫ u, C * ht g ^ r * B u ∂lN :=
          integral_mono (hi g).norm (iB.const_mul _) fun u => hbu u g
      _ = C * (∫ u, B u ∂lN) * ht g ^ r := by rw [integral_const_mul]; ring
end ArchimedeanWhittakerTheory.Jac
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator NNReal ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Jac
open AutomorphicRepresentationsGL RankinSelbergTheory
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
theorem norm_le_row {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {x : Matrix (Fin n) (Fin n) 𝕜} {R : ℝ} (h0 : 0 ≤ R) (h : ∀ a, ∑ c, ‖x a c‖ ≤ R) : ‖x‖ ≤ R := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i => ∑ j, ‖x i j‖₊) ≤ R.toNNReal := Finset.sup_le fun a _ => NNReal.coe_le_coe.1 (by
    rw [Real.coe_toNNReal _ h0]
    simpa only [NNReal.coe_sum, coe_nnnorm] using h a)
  exact (NNReal.coe_le_coe.2 this).trans_eq (Real.coe_toNNReal _ h0)
theorem norm_uG_le {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (y : AboveDiagonalIndex₃ n → 𝕜) : ‖(uG y).val‖ ≤ 1 + n * ‖y‖ := by
  refine norm_le_row (by positivity) fun a => ?_
  have h1 : ∀ c, ‖(1 : Matrix (Fin n) (Fin n) 𝕜) a c‖ = if c = a then 1 else 0 := fun c => by
    by_cases h : c = a
    · subst h; simp
    · simp [h, Matrix.one_apply_ne (Ne.symm h)]
  have h2 : ∀ c, ‖sU y a c‖ ≤ ‖y‖ := fun c => by
    unfold sU
    split_ifs with h
    · exact norm_le_pi_norm y _
    · simp
  calc ∑ c, ‖(uG y).val a c‖ ≤ ∑ c, (‖(1 : Matrix (Fin n) (Fin n) 𝕜) a c‖ + ‖y‖) := Finset.sum_le_sum fun c _ => by
        rw [unitriangularOf_val, Matrix.add_apply]
        exact (norm_add_le _ _).trans (add_le_add_right (h2 c) _)
    _ = 1 + n * ‖y‖ := by
        rw [Finset.sum_add_distrib]
        simp [h1]
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem norm_rI_uY_le (Y : ArchimedeanUnipotentCoordinates K m) : ‖rI (unipotentOfCoordinates₃ Y)‖ ≤ 1 + m * ‖Y‖ := by
  have h0 : 0 ≤ 1 + m * ‖Y‖ := by positivity
  have e1 : ∀ w, ‖Y.1 w‖ ≤ ‖Y‖ := fun w => (norm_le_pi_norm Y.1 w).trans (norm_fst_le Y)
  have e2 : ∀ w, ‖Y.2 w‖ ≤ ‖Y‖ := fun w => (norm_le_pi_norm Y.2 w).trans (norm_snd_le Y)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg h0).2 fun w => ?_) ((pi_norm_le_iff_of_nonneg h0).2 fun w => ?_)
  · exact (norm_uG_le (Y.1 w)).trans (by nlinarith [e1 w])
  · exact (norm_uG_le (Y.2 w)).trans (by nlinarith [e2 w])
def Dec : Prop := ∀ (K : Type) [Field K] [NumberField K] (m M : ℕ), ∃ c : ℝ, ∀ e l μ f, Cone c μ → Sect e l μ f →
  ∃ (C : ℝ) (r : ℕ), ∀ u, IsArchimedeanUnitriangular u → ∀ g, ‖f (ArchimedeanAntidiagonal K m * u * g)‖ ≤ C * ht g ^ r * (1 + ‖rI u‖) ^ (-(M : ℝ))
theorem dec_all : Dec := by
  intro K _ _ m M
  refine ⟨M, fun e l μ f hc hf => ?_⟩
  obtain ⟨C, r, h0, hb⟩ := dec (Nat.cast_nonneg M) hc hf
  have D0 : (0 : ℝ) < m + 2 := by positivity
  refine ⟨C * ((m : ℝ) + 2) ^ (M : ℝ), r, fun u hu g => ?_⟩
  obtain ⟨Y, hY⟩ := eY.surjective (⟨u, L1.mem_archimedeanUnipotent_iff.2 hu⟩ : ArchUnipotent K m)
  have eu : unipotentOfCoordinates₃ Y = u := congrArg Subtype.val hY
  rw [← eu]
  have h1 : 1 + ‖rI (unipotentOfCoordinates₃ Y)‖ ≤ ((m : ℝ) + 2) * (1 + ‖Y‖) := by
    have := norm_rI_uY_le Y
    have : 0 ≤ ‖Y‖ := norm_nonneg Y
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have p1 : 0 < 1 + ‖rI (unipotentOfCoordinates₃ Y)‖ := by positivity
  have p2 : 0 < 1 + ‖Y‖ := by positivity
  have h2 : (((m : ℝ) + 2) * (1 + ‖Y‖)) ^ (-(M : ℝ)) ≤ (1 + ‖rI (unipotentOfCoordinates₃ Y)‖) ^ (-(M : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos p1 h1 (by simp)
  rw [Real.mul_rpow D0.le p2.le, Real.rpow_neg D0.le] at h2
  have h3 : (1 + ‖Y‖) ^ (-(M : ℝ)) ≤ ((m : ℝ) + 2) ^ (M : ℝ) * (1 + ‖rI (unipotentOfCoordinates₃ Y)‖) ^ (-(M : ℝ)) := by
    have q : 0 < ((m : ℝ) + 2) ^ (M : ℝ) := Real.rpow_pos_of_pos D0 _
    have := mul_le_mul_of_nonneg_left h2 q.le
    rwa [← mul_assoc, mul_inv_cancel₀ q.ne', one_mul] at this
  have H : 0 ≤ C * ht g ^ r := mul_nonneg h0 (pow_nonneg (by linarith [ht_ge g]) r)
  refine (hb Y g).trans ((mul_le_mul_of_nonneg_left h3 H).trans (le_of_eq ?_))
  ring
end ArchimedeanWhittakerTheory.Jac
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator ComplexConjugate NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory.Jac
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K]

def S (K : Type) [Field K] [NumberField K] (n : ℕ) : Prop := ∀ (lN : Measure (ArchUnipotent K (n + 1))), lN.IsHaarMeasure →
  ∃ c : ℝ, ∀ e l μ f, ArchimedeanWhittakerTheory.Cone c μ → ArchimedeanWhittakerTheory.Sect e l μ f → (∀ h, ArchimedeanWhittakerTheory.Jac lN f (archimedeanEmbedding (Nat.le_succ n) h) = 0) → f = 0

theorem chz_aC_eq_circle_exp {n : ℕ} (γ : ArchimedeanGL₃ K (n + 1)) (z : ArchimedeanColumn K (n + 1)) :
    auxChoiceValue (aC γ z) = (Circle.exp (2 * Real.pi * pr (lastRow₂ γ) z) : ℂ) := by
  simp only [auxChoiceValue, cb, Bool.false_eq_true, if_false, Complex.conj_conj]; rw [chi_aC]

theorem rightTranslate_eq_partial_fourier {n : ℕ} (f : ArchimedeanGL₃ K (n + 1 + 1) → ℂ) (x γ : ArchimedeanGL₃ K (n + 1)) : ∃ c : ℝ, 0 < c ∧
    Phi (rt f γ) (x * γ⁻¹) = (c : ℂ) * ∫ z, P f x z * (Circle.exp (2 * Real.pi * pr (lastRow₂ γ) z) : ℂ) := by
  obtain ⟨c, hc, hv⟩ := cv γ⁻¹
  refine ⟨c, hc, ?_⟩
  have e1 : ∀ z : ArchimedeanColumn K (n + 1), P (rt f γ) (x * γ⁻¹) z * auxChoiceValue z =
      P f x (aC γ⁻¹ z) * (Circle.exp (2 * Real.pi * pr (lastRow₂ γ) (aC γ⁻¹ z)) : ℂ) := fun z => by
    have k := archimedeanEmbedding_mul_columnUnipotent γ (aC γ⁻¹ z)
    rw [aC_inv'] at k
    have ch : auxChoiceValue z = (Circle.exp (2 * Real.pi * pr (lastRow₂ γ) (aC γ⁻¹ z)) : ℂ) := by
      rw [← chz_aC_eq_circle_exp, aC_inv']
    rw [ch]
    congr 1
    simp only [P, rt]
    rw [mul_assoc (ArchimedeanAntidiagonal K (n + 1 + 1) * _), ← k, ← mul_assoc, mul_assoc (ArchimedeanAntidiagonal K (n + 1 + 1)), ← archimedeanEmbedding_mul₂, inv_mul_cancel_right]
  simp only [Phi, e1]
  rw [hv (fun z => P f x z * (Circle.exp (2 * Real.pi * pr (lastRow₂ γ) z) : ℂ)), Complex.real_smul]

theorem step (n : ℕ) (IH : S K n) : S K (n + 1) := by
  intro lN hl
  obtain ⟨c1, hc1⟩ := IH (lY K (n + 1)) inferInstance
  obtain ⟨c2, hc2⟩ := ArchimedeanWhittakerTheory.Jac.jacquetIntegral_converges_in_cone K (n + 1 + 1) lN hl
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ, M0 = (Module.finrank ℝ (ArchimedeanColumn K (n + 1)) : ℝ) + 1 := ⟨_, rfl⟩
  have hM : (Module.finrank ℝ (ArchimedeanColumn K (n + 1)) : ℝ) < M0 := by rw [hM0]; exact lt_add_one _
  have hM0' : 0 ≤ M0 := by rw [hM0]; positivity
  refine ⟨max (max c1 c2) M0, fun e l μ f hc hf hJ => ?_⟩
  have co1 : ArchimedeanWhittakerTheory.Cone c1 (shP μ) := cone_sh (cone_mono hc ((le_max_left _ _).trans (le_max_left _ _)))
  have co2 : ArchimedeanWhittakerTheory.Cone c2 μ := cone_mono hc ((le_max_right _ _).trans (le_max_left _ _))
  have coM : ArchimedeanWhittakerTheory.Cone M0 μ := cone_mono hc (le_max_right _ _)
  have hG : ∀ γ : ArchimedeanGL₃ K (n + 1), AntidiagonalTranslatedSection (rt f γ) = 0 := fun γ => by
    have hfγ := sect_rt_of_sect hf γ
    obtain ⟨C, r, hC, hb⟩ := ArchimedeanWhittakerTheory.Jac.dec hM0' coM hfγ
    obtain ⟨-, -, C', r', hi⟩ := hc2 e l μ (rt f γ) co2 hfγ
    refine hc1 (shE e) (shL l) (shP μ) (AntidiagonalTranslatedSection (rt f γ)) co1 (sect_Gs_of_sect hb hC hM0' hM hfγ) fun h' => ?_
    obtain ⟨c, hc0, hcJ⟩ := jac_split lN (rt f γ) (fun g => (hi g).1) h'
    have h0 : ArchimedeanWhittakerTheory.Jac lN (rt f γ) (archimedeanEmbedding (Nat.le_succ (n + 1)) (archimedeanEmbedding (Nat.le_succ n) h')) = 0 := by
      rw [jacquetIntegral_rightTranslate_embedding, ← archimedeanEmbedding_mul₂]; exact hJ _
    rw [hcJ] at h0
    exact (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast hc0)
  have hFT : ∀ (x γ : ArchimedeanGL₃ K (n + 1)), ∫ z, P f x z * (Circle.exp (2 * Real.pi * pr (lastRow₂ γ) z) : ℂ) = 0 := fun x γ => by
    obtain ⟨c, hc0, hc⟩ := rightTranslate_eq_partial_fourier f x γ
    have h0 : Phi (rt f γ) (x * γ⁻¹) = 0 := by
      have := congrFun (hG γ) (ArchimedeanAntidiagonal K (n + 1) * (x * γ⁻¹))
      simpa only [AntidiagonalTranslatedSection, inv_mul_cancel_left, Pi.zero_apply] using this
    rw [hc] at h0
    exact (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast hc0.ne')
  obtain ⟨C, r, hC, hb⟩ := ArchimedeanWhittakerTheory.Jac.dec hM0' coM hf
  have hP : ∀ x, P f x = 0 := fun x =>
    P_zero hf.1 hb hC hM0' hM x fun ξ => row_dense (cont_ξ hf.1 hb hC hM0' hM x) (fun ξ h1 h2 => by
      obtain ⟨γ, rfl⟩ := exists_lrow_eq_of_last_ne_zero ξ h1 h2; exact hFT x γ) ξ
  exact van_all hf.1 fun g h1 h2 => van_cell hf (fun x z => congrFun (hP x) z) g h1 h2

end ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator ComplexConjugate NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory.Jac
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K]

theorem fin1_eq {𝕜 : Type} [RCLike 𝕜] {u : GL (Fin 1) 𝕜} (h : SymplecticTransfer.UniT u) : u = 1 :=
  Units.ext (by ext i j; fin_cases i; fin_cases j; simpa using h 0 0 le_rfl)

theorem unipotent_size_one_eq_one (u : ArchUnipotent K 1) : u = 1 := by
  have h := L1.mem_archimedeanUnipotent_iff.1 u.2
  exact Subtype.ext (Prod.ext (funext fun w => fin1_eq (h.1 w)) (funext fun w => fin1_eq (h.2 w)))

theorem base : S K 0 := by
  intro lN hl
  refine ⟨0, fun e l μ f _ hf hJ => ?_⟩
  have hsub : Subsingleton (ArchUnipotent K 1) := ⟨fun a b => (unipotent_size_one_eq_one a).trans (unipotent_size_one_eq_one b).symm⟩
  have hfin : Finite (ArchUnipotent K 1) := Finite.of_subsingleton
  have hJ1 : f (ArchimedeanAntidiagonal K 1) = 0 := by
    have := hJ 1
    rw [archimedeanEmbedding_one, ArchimedeanWhittakerTheory.Jac] at this
    have e : ∀ u : ArchUnipotent K 1, f (ArchimedeanAntidiagonal K 1 * u.1 * 1) * conj (cb false u.1) = f (ArchimedeanAntidiagonal K 1) := fun u => by
      rw [unipotent_size_one_eq_one u]; simp [cb, LocalHarmonicAnalysis.StrongMultiplicityOne₂.chi_one]
    simp only [e, integral_const] at this
    have hJ0 := this
    have h1 : lN Set.univ ≠ 0 := isOpen_univ.measure_ne_zero lN Set.univ_nonempty
    have hcs : CompactSpace (ArchUnipotent K 1) := Finite.compactSpace
    have h2 : lN Set.univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
    rcases smul_eq_zero.1 hJ0 with h | h
    · exfalso
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h
      exact h.elim h1 h2
    · exact h
  funext g
  have hB : ArchimedeanWhittakerTheory.InArchimedeanBorel (g * (ArchimedeanAntidiagonal K 1)⁻¹) :=
    ⟨fun w i j hij => absurd hij (by fin_cases i; fin_cases j; decide),
      fun w i j hij => absurd hij (by fin_cases i; fin_cases j; decide)⟩
  have := hf.2 (g * (ArchimedeanAntidiagonal K 1)⁻¹) (ArchimedeanAntidiagonal K 1) hB
  rw [inv_mul_cancel_right] at this
  rw [this, hJ1, mul_zero]; rfl

theorem jacquetIntegral_injective_rank (n : ℕ) : S K n := by
  induction n with
  | zero => exact base
  | succ n ih => exact step n ih

theorem jacquetIntegral_injective : ArchimedeanWhittakerTheory.PrincipalSeriesKirillovFaithful := fun K _ _ n lN hl => jacquetIntegral_injective_rank n lN hl

end ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
end
end
