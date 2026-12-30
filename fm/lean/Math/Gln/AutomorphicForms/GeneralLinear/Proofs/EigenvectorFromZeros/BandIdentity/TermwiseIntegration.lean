import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.TermBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.BandIdentityComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem arg_tr (K : AdelicBasicFacts) {X : Dat k m} (hB : X.Bas) {g : G k (m + 1)} (hg : Ofs X.S g) (h : G k m) (x : GL (Fin m) (X.v.adicCompletion k)) :
    uh h * g * uh (finitePlaceEmbedding X.v x) = uh (h * finitePlaceEmbedding X.v x) * g := by
  rw [mul_assoc, mul_comm_adelicBlockEmbed_localEmbed K.cmp hg hB.mem, ← mul_assoc, map_mul]

theorem Apart [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hR : St_hpR) (hA : St_Acv) (hm : 0 < m) (X : Dat k m) (hB : X.Bas) (hD : X.Dec) (hV : X.Van)
    (g : G k (m + 1)) (hg : g ∈ Y1 X.S) (φ : G k m → ℂ) (hφ : Continuous φ) (Cφ : ℝ) (hφb : ∀ h, ‖φ h‖ ≤ Cφ) (a b : ℝ) :
    IntegrableOn (fun h => X.A (uh h * g) * φ h) {h | lnd h ∈ Set.Icc a b} (qm k m m) ∧
    HasSum (fun j => X.α ^ j * bd (fun h => hp (ep X.v X.ϖ) m j X.Φ (uh h * g) * φ h) a b)
      (bd (fun h => X.A (uh h * g) * φ h) a b) := by
  obtain ⟨C0, hC0, hF⟩ := hpF K hR X hB g hg.2
  obtain ⟨J, hJ⟩ := hA k m X hB hV g (trivialOnSet_subset_centreMirabolicSet hg) a
  have hz : ∀ j ≥ J, ∀ h, a ≤ lnd h → hp (ep X.v X.ϖ) m j X.Φ (uh h * g) = 0 := fun j hj h hh => by
    have := hJ j hj h 0 hh
    rwa [col_zero, one_mul] at this
  have hM : ∀ j : ℕ, ∃ M : ℝ, ∀ h, lnd h ∈ Set.Icc a b → ‖X.α ^ j * hp (ep X.v X.ϖ) m j X.Φ (uh h * g) * φ h‖ ≤ M := by
    intro j
    obtain ⟨C, hC, hb⟩ := F_bd hD hg.2 0 (b + j * Real.log (q X.v))
    refine ⟨‖X.α ^ j‖ * (C0 ^ j * (C * 1)) * Cφ, fun h hh => ?_⟩
    have h1 := (hF j).1.2.2 ((0 : ℕ) : ℝ) _ C hC hb h (by linarith [hh.2])
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero] at h1
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (hφb h) (norm_nonneg _) (by positivity)
  choose M hM using hM
  have := ser K hm (fun j h => X.α ^ j * hp (ep X.v X.ϖ) m j X.Φ (uh h * g)) (fun j => continuous_const.mul (hF j).1.1) φ hφ a b
    (fun j => if j < J then M j else 0)
    (summable_of_ne_finset_zero (s := Finset.range J) fun j hj => by
      rw [Finset.mem_range] at hj; exact if_neg hj)
    (fun j h hh => by
      split_ifs with hj
      · exact hM j h hh
      · rw [hz j (not_lt.mp hj) h hh.1]; simp)
  refine ⟨this.1, ?_⟩
  have e : ∀ j, bd (fun h => X.α ^ j * hp (ep X.v X.ϖ) m j X.Φ (uh h * g) * φ h) a b =
      X.α ^ j * bd (fun h => hp (ep X.v X.ϖ) m j X.Φ (uh h * g) * φ h) a b := fun j => by
    unfold bd; simp only [mul_assoc]; exact integral_const_mul _ _
  have h2 := this.2
  simp only [e] at h2
  exact h2

theorem hasSum_band_series [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hR : St_hpR) (hm : 0 < m) (X : Dat k m) (hB : X.Bas) (hD : X.Dec)
    (g : G k (m + 1)) (hg : g ∈ Y1 X.S) (φ : G k m → ℂ) (hφ : Continuous φ) (Cφ : ℝ) (hφb : ∀ h, ‖φ h‖ ≤ Cφ) (a b : ℝ) :
    IntegrableOn (fun h => X.B (uh h * g) * φ h) {h | lnd h ∈ Set.Icc a b} (qm k m m) ∧
    HasSum (fun j => (((-X.α) ^ m)⁻¹ * √(q X.v) ^ m : ℂ) *
        (X.α⁻¹ ^ j * bd (fun h => hp (ep' X.v X.ϖ) m j X.Φ (uh (h * finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)) * g) * φ h) a b))
      (bd (fun h => X.B (uh h * g) * φ h) a b) := by
  obtain ⟨C0, hC0, hF⟩ := hpF K hR X hB g hg.2
  have hq := (K.q1 k).1 X.v
  have hw : 0 < Real.log (q X.v) := Real.log_pos (by linarith)
  set w := Real.log (q X.v) with hwd
  set y := Real.exp (-w) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y < 1 := by rw [hy, Real.exp_lt_one_iff]; linarith
  set A0 := ‖X.α‖⁻¹ * C0 with hA0
  have hA00 : 0 ≤ A0 := by positivity
  obtain ⟨ν, hν⟩ := exists_pow_lt_of_lt_one (x := 1 / (A0 + 1)) (by positivity) hy1
  have hρ0 : 0 ≤ A0 * y ^ ν := by positivity
  have hρ1 : A0 * y ^ ν < 1 := by
    have h1 : A0 * y ^ ν ≤ A0 * (1 / (A0 + 1)) := mul_le_mul_of_nonneg_left hν.le hA00
    have h2 : A0 * (1 / (A0 + 1)) < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith
  obtain ⟨C, hC, hb⟩ := F_bd hD hg.2 ν b
  have hCφ : 0 ≤ Cφ := (norm_nonneg _).trans (hφb 1)
  have hlt : ∀ h : G k m, lnd (h * finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)) = lnd h - m * w := fun h => by
    rw [logDet_mul_eq_add₂ K.ln, logDet_diagonal_uniformiser K X.v X.ϖ hB.unif]; ring
  have hbd : ∀ (j : ℕ) h, lnd h ∈ Set.Icc a b →
      ‖X.α⁻¹ ^ j * hp (ep' X.v X.ϖ) m j X.Φ (uh (h * finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)) * g) * φ h‖ ≤
        (A0 * y ^ ν) ^ j * (C * Real.exp (ν * b) * Cφ) := by
    intro j h hh
    have hmw : 0 ≤ (m : ℝ) * w := by positivity
    have hjw : 0 ≤ (j : ℝ) * w := by positivity
    have h1 := (hF j).2.2.2 (ν : ℝ) b C hC hb (h * finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)) (by rw [hlt]; linarith [hh.2])
    have h2 : Real.exp (ν * (lnd (h * finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)) - j * w)) ≤ Real.exp (ν * b) * (y ^ ν) ^ j := by
      rw [hy, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hlt]
      have : (ν : ℝ) * (lnd h - m * w) ≤ ν * b := mul_le_mul_of_nonneg_left (by linarith [hh.2]) (Nat.cast_nonneg _)
      nlinarith
    have h3 : ‖hp (ep' X.v X.ϖ) m j X.Φ (uh (h * finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)) * g)‖ ≤ C0 ^ j * (C * (Real.exp (ν * b) * (y ^ ν) ^ j)) :=
      h1.trans (by gcongr)
    rw [norm_mul, norm_mul, norm_pow, norm_inv]
    calc ‖X.α‖⁻¹ ^ j * ‖hp (ep' X.v X.ϖ) m j X.Φ (uh (h * finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)) * g)‖ * ‖φ h‖
        ≤ ‖X.α‖⁻¹ ^ j * (C0 ^ j * (C * (Real.exp (ν * b) * (y ^ ν) ^ j))) * Cφ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) (hφb h) (norm_nonneg _) (by positivity)
      _ = (A0 * y ^ ν) ^ j * (C * Real.exp (ν * b) * Cφ) := by rw [hA0, mul_pow, mul_pow]; ring
  have := ser K hm (fun j h => X.α⁻¹ ^ j * hp (ep' X.v X.ϖ) m j X.Φ (uh (h * finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)) * g))
    (fun j => continuous_const.mul ((hF j).2.1.comp (continuous_mul_const _))) φ hφ a b
    (fun j => (A0 * y ^ ν) ^ j * (C * Real.exp (ν * b) * Cφ))
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_right _) hbd
  have e : (fun h => X.B (uh h * g) * φ h) = fun h => (((-X.α) ^ m)⁻¹ * √(q X.v) ^ m : ℂ) *
      ((∑' j, X.α⁻¹ ^ j * hp (ep' X.v X.ϖ) m j X.Φ (uh (h * finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)) * g)) * φ h) :=
    funext fun h => by simp only [Dat.B, arg_tr K hB hg.2]; ring
  have e' : ∀ j, bd (fun h => X.α⁻¹ ^ j * hp (ep' X.v X.ϖ) m j X.Φ (uh (h * finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)) * g) * φ h) a b =
      X.α⁻¹ ^ j * bd (fun h => hp (ep' X.v X.ϖ) m j X.Φ (uh (h * finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)) * g) * φ h) a b := fun j => by
    unfold bd; simp only [mul_assoc]; exact integral_const_mul _ _
  rw [e]
  refine ⟨this.1.const_mul _, ?_⟩
  have h2 := this.2.mul_left (((-X.α) ^ m)⁻¹ * √(q X.v) ^ m : ℂ)
  simp only [e'] at h2
  have e3 : ∀ f : G k m → ℂ, bd (fun h => (((-X.α) ^ m)⁻¹ * √(q X.v) ^ m : ℂ) * f h) a b =
      (((-X.α) ^ m)⁻¹ * √(q X.v) ^ m : ℂ) * bd f a b := fun f => by unfold bd; exact integral_const_mul _ _
  rw [e3]
  exact h2

end GeneralLinearForms.Proofs₂.BandIdentityComparison
