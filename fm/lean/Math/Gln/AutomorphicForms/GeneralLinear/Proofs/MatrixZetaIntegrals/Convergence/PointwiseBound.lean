import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Convergence.WeightLowerBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MatrixZetaIntegrals
open GeneralLinearForms.Proofs₂.ReductionIntegrability (box_mul box_mono one_box realIdele_mem_box logNorm_inv_eq_neg logNorm_prod_eq_sum)
open GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant (mem_box_of_dg_mem_Om)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem realMajorantWeight_nonneg (P₁ P₂ : ℕ) (τ : ℝ) (ξ : X k n) : 0 ≤ AwR P₁ P₂ τ ξ :=
  mul_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg (decayFunction_nonneg₂ _ _ _) (Real.exp_pos _).le) (Finset.prod_nonneg fun i _ => decayFunction_nonneg₂ _ _ _)

theorem fin {X S Es Rp Kx u W c Λp : ℝ} (h1 : X ≤ S * (Es * Rp) * Kx) (hA : S ≤ u * W) (hE : u * Rp ≤ c * Λp)
    (h2 : 0 ≤ Es) (h3 : 0 ≤ Rp) (h4 : 0 ≤ Kx) (h5 : 0 ≤ W) : X ≤ Λp * (c * Kx * (W * Es)) := by
  calc X ≤ S * (Es * Rp) * Kx := h1
    _ ≤ (u * W) * (Es * Rp) * Kx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (mul_nonneg h2 h3)) h4
    _ = (u * Rp) * (W * Es * Kx) := by ring
    _ ≤ (c * Λp) * (W * Es * Kx) := mul_le_mul_of_nonneg_right hE (mul_nonneg (mul_nonneg h5 h2) h4)
    _ = _ := by ring

theorem pt (B : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (hm : MatApi (Ad k) n) (ho : OmApi k n) (C : ℝ) (hC : 1 ≤ C) (P₁ P₂ : ℕ) (τ : ℝ)
    (hτ : 0 ≤ τ) : ∃ K : ℝ, 0 < K ∧ ∀ (y o : G k n) (t₀ : Fin n → (Ad k)ˣ), Uni y → o ∈ BoundedEntriesSet₂ C →
      (∀ p, IsIntegralAdele₂ (MatrixZetaIntegrals.vec (y * dg t₀ * o).val p)) →
      ∃ s : (Ad k)ˣ, ∀ (c : Fin n → (Ad k)ˣ) (x : Fin (n * n) → Ad k), (dg c : G k n) ∈ BoundedEntriesSet₂ 2 →
        (∀ p, (s⁻¹).val * (x p - ctr (y * dg t₀) c p) ∈ box 1) →
        ((t₀ * c, x), y * dg t₀ * o) ∈ TriangularIncidenceSet (k := k) (n := n) (n * C * C1 n) ∧
        gzMatrixProd (P₁ * (n * n) + P₂ * n + n * (Module.finrank ℚ k * (n * n))) (y * dg t₀ * o) *
          Real.exp ((τ + n * n) * lnd (y * dg t₀ * o)) ≤ K * (AwR P₁ P₂ τ (t₀ * c, x) * Real.exp (ln s) ^ (n * n)) := by
  set d := Module.finrank ℚ k with hd
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 Module.finrank_pos
  set a := P₁ * (n * n) + P₂ * n with ha
  set c₂ : ℝ := 2 * n * C + 4 with hc₂
  set c₃ : ℝ := (n + 1) * (n.factorial * (n * C + 1) ^ n) with hc₃
  set κ₀ : ℝ := d * Real.log (n.factorial * C ^ n) with hκ₀
  set κ₁ : ℝ := n * (d * Real.log 2) with hκ₁
  have hC0 : 0 ≤ C := by linarith
  have hc₂0 : 0 < c₂ := by positivity
  have hc₃0 : 0 < c₃ := by positivity
  refine ⟨c₂ ^ a * c₃ ^ (d * (n * n)) * Real.exp ((τ + n * n) * κ₀ + τ * κ₁), by positivity, ?_⟩
  intro y o t₀ hy hoo hI
  set b := y * dg t₀ with hbdef
  set Λ := Lam (b * o) with hΛdef
  have hΛ : 1 ≤ Λ := Lam_one _
  set h : ℝ := n * (Λ * C) + 1 with hh
  have h0 : 0 ≤ (n : ℝ) * (Λ * C) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) hC0)
  have h1 : 1 ≤ h := by linarith
  set z : ℝ := n.factorial * h ^ n with hz
  have hz1 : 1 ≤ z := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.factorial_pos n)) (one_le_pow₀ h1)
  set R : ℝ := (n + 1) * z with hR
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hzR : z ≤ R := by rw [hR]; nlinarith
  have hR0 : 0 < R := by linarith
  set r : ℝ := d * Real.log R with hr
  have hexp : Real.exp (r / d) = R := by rw [hr, mul_div_cancel_left₀ _ hdR.ne', Real.exp_log hR0]
  have hb : ∀ i j, b.val i j ∈ box h := b_box B b o hoo hI
  refine ⟨GeneralLinearGroup.det b * zr k (-r), fun c x hc hx => ⟨?_, ?_⟩⟩
  · refine alg B hl hm ho y o t₀ c x hy hoo hc h1 hb (by rw [hexp, hR]; nlinarith) fun i j hij => ?_
    have := hx (finProdFinEquiv (i, j))
    unfold ctr at this
    rwa [(dm i j).1, (dm i j).2, if_pos hij] at this
  set s := GeneralLinearGroup.det b * zr k (-r) with hs
  have hsb : s.val ∈ box 1 := by
    have e0 : s.val = b.val.det * (zr k (-r)).val := by rw [hs, Units.val_mul]; rfl
    rw [e0]
    refine box_mono ?_ (box_mul (box_det B b.val hb) (realIdele_mem_box hl (-r)))
    rw [neg_div, Real.exp_neg, hexp, mul_inv_le_iff₀ hR0, one_mul]; exact hzR
  have hcb := fun i => mem_box_of_dg_mem_Om hc i
  set D : ℝ := 2 * h + 1 with hD
  have hctr : ∀ p, ctr b c p ∈ box (h * 2) := fun p => by
    unfold ctr; split_ifs
    · exact box_mul (hb _ _) (hcb _).1
    · exact box_zero (by linarith)
  have hxp : ∀ p, x p ∈ box D := fun p => by
    have e : x p = ctr b c p + s.val * ((s⁻¹).val * (x p - ctr b c p)) := by
      rw [← mul_assoc, Units.mul_inv, one_mul]; ring
    rw [e]
    exact box_mono (by rw [hD]; linarith) (box_add B (hctr p) (box_mul hsb (hx p)))
  have htp : ∀ i, ((t₀ * c) i).val ∈ box D := fun i => by
    have e : ((t₀ * c) i).val = b.val i i * (c i).val := by
      rw [hbdef, mul_diagonal_val_apply, hy i i le_rfl, if_pos rfl, one_mul]; rfl
    rw [e]
    exact box_mono (by rw [hD]; linarith) (box_mul (hb i i) (hcb i).1)
  have A := realMajorantWeight_lower_bound P₁ P₂ τ D ((t₀ * c, x) : X k n) htp hxp
  have hlb : lnd b = ∑ i, ln (t₀ i) := by
    unfold lnd
    rw [hbdef, map_mul, (hm.z0 y).2.2.2.2.2.2 hy, one_mul, hm.dg.2.1, logNorm_prod_eq_sum hl]
  have hsum : ∑ i, ln ((t₀ * c) i) = lnd b + ∑ i, ln (c i) := by
    rw [hlb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hl.mul _ _
  have hcs : -κ₁ ≤ ∑ i, ln (c i) := by
    have := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin n)) (fun i => ln (c i)) (-(d * Real.log 2)) fun i _ => by
      have := hl.le (c i)⁻¹ 2 (hcb i).2
      rw [logNorm_inv_eq_neg hl] at this; linarith
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [hκ₁]; linarith
  have hlo : lnd o ≤ κ₀ := hl.le (GeneralLinearGroup.det o) _ (box_det B o.val fun i j => (hoo i j).1)
  have hlg : lnd (b * o) = lnd b + lnd o := ho.lnd.2.1 b o
  have hls : ln s + r = lnd b := by
    rw [hs, hl.mul, (hl.zr (-r)).1]; unfold lnd; ring
  have hDD : Real.exp (ln s) ^ (n * n) * R ^ (d * (n * n)) = Real.exp ((n * n : ℕ) * lnd b) := by
    have e1 : R ^ d = Real.exp r := by rw [hr, Real.exp_nat_mul, Real.exp_log hR0]
    rw [pow_mul R d, e1, ← mul_pow, ← Real.exp_add, hls, Real.exp_nat_mul]
  have hE := pw (Λ := Λ) (u := 1 + D) (R := R) (c₂ := c₂) (c₃ := c₃) a (d * (n * n)) n (by linarith) hR0.le
    (by
      have : c₂ * Λ = 2 * (n * (Λ * C)) + 4 * Λ := by rw [hc₂]; ring
      rw [this, hD, hh]; linarith)
    (by
      have e1 : h ≤ (n * C + 1) * Λ := by
        have : (n * C + 1) * Λ = n * (Λ * C) + Λ := by ring
        rw [this, hh]; linarith
      have e2 : h ^ n ≤ (n * C + 1) ^ n * Λ ^ n := by rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) e1 n
      have e3 : c₃ * Λ ^ n = (n + 1) * (n.factorial * ((n * C + 1) ^ n * Λ ^ n)) := by rw [hc₃]; ring
      rw [e3, hR, hz]
      gcongr)
  have hW := realMajorantWeight_nonneg P₁ P₂ τ ((t₀ * c, x) : X k n)
  set W := AwR P₁ P₂ τ ((t₀ * c, x) : X k n) with hWdef
  set Es := Real.exp (ln s) ^ (n * n) with hEs
  have hEs0 : 0 ≤ Es := by positivity
  set Kx := Real.exp ((τ + n * n) * κ₀ + τ * κ₁) with hKx
  rw [gzMatrixProd_eq_inv_pow_of_integral _ _ hI, inv_mul_le_iff₀ (pow_pos (by linarith) _)]
  have i1 := mul_le_mul_of_nonneg_left hlo (show 0 ≤ τ + n * n by positivity)
  have i2 := mul_nonneg hτ (show 0 ≤ ∑ i, ln (c i) + κ₁ by linarith)
  have hX : Real.exp ((τ + n * n) * lnd (b * o)) ≤ Real.exp (τ * ∑ i, ln ((t₀ * c) i)) * (Es * R ^ (d * (n * n))) * Kx := by
    rw [hDD, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    rw [hlg, hsum]; push_cast; nlinarith
  exact fin hX A hE hEs0 (pow_nonneg hR0.le _) (Real.exp_pos _).le hW

end GeneralLinearForms.Proofs₂.MatrixZetaConvergence
