import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.KernelVectors.TraceBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open MeasureTheory Complex Matrix
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section
open ArtinGalois.BalanceStatements
namespace ArtinGaloisProofs.A6Kern

section setup
variable {V : Type} [Fintype V] {G : V → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)] [∀ v, CompactSpace (G v)]
  [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)] [∀ v, SecondCountableTopology (G v)]
  {μ : ∀ v, Measure (G v)} [∀ v, IsProbabilityMeasure (μ v)] {q : V → ℕ} {E : ∀ v, ℕ → Submodule ℂ (G v → ℂ)}
  {L : ℕ} {d : V → ℕ} {e : ∀ v, Fin (d v) → G v → ℂ} {j : ∀ v, Fin (d v) → ℕ}

lemma graded_single_factor {M : ℕ} {nq : ℕ → ℕ} (hG : Graded q E M nq) (v : V) :
    Graded (V := Unit) (G := fun _ => G v) (fun _ => q v) (fun _ => E v) M nq where
  two := fun _ => hG.two v
  cardFilterLe := fun x => by
    by_cases h : q v ≤ x
    · have h1 : (Finset.univ.filter fun _ : Unit => q v ≤ x).card = 1 := by simp [h]
      rw [h1]
      have h2 : 1 ≤ (Finset.univ.filter fun w => q w ≤ x).card := Finset.card_pos.mpr ⟨v, by simp [h]⟩
      exact h2.trans (hG.cardFilterLe x)
    · simp [h]
  cont := fun _ => hG.cont v
  zero := fun _ => hG.zero v
  mono := fun _ => hG.mono v
  mul := fun _ => hG.mul v
  cj := fun _ => hG.cj v
  inv := fun _ => hG.inv v
  dim := fun _ => hG.dim v

def LocalGradedTrace (q : V → ℕ) (j : ∀ v, Fin (d v) → ℕ) (ς : ℝ) (v : V) : ℝ := ∑ a, (q v : ℝ) ^ (-(j v a : ℝ) * ς)

lemma one_le_Sv (hq : ∀ v, 2 ≤ q v) (hgb : ∀ v, IsGradedOrthonormalBasis (μ v) (E v) L (d v) (e v) (j v)) (hzero : ∀ v, E v 0 = Submodule.span ℂ {1})
    (ς : ℝ) (v : V) : 1 ≤ LocalGradedTrace q j ς v := by
  obtain ⟨a, ha⟩ := (hgb v).exists0 (hzero v) 1
  have : (q v : ℝ) ^ (-(j v a : ℝ) * ς) ≤ LocalGradedTrace q j ς v :=
    Finset.single_le_sum (f := fun a => (q v : ℝ) ^ (-(j v a : ℝ) * ς)) (fun b _ => by positivity) (Finset.mem_univ a)
  rw [ha] at this; simpa using this

lemma prod_localGradedTrace_eq_sum (ς : ℝ) : ∏ v, LocalGradedTrace q j ς v = ∑ α : ∀ v, Fin (d v), ((len q j α : ℕ) : ℝ) ^ (-ς) := by
  unfold LocalGradedTrace; rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun α _ => len_rpow q j ς α

lemma wnorm (hgb : ∀ v, IsGradedOrthonormalBasis (μ v) (E v) L (d v) (e v) (j v)) (ς : ℝ) (x : ∀ v, G v) :
    ∑ α : ∀ v, Fin (d v), ((len q j α : ℕ) : ℝ) ^ (-ς) * ‖tb e α x‖ ^ 2 = ∏ v, LocalGradedTrace q j ς v := by
  have h1 : ∀ α : ∀ v, Fin (d v), ((len q j α : ℕ) : ℝ) ^ (-ς) * ‖tb e α x‖ ^ 2 =
      ∏ v, ((q v : ℝ) ^ (-(j v (α v) : ℝ) * ς) * ‖e v (α v) (x v)‖ ^ 2) := by
    intro α
    rw [← len_rpow q j ς α, tb, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun v a => (q v : ℝ) ^ (-(j v a : ℝ) * ς) * ‖e v a (x v)‖ ^ 2)]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact (hgb v).sum_weight_mul_norm_sq_basis (fun k => (q v : ℝ) ^ (-(k : ℝ) * ς)) (x v)

lemma ksum (ς : ℝ) (κ : ∀ v, G v → ℂ)
    (hκ : ∀ v x x', κ v (x⁻¹ * x') = ∑ a, (((q v : ℝ) ^ (-(j v a : ℝ) * ς / 2) : ℝ) : ℂ) * conj (e v a x) * e v a x')
    (S : ℝ) (hS : 0 < S) (x x' : ∀ v, G v) :
    ‖∑ α : ∀ v, Fin (d v), ((Real.sqrt (((len q j α : ℕ) : ℝ) ^ (-ς) / S) : ℝ) : ℂ) * conj (tb e α x) * tb e α x'‖ ^ 2 =
      S⁻¹ * ∏ v, ‖κ v ((x v)⁻¹ * x' v)‖ ^ 2 := by
  have hsq : ∀ α : ∀ v, Fin (d v), Real.sqrt (((len q j α : ℕ) : ℝ) ^ (-ς) / S) =
      (Real.sqrt S)⁻¹ * ∏ v, (q v : ℝ) ^ (-(j v (α v) : ℝ) * ς / 2) := by
    intro α
    rw [Real.sqrt_div' _ hS.le, div_eq_inv_mul, ← len_rpow q j ς α]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.finset_prod_rpow _ _ (fun v _ => by positivity)]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← Real.rpow_mul (by positivity)]; ring_nf
  have hsum : ∑ α : ∀ v, Fin (d v), ((Real.sqrt (((len q j α : ℕ) : ℝ) ^ (-ς) / S) : ℝ) : ℂ) * conj (tb e α x) * tb e α x' =
      (((Real.sqrt S)⁻¹ : ℝ) : ℂ) * ∏ v, κ v ((x v)⁻¹ * x' v) := by
    simp_rw [hκ, Fintype.prod_sum, Finset.mul_sum, hsq]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [tb, map_prod]; push_cast
    rw [mul_assoc, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun v _ => by ring
  rw [hsum, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
  congr 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), inv_pow, Real.sq_sqrt hS.le]

lemma s2_le {L₂ : ℕ} {d₂ : V → ℕ} {ε : ∀ v, Fin (d₂ v) → G v → ℂ} {ι : ∀ v, Fin (d₂ v) → ℕ}
    (hq : ∀ v, 2 ≤ q v) (hgb : ∀ v, IsGradedOrthonormalBasis (μ v) (E v) L (d v) (e v) (j v))
    (hgb₂ : ∀ v, IsGradedOrthonormalBasis (μ v) (E v) L₂ (d₂ v) (ε v) (ι v)) (hLL : L ≤ L₂) (M : ℕ)
    (hdim : ∀ v k, Module.Finite ℂ (E v k) ∧ Module.finrank ℂ (E v k) ≤ M * (1 + k) ^ M)
    (hzero : ∀ v, E v 0 = Submodule.span ℂ {1}) (ς : ℝ) (hς : 0 < ς) (η : ℝ) (hη : 0 ≤ η)
    (hηV : (Fintype.card V : ℝ) * η ≤ 1 / 2)
    (htail : ∑ k ∈ Finset.Ico (L + 1) (L₂ + 1), (M : ℝ) * (1 + k) ^ M * (2 : ℝ) ^ (-(k : ℝ) * ς) ≤ η) :
    ∏ v, LocalGradedTrace q ι ς v ≤ 2 * ∏ v, LocalGradedTrace q j ς v := by
  have h1 : ∀ v, LocalGradedTrace q ι ς v ≤ LocalGradedTrace q j ς v * (1 + η) := by
    intro v
    have := sum_rpow_le_add_tail (hgb v) (hgb₂ v) hLL (q v) (hq v) M (hdim v) ς hς
    have hS1 := one_le_Sv hq hgb hzero ς v
    unfold LocalGradedTrace at *
    nlinarith
  have h2 : ∏ v, LocalGradedTrace q ι ς v ≤ ∏ v, (LocalGradedTrace q j ς v * (1 + η)) :=
    Finset.prod_le_prod₀ (fun v _ => by
      have := one_le_Sv (d := d₂) hq hgb₂ hzero ς v; linarith) (fun v _ => h1 v)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at h2
  have h3 : (1 + η) ^ Fintype.card V ≤ 2 := by
    have e1 : (1 + η) ^ Fintype.card V ≤ Real.exp η ^ Fintype.card V :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp η]) _
    rw [← Real.exp_nat_mul] at e1
    have e2 : Real.exp (Fintype.card V * η) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hηV
    have e3 : Real.exp (1 / 2) ≤ 2 := by
      have h4 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h5 := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1 / 2)]
    linarith
  have hS0 : 0 ≤ ∏ v, LocalGradedTrace q j ς v := Finset.prod_nonneg fun v _ => by linarith [one_le_Sv hq hgb hzero ς v]
  nlinarith

lemma equiv_part
    (hU : ∀ v (g : G v), ∃ U ∈ Matrix.unitaryGroup (Fin (d v)) ℂ, (∀ a b, U a b ≠ 0 → j v a = j v b) ∧
      ∀ a x, e v a (g * x * g⁻¹) = ∑ b, U a b * e v b x)
    (ς S : ℝ) {dK : ℕ} (σ : (∀ v, Fin (d v)) ≃ Fin dK) (k : (∀ v, G v) → EuclideanSpace ℂ (Fin dK))
    (hk : ∀ x i, k x i = ((Real.sqrt (((len q j (σ.symm i) : ℕ) : ℝ) ^ (-ς) / S) : ℝ) : ℂ) * conj (tb e (σ.symm i) x))
    (a : ∀ v, G v) :
    ∃ U : EuclideanSpace ℂ (Fin dK) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dK), ∀ x, U (k x) = k (a * x * a⁻¹) := by
  choose U hUu hUb hUe using fun v => hU v (a v)
  set Ug : (∀ v, Fin (d v)) → (∀ v, Fin (d v)) → ℂ := fun α β => ∏ v, U v (α v) (β v) with hUg
  set Mx : Fin dK → Fin dK → ℂ := fun i i' => conj (Ug (σ.symm i) (σ.symm i')) with hMx
  have hunit : ∀ i₁ i₂, ∑ i, conj (Mx i i₁) * Mx i i₂ = if i₁ = i₂ then 1 else 0 := by
    intro i₁ i₂
    have h1 := kron_unitary U hUu (σ.symm i₁) (σ.symm i₂)
    have h2 : ∑ i, conj (Mx i i₁) * Mx i i₂ = conj (∑ γ : ∀ v, Fin (d v), conj (Ug γ (σ.symm i₁)) * Ug γ (σ.symm i₂)) := by
      rw [map_sum, ← Equiv.sum_comp σ.symm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp [hMx, mul_comm]
    rw [h2]; simp only [hUg] at h1 ⊢; rw [h1]
    by_cases h : i₁ = i₂
    · subst h; simp
    · have : σ.symm i₁ ≠ σ.symm i₂ := fun h' => h (σ.symm.injective h')
      simp [h, this]
  obtain ⟨Uiso, hUiso⟩ := lin_iso_of_unitary Mx hunit
  refine ⟨Uiso, fun x => ?_⟩
  have hP : ∀ α, tb e α (a * x * a⁻¹) = ∑ β, Ug α β * tb e β x := by
    intro α
    have : tb e α (a * x * a⁻¹) = ∏ v, ∑ b, U v (α v) b * e v b (x v) := by
      simp only [tb]; exact Finset.prod_congr rfl fun v _ => hUe v (α v) (x v)
    rw [this, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [hUg, tb, Finset.prod_mul_distrib]
  have hW : ∀ α β, Ug α β ≠ 0 → len q j α = len q j β := by
    intro α β h
    unfold len; refine Finset.prod_congr rfl fun v _ => ?_
    have : U v (α v) (β v) ≠ 0 := fun h0 => h (Finset.prod_eq_zero (Finset.mem_univ v) h0)
    rw [hUb v _ _ this]
  ext i
  rw [hUiso, hk, hP, map_sum, Finset.mul_sum, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Equiv.symm_apply_apply, hMx, hk]
  by_cases h0 : Ug (σ.symm i) β = 0
  · simp [h0]
  · rw [hW _ _ h0]; simp only [map_mul]; ring

end setup

end ArtinGaloisProofs.A6Kern
