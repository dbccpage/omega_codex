import Gln.Functoriality.SmallRank.RepresentationTheory.WeylIntegration.BlockAveraging
section
open Filter Topology MeasureTheory Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace BlockWeylAveraging
open CyclicBaseChange
variable {r : ℕ} {n : Fin r → ℕ}

def Eθ (θ : ∀ i, Fin (n i) → ℝ) : X n := fun i => WeylCriterionOneBlock.E (θ i)
def Dθ (θ : ∀ i, Fin (n i) → ℝ) : ℝ := ∏ i, WeylCriterionOneBlock.D (θ i)
def Sθ (n : Fin r → ℕ) : Set (∀ i, Fin (n i) → ℝ) := Set.Icc 0 fun _ _ => 2 * Real.pi
def cM (n : Fin r → ℕ) : ℝ := ∏ i, WeylCriterionOneBlock.cR (n i)

lemma cM_pos : 0 < cM n := Finset.prod_pos fun _ _ => WeylCriterionOneBlock.realConstant_pos

lemma productWeylIntegral_eq_integral (Φ : X n → ℂ) : productWeylIntegral Φ = (cM n : ℂ) * ∫ θ in Sθ n, Φ (Eθ θ) * (Dθ θ : ℂ) := by
  have e : (cM n : ℂ) = (∏ i, ((n i).factorial : ℂ) * (2 * Real.pi) ^ n i)⁻¹ := by
    unfold cM WeylCriterionOneBlock.cR
    push_cast
    rw [Finset.prod_inv_distrib]
  rw [e]
  rfl

lemma productWeylIntegral_prod (f : ∀ i, (Fin (n i) → Circle) → ℂ) :
    productWeylIntegral (fun x : X n => ∏ i, f i (x i)) = ∏ i, weylIntegral (f i) := by
  simp only [productWeylIntegral_eq_integral, WeylCriterionOneBlock.weyl_eq]
  rw [Finset.prod_mul_distrib]
  have hc : (cM n : ℂ) = ∏ i, (WeylCriterionOneBlock.cR (n i) : ℂ) := by
    unfold cM
    push_cast
    rfl
  rw [hc]
  congr 1
  have hS : Sθ n = Set.univ.pi fun i => WeylCriterionOneBlock.S (n i) := (Set.pi_univ_Icc _ _).symm
  rw [hS, volume_pi, Measure.restrict_pi_pi,
    ← integral_fintype_prod_eq_prod (fun i θ => f i (WeylCriterionOneBlock.E θ) * (WeylCriterionOneBlock.D θ : ℂ))]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [Finset.prod_mul_distrib, Dθ, Eθ]
  push_cast
  rfl

lemma continuous_Eθ : Continuous (Eθ : (∀ i, Fin (n i) → ℝ) → X n) :=
  continuous_pi fun i => WeylCriterionOneBlock.continuous_E.comp (continuous_apply i)

lemma continuous_Dθ : Continuous (Dθ : (∀ i, Fin (n i) → ℝ) → ℝ) :=
  continuous_finsetProd _ fun i _ => WeylCriterionOneBlock.continuous_D.comp (continuous_apply i)

lemma Dθ_nonneg (θ : ∀ i, Fin (n i) → ℝ) : 0 ≤ Dθ θ :=
  Finset.prod_nonneg fun _ _ => WeylCriterionOneBlock.D_nonneg _

lemma int_wt {Φ : X n → ℂ} (h : Continuous Φ) :
    IntegrableOn (fun θ => Φ (Eθ θ) * (Dθ θ : ℂ)) (Sθ n) :=
  ((h.comp continuous_Eθ).mul (Complex.continuous_ofReal.comp continuous_Dθ)).continuousOn.integrableOn_compact
    isCompact_Icc

lemma int_D : IntegrableOn (Dθ : (∀ i, Fin (n i) → ℝ) → ℝ) (Sθ n) :=
  continuous_Dθ.continuousOn.integrableOn_compact isCompact_Icc

lemma productWeylIntegral_add {Φ Ψ : X n → ℂ} (hΦ : Continuous Φ) (hΨ : Continuous Ψ) :
    productWeylIntegral (fun x => Φ x + Ψ x) = productWeylIntegral Φ + productWeylIntegral Ψ := by
  simp only [productWeylIntegral_eq_integral, add_mul]
  rw [integral_add (int_wt hΦ) (int_wt hΨ), mul_add]

lemma productWeylIntegral_const_mul (c : ℂ) (Φ : X n → ℂ) : productWeylIntegral (fun x => c * Φ x) = c * productWeylIntegral Φ := by
  simp only [productWeylIntegral_eq_integral, mul_assoc]
  rw [integral_const_mul]
  ring

lemma productWeylIntegral_sub {Φ Ψ : X n → ℂ} (hΦ : Continuous Φ) (hΨ : Continuous Ψ) :
    productWeylIntegral (fun x => Φ x - Ψ x) = productWeylIntegral Φ - productWeylIntegral Ψ := by
  simp only [productWeylIntegral_eq_integral, sub_mul]
  rw [integral_sub (int_wt hΦ) (int_wt hΨ), mul_sub]

lemma productWeylIntegral_one (h : WeylOrthonormality) : productWeylIntegral (fun _ : X n => (1 : ℂ)) = 1 := by
  have := productWeylIntegral_prod (n := n) (fun _ _ => (1 : ℂ))
  simp only [Finset.prod_const_one] at this
  rw [this]
  exact Finset.prod_eq_one fun i _ => WeylCriterionOneBlock.weyl_one h

lemma mass (h : WeylOrthonormality) : cM n * ∫ θ in Sθ n, Dθ θ = 1 := by
  have h1 := productWeylIntegral_one (n := n) h
  rw [productWeylIntegral_eq_integral] at h1
  simp only [one_mul] at h1
  rw [integral_complex_ofReal] at h1
  exact_mod_cast h1

lemma norm_productWeylIntegral_le (h1 : WeylOrthonormality) {Φ : X n → ℂ} {B : ℝ} (hB : ∀ x, ‖Φ x‖ ≤ B) : ‖productWeylIntegral Φ‖ ≤ B := by
  rw [productWeylIntegral_eq_integral, norm_mul, Complex.norm_real, Real.norm_of_nonneg cM_pos.le]
  have h : ‖∫ θ in Sθ n, Φ (Eθ θ) * (Dθ θ : ℂ)‖ ≤ ∫ θ in Sθ n, B * Dθ θ := by
    refine norm_integral_le_of_norm_le (int_D.const_mul B) (ae_of_all _ fun θ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Dθ_nonneg θ)]
    exact mul_le_mul_of_nonneg_right (hB _) (Dθ_nonneg θ)
  rw [integral_const_mul] at h
  calc _ ≤ cM n * (B * ∫ θ in Sθ n, Dθ θ) := mul_le_mul_of_nonneg_left h cM_pos.le
    _ = B * (cM n * ∫ θ in Sθ n, Dθ θ) := by ring
    _ = B := by rw [mass h1, mul_one]

variable {ι : Type} {T : ℕ → Finset ι}

lemma mean_approx (h1 : WeylOrthonormality) {x : ι → X n} {Φ : X n → ℂ} (hΦ : Continuous Φ)
    (h : ∀ ε > (0 : ℝ), ∃ Ψ : X n → ℂ, Continuous Ψ ∧ (∀ y, ‖Φ y - Ψ y‖ ≤ ε) ∧
      Mean T (fun v => Ψ (x v)) (productWeylIntegral Ψ)) : Mean T (fun v => Φ (x v)) (productWeylIntegral Φ) := by
  unfold Mean at *
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Ψ, hc, hb, hm⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hm (ε / 3) (by positivity)
  refine ⟨N, fun X hX => ?_⟩
  have a1 := WeylCriterionOneBlock.avg_norm_le (u := fun v => Φ (x v)) (w := fun v => Ψ (x v)) (ε := ε / 3)
    (by positivity) (fun v => hb _) (T X)
  have a2 := hN X hX
  rw [dist_eq_norm] at a2 ⊢
  have a3 : ‖productWeylIntegral Ψ - productWeylIntegral Φ‖ ≤ ε / 3 := by
    rw [← productWeylIntegral_sub hc hΦ]
    refine norm_productWeylIntegral_le h1 fun y => ?_
    rw [norm_sub_rev]
    exact hb y
  have e : (∑ v ∈ T X, Φ (x v)) / ((T X).card : ℂ) - productWeylIntegral Φ =
      ((∑ v ∈ T X, Φ (x v)) / ((T X).card : ℂ) - (∑ v ∈ T X, Ψ (x v)) / ((T X).card : ℂ)) +
      ((∑ v ∈ T X, Ψ (x v)) / ((T X).card : ℂ) - productWeylIntegral Ψ) + (productWeylIntegral Ψ - productWeylIntegral Φ) := by ring
  rw [e]
  calc _ ≤ _ := norm_add₃_le
    _ < ε := by linarith

def G (T : ℕ → Finset ι) (x : ι → X n) (Ψ : X n → ℂ) : Prop :=
  Continuous Ψ ∧ Mean T (fun v => Ψ (x v)) (productWeylIntegral Ψ)

lemma G_zero {x : ι → X n} : G T x (fun _ => 0) := by
  refine ⟨continuous_const, ?_⟩
  simp [Mean, productWeylIntegral_eq_integral]

lemma G_add {x : ι → X n} {a b : X n → ℂ} (ha : G T x a) (hb : G T x b) :
    G T x fun y => a y + b y := by
  refine ⟨ha.1.add hb.1, ?_⟩
  rw [productWeylIntegral_add ha.1 hb.1]
  unfold Mean at *
  refine (ha.2.add hb.2).congr fun X => ?_
  rw [Finset.sum_add_distrib, add_div]

lemma G_smul {x : ι → X n} (c : ℂ) {a : X n → ℂ} (ha : G T x a) : G T x fun y => c * a y := by
  refine ⟨continuous_const.mul ha.1, ?_⟩
  rw [productWeylIntegral_const_mul]
  unfold Mean at *
  refine (ha.2.const_mul c).congr fun X => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

lemma G_sum {x : ι → X n} {κ : Type} (s : Finset κ) (c : κ → ℂ) (f : κ → X n → ℂ)
    (h : ∀ l ∈ s, G T x (f l)) : G T x fun y => ∑ l ∈ s, c l * f l y := by
  induction s using Finset.induction_on with
  | empty => simpa using G_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact G_add (G_smul _ (h a (Finset.mem_insert_self _ _)))
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

lemma base (hS : WeylOrthonormality) {x : ι → X n} (hT : Tendsto (fun X => (T X).card) atTop atTop)
    (hs : ∀ (l : ∀ i, Dominant (n i)) (y : X n), (exteriorTensorEigenvalues l fun i j => (y i j : ℂ)).sum = ∏ i, WeylCriterionOneBlock.chi (l i) (y i))
    (hm : ∀ l : ∀ i, Dominant (n i), (∀ i, ∑ j, (l i).1 j = 0) → (∃ i, (l i).1 ≠ 0) →
      Mean T (fun v => (exteriorTensorEigenvalues l fun i j => (x v i j : ℂ)).sum) 0)
    (l : ∀ i, Dominant (n i)) (hl : ∀ i, ∑ j, (l i).1 j = 0) :
    G T x fun y => ∏ i, WeylCriterionOneBlock.chi (l i) (y i) := by
  refine ⟨cont_prod fun i => WeylCriterionOneBlock.continuous_chi _, ?_⟩
  rw [productWeylIntegral_prod (fun i => WeylCriterionOneBlock.chi (l i))]
  by_cases h : ∃ i, (l i).1 ≠ 0
  · obtain ⟨i, hi⟩ := h
    have z : ∏ i, weylIntegral (WeylCriterionOneBlock.chi (l i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [WeylCriterionOneBlock.weyl_chi hS, if_neg]
      intro e
      apply hi
      rw [e]
      rfl)
    rw [z]
    have := hm l hl ⟨i, hi⟩
    simpa only [hs] using this
  · push Not at h
    have e : ∀ i, l i = WeylCriterionOneBlock.l0 (n i) := fun i => Subtype.ext (h i)
    have z : ∏ i, weylIntegral (WeylCriterionOneBlock.chi (l i)) = 1 := Finset.prod_eq_one fun i _ => by
      rw [WeylCriterionOneBlock.weyl_chi hS, if_pos (e i)]
    have o : ∀ y : X n, ∏ i, WeylCriterionOneBlock.chi (l i) (y i) = 1 := fun y => Finset.prod_eq_one fun i _ => by
      rw [e i]
      exact WeylCriterionOneBlock.eig_l0 _
    simp only [o]
    rw [z]
    unfold Mean
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hT.eventually_ge_atTop 1] with X hX
    have : ((T X).card : ℂ) ≠ 0 := by exact_mod_cast (by omega : (T X).card ≠ 0)
    simp [this]

theorem prodG (hgt : GelfandTsetlinWeylFormula) (hS : WeylOrthonormality) (hW : WeylCharacterDensity) {x : ι → X n}
    (hb : ∀ (l : ∀ i, Dominant (n i)), (∀ i, ∑ j, (l i).1 j = 0) →
      G T x fun y => ∏ i, WeylCriterionOneBlock.chi (l i) (y i)) (s : Finset (Fin r)) :
    ∀ f : ∀ i, (Fin (n i) → Circle) → ℂ, (∀ i, Continuous (f i)) →
      (∀ i, i ∉ s → ∃ l : Dominant (n i), ∑ j, l.1 j = 0 ∧ f i = WeylCriterionOneBlock.chi l) →
      (∀ i ∈ s, IsClass (f i)) → G T x fun y => ∏ i, f i (y i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro f _ h1 _
    choose l hl hf using fun i => h1 i (Finset.notMem_empty i)
    rw [show f = fun i => WeylCriterionOneBlock.chi (l i) from funext hf]
    exact hb l hl
  | insert a s ha ih =>
    intro f cf h1 h2
    suffices key : ∀ ε > (0 : ℝ), ∃ Ψ : X n → ℂ, Continuous Ψ ∧ (∀ y : X n, ‖(∏ i, f i (y i)) - Ψ y‖ ≤ ε) ∧
        Mean T (fun v => Ψ (x v)) (productWeylIntegral Ψ) from
      ⟨cont_prod cf, mean_approx (Φ := fun y => ∏ i, f i (y i)) hS (cont_prod cf) key⟩
    intro ε hε
    have ch : Continuous fun y : X n => ∏ k ∈ Finset.univ.erase a, f k (y k) :=
      continuous_finsetProd _ fun i _ => (cf i).comp (continuous_apply i)
    let hh : C(X n, ℂ) := ⟨_, ch⟩
    have hC : 0 < ‖hh‖ + 1 := by positivity
    obtain ⟨t, c, hdeg, hbd⟩ := hW hgt (n a) (f a) (h2 a (Finset.mem_insert_self _ _))
      (ε / (‖hh‖ + 1)) (by positivity)
    have gl : ∀ l ∈ t, G T x fun y => ∏ k, (Function.update f a (WeylCriterionOneBlock.chi l)) k (y k) := by
      intro l hl
      refine ih _ (fun k => ?_) (fun k hk => ?_) (fun k hk => ?_)
      · by_cases e : k = a
        · subst e
          simpa using WeylCriterionOneBlock.continuous_chi l
        · simpa [Function.update_of_ne e] using cf k
      · by_cases e : k = a
        · subst e
          exact ⟨l, hdeg l hl, by simp⟩
        · rw [Function.update_of_ne e]
          exact h1 k (by simp [e, hk])
      · have e : k ≠ a := fun e => ha (e ▸ hk)
        rw [Function.update_of_ne e]
        exact h2 k (Finset.mem_insert_of_mem hk)
    have gs := G_sum t c _ gl
    refine ⟨_, gs.1, fun y => ?_, gs.2⟩
    simp only [prod_update_apply₂]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
    have e : (∏ k ∈ Finset.univ.erase a, f k (y k)) * f a (y a) -
        ∑ l ∈ t, c l * ((∏ k ∈ Finset.univ.erase a, f k (y k)) * WeylCriterionOneBlock.chi l (y a)) =
        hh y * (f a (y a) - ∑ l ∈ t, c l * WeylCriterionOneBlock.chi l (y a)) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by
        show _ = (∏ k ∈ Finset.univ.erase a, f k (y k)) * _
        ring
    rw [e, norm_mul]
    have b1 : ‖hh y‖ ≤ ‖hh‖ := hh.norm_coe_le_norm y
    have b2 : ‖f a (y a) - ∑ l ∈ t, c l * WeylCriterionOneBlock.chi l (y a)‖ ≤ ε / (‖hh‖ + 1) := hbd (y a)
    calc _ ≤ ‖hh‖ * (ε / (‖hh‖ + 1)) := mul_le_mul b1 b2 (norm_nonneg _) (norm_nonneg _)
      _ ≤ (‖hh‖ + 1) * (ε / (‖hh‖ + 1)) := by
        refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := by field_simp

lemma S_G {x : ι → X n}
    (hp : ∀ f : ∀ i, (Fin (n i) → Circle) → ℂ, (∀ i, Continuous (f i)) → (∀ i, IsClass (f i)) →
      G T x fun y => ∏ i, f i (y i)) {Ψ : X n → ℂ} (h : Ψ ∈ S n Finset.univ) : G T x Ψ := by
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨f, cf, hf, rfl⟩ := ha
    exact hp f cf fun i => hf i (Finset.mem_univ i)
  | zero => exact G_zero
  | add a b _ _ h1 h2 => exact G_add h1 h2
  | smul c a _ h1 => exact G_smul c h1

end BlockWeylAveraging
end SchurFunctorLifts
end
end
section
open Filter Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts

theorem wEM : WeylCriterionProduct := by
  intro hgt _ hS hW hE r n ι T x hT hm Φ hΦ
  have hs : ∀ (l : ∀ i, Dominant (n i)) (y : BlockWeylAveraging.X n),
      (exteriorTensorEigenvalues l fun i j => (y i j : ℂ)).sum = ∏ i, WeylCriterionOneBlock.chi (l i) (y i) := fun l y =>
    (hE.2 r n l fun i j => (y i j : ℂ)).2.1
  have hb := BlockWeylAveraging.base hS hT hs hm
  refine BlockWeylAveraging.mean_approx hS hΦ.1 fun ε hε => ?_
  obtain ⟨Ψ, hmem, hd⟩ := BlockWeylAveraging.approx (n := n) Finset.univ hΦ hε
  have g := BlockWeylAveraging.S_G (T := T) (x := x) (fun f cf hf =>
    BlockWeylAveraging.prodG hgt hS hW hb Finset.univ f cf (fun i h => (h (Finset.mem_univ i)).elim)
      fun i _ => hf i) hmem
  exact ⟨Ψ, g.1, hd, g.2⟩

end SchurFunctorLifts
end
end
