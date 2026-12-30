import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.BundledRayForm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.PrismLinear
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

section gr
variable {J : Type} [Fintype J] [DecidableEq J]

theorem theta_eq_of_det_eq_one (α : Frac J) (X : J → J → ℂ) (A A' : J → J → J → ℂ) (P : Matrix J J ℂ) (hP : P.det = 1)
    (hA : ∀ i, A' i = ∑ k, P i k • A k) : theta α X A' = theta α X A := by
  unfold theta
  congr 1
  funext l
  have : (Matrix.of fun i => Matrix.of (A' i) *ᵥ star l) = P * Matrix.of fun i => Matrix.of (A i) *ᵥ star l := by
    ext i j
    simp only [Matrix.of_apply, hA, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by ring
  rw [this, Matrix.det_mul, hP, one_mul]

theorem theta_perm (α : Frac J) (X : J → J → ℂ) (A : J → J → J → ℂ) (σ : Equiv.Perm J) :
    theta α X (A ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * theta α X A := by
  unfold theta
  rw [← tsum_mul_left]
  congr 1
  funext l
  have : (Matrix.of fun i => Matrix.of ((A ∘ σ) i) *ᵥ star l) =
      (Matrix.of fun i => Matrix.of (A i) *ᵥ star l).submatrix σ id := by
    ext i j; simp
  rw [this, Matrix.det_permute]
  push_cast
  ring

theorem det_one_add_replicateCol_mul_replicateRow_eq_one (u v : J → ℂ) (h : v ⬝ᵥ u = 0) :
    (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v).det = 1 := by
  rw [Matrix.det_one_add_replicateCol_mul_replicateRow, h, add_zero]


def slotVertexEquiv {n : ℕ} (e : J ≃ Option (Fin n)) : J ≃ Fin (n + 1) := e.trans (finSuccEquiv n).symm

theorem theta_lin_rows {n : ℕ} (e : J ≃ Option (Fin n)) (α : Frac J) (X : J → J → ℂ) (V : Fin (n + 1) → J → J → ℂ)
    (u : Fin n → ℝ) :
    theta α X (Function.update (slotsE e fun m => V m.succ - V 0) (e.symm none) (affineSimplexMap V u)) =
      theta α X (fun i => V (slotVertexEquiv e i)) := by
  set j0 := e.symm none with hj0
  set D : Fin n → J → J → ℂ := fun m => V m.succ - V 0 with hD
  set A1 := Function.update (slotsE e D) j0 (V 0) with hA1
  set c : J → ℂ := fun i => (e i).elim 0 fun m => (u m : ℂ) with hc
  have hcj0 : c j0 = 0 := by simp [hc, hj0]
  have hsum : ∑ k, c k • A1 k = ∑ m, u m • D m := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_option]
    simp only [hc, hA1, Equiv.apply_symm_apply, Option.elim_none, zero_smul, zero_add, Option.elim_some]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Function.update_of_ne (slot_ne e m)]
    simp only [slotsE, Equiv.apply_symm_apply, Option.elim_some]
    funext a b; simp [Complex.real_smul]
  have step1 : theta α X (Function.update (slotsE e D) j0 (affineSimplexMap V u)) = theta α X A1 := by
    refine theta_eq_of_det_eq_one α X A1 _ (1 + Matrix.replicateCol Unit (Pi.single j0 1) * Matrix.replicateRow Unit c)
      (det_one_add_replicateCol_mul_replicateRow_eq_one _ _ (by simp [hcj0])) fun i => ?_
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton, add_smul, Finset.sum_add_distrib,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [mul_smul]
    rw [← Finset.smul_sum, hsum]
    by_cases hi : i = j0
    · subst hi
      simp only [Function.update_self, Pi.single_eq_same, one_smul, hA1, affineSimplexMap]
      rfl
    · rw [Function.update_of_ne hi, Pi.single_eq_of_ne hi, zero_smul, add_zero, hA1, Function.update_of_ne hi]
  have step2 : theta α X A1 = theta α X (fun i => V (slotVertexEquiv e i)) := by
    refine theta_eq_of_det_eq_one α X _ A1 (1 + Matrix.replicateCol Unit (fun i => if i = j0 then (0 : ℂ) else -1) *
      Matrix.replicateRow Unit (Pi.single j0 1)) (det_one_add_replicateCol_mul_replicateRow_eq_one _ _ (by simp)) fun i => ?_
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton, add_smul, Finset.sum_add_distrib,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hτ0 : slotVertexEquiv e j0 = 0 := by simp [slotVertexEquiv, hj0]
    by_cases hi : i = j0
    · subst hi
      simp [hA1, hτ0]
    · rw [hA1, Function.update_of_ne hi]
      obtain ⟨m, hm⟩ : ∃ m, e i = some m := by
        rcases h : e i with _ | m
        · exact absurd (by rw [hj0, ← h, Equiv.symm_apply_apply]) hi
        · exact ⟨m, rfl⟩
      have hτ : slotVertexEquiv e i = m.succ := by simp [slotVertexEquiv, hm]
      simp [hi, slotsE, hm, hD, hτ, hτ0, Pi.single_apply, sub_eq_add_neg]
  rw [step1, step2]


theorem prod_slots {n : ℕ} (e : J ≃ Option (Fin n)) (r : ℝ) :
    ∏ i, (if i = e.symm none then (1 : ℂ) else (r : ℂ)) = (r : ℂ) ^ n := by
  rw [← Equiv.prod_comp e.symm, Fintype.prod_option]
  simp only [if_true, one_mul, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, if_false, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem ray_lin {n : ℕ} (e : J ≃ Option (Fin n)) (o : J ≃ Fin (n + 1)) (α : Frac J) (V : Fin (n + 1) → J → J → ℂ)
    (u : Fin n → ℝ) :
    ray (e.symm none) α (affineSimplexMap V u) (fun i => (e i).elim 0 fun m => V m.succ - V 0) =
      ((Equiv.Perm.sign ((slotVertexEquiv e).trans o.symm) : ℤ) : ℂ) *
        ∫ r in Set.Ioi (0 : ℝ), (r : ℂ) ^ n * theta α (r • affineSimplexMap V u) (fun i => V (o i)) := by
  unfold ray
  rw [← integral_const_mul]
  congr 1
  funext r
  rw [update_scale, theta_rows, prod_slots]
  have h1 := theta_lin_rows e α (r • affineSimplexMap V u) V u
  rw [show (fun i => (e i).elim 0 fun m => V m.succ - V 0) = slotsE e (fun m => V m.succ - V 0) from rfl, h1]
  have h2 : (fun i => V (slotVertexEquiv e i)) = (fun i => V (o i)) ∘ ((slotVertexEquiv e).trans o.symm) := by
    funext i; simp
  rw [h2, theta_perm]
  ring

theorem gaussAt_eq {n : ℕ} (o : J ≃ Fin (n + 1)) (α : Frac J) (V : Fin (n + 1) → J → J → ℂ) (t : J → ℝ) :
    gaussAt (fun i => Matrix.of (V (o i))) α t = theta α (∑ i, t i • V (o i)) (fun i => V (o i)) := by
  unfold gaussAt theta
  have : (∑ i, (t i : ℂ) • Matrix.of (V (o i))) = Matrix.of (∑ i, t i • V (o i)) := by
    ext a b; simp [Matrix.sum_apply, Complex.real_smul]
  rw [this]


end gr

def ConeVar : Prop := ∀ (J : Type) [Fintype J] (n : ℕ) (o : J ≃ Fin (n + 1)) (F : (J → ℝ) → ℂ),
  IntegrableOn (fun p : ℝ × (Fin n → ℝ) =>
    (p.1 : ℂ) ^ n * F (fun i => p.1 * (Fin.cons (1 - ∑ k, p.2 k) p.2 : Fin (n + 1) → ℝ) (o i)))
    (Set.Ioi 0 ×ˢ Setup.simp n) →
  ∫ t in {t : J → ℝ | ∀ i, 0 < t i}, F t =
    ∫ u in Setup.simp n, ∫ r in Set.Ioi (0 : ℝ),
      (r : ℂ) ^ n * F (fun i => r * (Fin.cons (1 - ∑ k, u k) u : Fin (n + 1) → ℝ) (o i))

def GaussInt : Prop := T1a → ThetaDecayAtZero → ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (n : ℕ)
  (o : J ≃ Fin (n + 1)) (α : Frac J), Good α → ∀ V : Fin (n + 1) → J → J → ℂ, (∀ k, V k ∈ Dom J) →
  IntegrableOn (fun p : ℝ × (Fin n → ℝ) => (p.1 : ℂ) ^ n * gaussAt (fun i => Matrix.of (V (o i))) α
    (fun i => p.1 * (Fin.cons (1 - ∑ k, p.2 k) p.2 : Fin (n + 1) → ℝ) (o i))) (Set.Ioi 0 ×ˢ Setup.simp n)

theorem gaussRay_of (hC : ConeVar) (hI : GaussInt) : GaussRay := by
  intro h1 h2 h3 J _ _ n e o
  haveI : Nonempty J := ⟨e.symm none⟩
  refine ⟨Equiv.Perm.sign ((slotVertexEquiv e).trans o.symm), fun α hα V hV => ?_⟩
  rw [setIntegral_congr_fun (measurableSet_simp n) (fun u _ => ray_lin e o α V u), integral_const_mul]
  unfold gauss
  rw [hC J n o _ (hI h1 h2 J n o α hα V hV)]
  congr 1
  refine setIntegral_congr_fun (measurableSet_simp n) fun u _ => ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [gaussAt_eq]
  congr 2
  rw [Equiv.sum_comp o (fun k => (r * (Fin.cons (1 - ∑ k, u k) u : Fin (n + 1) → ℝ) k) • V k), Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, affineSimplexMap, smul_add, Finset.smul_sum, smul_sub, mul_smul, sub_smul, one_smul,
    Finset.sum_smul, Finset.sum_sub_distrib]
  abel


theorem psi_sum {J : Type} [Fintype J] {n : ℕ} (o : J ≃ Fin (n + 1)) (V : Fin (n + 1) → J → J → ℂ) (r : ℝ)
    (u : Fin n → ℝ) :
    ∑ i, (r * (Fin.cons (1 - ∑ k, u k) u : Fin (n + 1) → ℝ) (o i)) • V (o i) = r • affineSimplexMap V u := by
  rw [Equiv.sum_comp o (fun k => (r * (Fin.cons (1 - ∑ k, u k) u : Fin (n + 1) → ℝ) k) • V k), Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, affineSimplexMap, smul_add, Finset.smul_sum, smul_sub, mul_smul, sub_smul, one_smul,
    Finset.sum_smul, Finset.sum_sub_distrib]
  abel

set_option maxHeartbeats 800000 in
theorem gaussInt_holds : GaussInt := by
  intro h1 h2 J _ _ _ n o α hα V hV
  set W' : J → J → J → ℂ := fun i => V (o i) with hW'
  have hrep : ∀ p : ℝ × (Fin n → ℝ), (p.1 : ℂ) ^ n * gaussAt (fun i => Matrix.of (V (o i))) α
      (fun i => p.1 * (Fin.cons (1 - ∑ k, p.2 k) p.2 : Fin (n + 1) → ℝ) (o i)) =
      (p.1 : ℂ) ^ n * theta α (p.1 • affineSimplexMap V p.2) W' := by
    intro p
    rw [gaussAt_eq, psi_sum]
  simp only [hrep]
  set C := (affineSimplexMap V) '' Setup.simp n with hCdef
  have hCc : IsCompact C := (isCompact_simp n).image (contDiff_affineSimplexMap V).continuous
  have hCD : C ⊆ Dom J := by
    rintro _ ⟨u, hu, rfl⟩; exact affineSimplexMap_mem (convex_dom J) V hV u hu
  set s : ℝ := 1 + ‖W'‖ with hs
  have hs0 : 0 < s := by positivity
  set W'' : J → J → J → ℂ := fun i => ((s⁻¹ : ℝ) : ℂ) • W' i with hW''
  have hW''1 : ‖W''‖ ≤ 1 := by
    have : W'' = (s⁻¹ : ℝ) • W' := by funext i a b; simp [hW'', Complex.real_smul]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs0), inv_mul_le_iff₀ hs0]; linarith
  have hWW : ∀ X, theta α X W' = (s : ℂ) ^ Fintype.card J * theta α X W'' := by
    intro X
    have : W' = fun i => (s : ℂ) • W'' i := by
      funext i; simp only [hW'', smul_smul]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs0.ne', Complex.ofReal_one, one_smul]
    conv_lhs => rw [this]
    rw [theta_rows]; simp
  obtain ⟨c1, hc1⟩ := ((h1 J α hα).2 C hCD hCc).2 (n + 2)
  obtain ⟨c2, hc2⟩ := h2 J α hα C hCD hCc 0
  have hmem : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Setup.simp n, p.1 • affineSimplexMap V p.2 ∈ Dom J := fun p hp =>
    dom_smul (hCD ⟨p.2, hp.2, rfl⟩) hp.1
  have hcont : ContinuousOn (fun p : ℝ × (Fin n → ℝ) => (p.1 : ℂ) ^ n * theta α (p.1 • affineSimplexMap V p.2) W')
      (Set.Ioi (0 : ℝ) ×ˢ Setup.simp n) := by
    have hd := (h1 J α hα).1.continuousOn
    have hg : Continuous (fun p : ℝ × (Fin n → ℝ) =>
        ((p.1 • affineSimplexMap V p.2, W') : (J → J → ℂ) × (J → J → J → ℂ))) :=
      (continuous_fst.smul ((contDiff_affineSimplexMap V).continuous.comp continuous_snd)).prodMk continuous_const
    have h6 : ContinuousOn (fun p : ℝ × (Fin n → ℝ) => theta α (p.1 • affineSimplexMap V p.2) W')
        (Set.Ioi (0 : ℝ) ×ˢ Setup.simp n) := by
      intro p hp
      have hat : ContinuousAt (fun z : (J → J → ℂ) × (J → J → J → ℂ) => theta α z.1 z.2) (p.1 • affineSimplexMap V p.2, W') :=
        hd.continuousAt ((ArtinGaloisProofs.ThetaSmoothness.dom_open.prod isOpen_univ).mem_nhds ⟨hmem p hp, Set.mem_univ _⟩)
      exact (ContinuousAt.comp (g := fun z : (J → J → ℂ) × (J → J → J → ℂ) => theta α z.1 z.2)
        (f := fun p : ℝ × (Fin n → ℝ) => ((p.1 • affineSimplexMap V p.2, W') : (J → J → ℂ) × (J → J → J → ℂ)))
        hat hg.continuousAt).continuousWithinAt
    exact ((Complex.continuous_ofReal.comp continuous_fst).pow n).continuousOn.mul h6
  have hmeas := hcont.aestronglyMeasurable (μ := volume) (measurableSet_Ioi.prod (measurableSet_simp n))
  rw [show Set.Ioi (0 : ℝ) ×ˢ Setup.simp n = Set.Ioc 0 1 ×ˢ Setup.simp n ∪ Set.Ioi 1 ×ˢ Setup.simp n by
    rw [← Set.union_prod, Set.Ioc_union_Ioi_eq_Ioi zero_le_one]] at hmeas ⊢
  refine IntegrableOn.union ?_ ?_
  · have hint : IntegrableOn (fun _ : ℝ × (Fin n → ℝ) => s ^ Fintype.card J * c2) (Set.Ioc 0 1 ×ˢ Setup.simp n) := by
      refine integrableOn_const ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (by simp) (isCompact_simp n).measure_lt_top.ne
    refine hint.mono' (hmeas.mono_set Set.subset_union_left) ?_
    refine (ae_restrict_iff' (measurableSet_Ioc.prod (measurableSet_simp n))).2
      (Filter.Eventually.of_forall fun p hp => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp.1.1, hWW, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    have ht := hc2 _ ⟨p.2, hp.2, rfl⟩ W'' hW''1 p.1 hp.1.1 hp.1.2
    rw [pow_zero, mul_one] at ht
    calc p.1 ^ n * (s ^ Fintype.card J * ‖theta α (p.1 • affineSimplexMap V p.2) W''‖)
        ≤ 1 * (s ^ Fintype.card J * c2) :=
          mul_le_mul (pow_le_one₀ hp.1.1.le hp.1.2) (mul_le_mul_of_nonneg_left ht (by positivity))
            (by positivity) zero_le_one
      _ = s ^ Fintype.card J * c2 := one_mul _
  · have hint : IntegrableOn (fun p : ℝ × (Fin n → ℝ) => (s ^ Fintype.card J * c1) * p.1 ^ (-2 : ℝ))
        (Set.Ioi 1 ×ˢ Setup.simp n) := by
      have h7 : IntegrableOn (fun r : ℝ => (s ^ Fintype.card J * c1) * r ^ (-2 : ℝ)) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
      have h8 : IntegrableOn (fun _ : Fin n → ℝ => (1 : ℝ)) (Setup.simp n) :=
        integrableOn_const (isCompact_simp n).measure_lt_top.ne
      have h9 := Integrable.mul_prod (μ := volume.restrict (Set.Ioi (1 : ℝ))) (ν := volume.restrict (Setup.simp n)) h7 h8
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      simpa using h9
    refine hint.mono' (hmeas.mono_set Set.subset_union_right) ?_
    refine (ae_restrict_iff' (measurableSet_Ioi.prod (measurableSet_simp n))).2
      (Filter.Eventually.of_forall fun p hp => ?_)
    have hr1 : (1 : ℝ) ≤ p.1 := le_of_lt hp.1
    have hr0 : 0 < p.1 := by linarith
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hWW, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    have ht := hc1 _ ⟨p.2, hp.2, rfl⟩ W'' hW''1 p.1 hr1
    calc p.1 ^ n * (s ^ Fintype.card J * ‖theta α (p.1 • affineSimplexMap V p.2) W''‖)
        ≤ p.1 ^ n * (s ^ Fintype.card J * (c1 / p.1 ^ (n + 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)
      _ = (s ^ Fintype.card J * c1) * p.1 ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hr0.le, pow_add]
          field_simp
          norm_cast

end ArtinGaloisProofs.z6cyc2
