import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianMatrixIntegral.SchurComplement
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Complex MeasureTheory Set
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.PosDefGammaIntegral
open ArtinGalois.AutZ
variable {N : ℕ}

abbrev Dat (N : ℕ) := (Fin N → ℝ) × (StrictUpperIndexPair N → ℂ)
abbrev RealProdComplexVector (N : ℕ) := ℝ × (Fin N → ℂ)

def Pos (N : ℕ) : Set (Dat N) := {x | (herm x.1 x.2).PosDef}

def F (m : Fin N → ℤ) (σ : ℂ) (x : Dat N) : ℂ :=
  (∏ i : Fin N, (minor (herm x.1 x.2) (i + 1) / minor (herm x.1 x.2) i) ^ m i) *
      (herm x.1 x.2).det ^ σ * cexp (-(herm x.1 x.2).trace)

def ga (v : Fin N → ℂ) (x : ℝ) : ℝ := ∏ j, Real.exp (-(Complex.normSq (v j)) / x)

def g (m : ℤ) (σ : ℂ) (q : RealProdComplexVector N) : ℂ :=
  (q.1 : ℂ) ^ m * (q.1 : ℂ) ^ σ * cexp (-(q.1 : ℂ)) * (ga q.2 q.1 : ℂ)

lemma exists_measurePreserving_prodProdProdComm {α β γ δ : Type} [MeasureSpace α] [MeasureSpace β] [MeasureSpace γ] [MeasureSpace δ]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    [SigmaFinite (volume : Measure γ)] [SigmaFinite (volume : Measure δ)] :
    ∃ e : (α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ),
      (∀ a b c d, e ((a, b), (c, d)) = ((a, c), (b, d))) ∧ MeasurePreserving e volume volume := by
  refine ⟨MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl α)
    (MeasurableEquiv.prodAssoc.symm.trans ((MeasurableEquiv.prodCongr MeasurableEquiv.prodComm
      (MeasurableEquiv.refl δ)).trans MeasurableEquiv.prodAssoc))).trans MeasurableEquiv.prodAssoc.symm),
    fun _ _ _ _ => rfl, ?_⟩
  have hA : MeasurePreserving (MeasurableEquiv.prodComm : β × γ ≃ᵐ γ × β) volume volume :=
    Measure.measurePreserving_swap
  refine (volume_preserving_prodAssoc).trans (((MeasurePreserving.id _).prod
    (((volume_preserving_prodAssoc).symm _).trans ((hA.prod (MeasurePreserving.id _)).trans
      volume_preserving_prodAssoc))).trans ((volume_preserving_prodAssoc).symm _))

lemma exists_mk (N : ℕ) : ∃ e : RealProdComplexVector N × Dat N ≃ᵐ Dat (N+1), MeasurePreserving e volume volume ∧
    ∀ x v d z, (e ((x, v), (d, z))).1 = Fin.cons x d ∧
      (∀ j, (e ((x, v), (d, z))).2 (eP N (Sum.inl j)) = v j) ∧
      ∀ p, (e ((x, v), (d, z))).2 (eP N (Sum.inr p)) = z p := by
  obtain ⟨r, hr, hr'⟩ := exists_measurePreserving_prodProdProdComm (α := ℝ) (β := Fin N → ℂ) (γ := Fin N → ℝ) (δ := StrictUpperIndexPair N → ℂ)
  refine ⟨r.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin N ⊕ StrictUpperIndexPair N => ℂ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => ℂ) (eP N)))), ?_, fun x v d z => ⟨?_, ?_, ?_⟩⟩
  · exact hr'.trans (((volume_preserving_piFinSuccAbove (fun _ : Fin (N+1) => ℝ) 0).symm _).prod
      ((volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin N ⊕ StrictUpperIndexPair N => ℂ)).trans
        (volume_measurePreserving_piCongrLeft (fun _ => ℂ) (eP N))))
  · simp [MeasurableEquiv.prodCongr, hr, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  · intro j
    simp [MeasurableEquiv.prodCongr, hr, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  · intro p
    simp [MeasurableEquiv.prodCongr, hr, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl

lemma meas_sh : Measurable (fun q : RealProdComplexVector N => ((schurDiagonalShift q, schurComplementShift q) : Dat N)) := by
  unfold schurDiagonalShift schurComplementShift
  fun_prop

def shE (N : ℕ) : RealProdComplexVector N × Dat N ≃ᵐ RealProdComplexVector N × Dat N where
  toFun p := (p.1, p.2 + (schurDiagonalShift p.1, schurComplementShift p.1))
  invFun p := (p.1, p.2 - (schurDiagonalShift p.1, schurComplementShift p.1))
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add (meas_sh.comp measurable_fst))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (meas_sh.comp measurable_fst))

lemma measurePreserving_shE : MeasurePreserving (shE N) volume volume := by
  have : SigmaFinite (volume : Measure (Dat N)) := inferInstance
  have : (volume : Measure (Dat N)).IsAddLeftInvariant := by
    have h1 : (volume : Measure (Fin N → ℝ)).IsAddLeftInvariant := inferInstance
    have h2 : (volume : Measure (StrictUpperIndexPair N → ℂ)).IsAddLeftInvariant := inferInstance
    rw [Measure.volume_eq_prod]
    infer_instance
  refine (MeasurePreserving.id (volume : Measure (RealProdComplexVector N))).skew_product
    (g := fun q w => w + (schurDiagonalShift q, schurComplementShift q))
    (measurable_snd.add (meas_sh.comp measurable_fst)) ?_
  exact Filter.Eventually.of_forall fun q => map_add_right_eq_self volume _

lemma exists_psi (N : ℕ) : ∃ e : RealProdComplexVector N × Dat N ≃ᵐ Dat (N+1), MeasurePreserving e volume volume ∧
    ∀ q w, herm (e (q, w)).1 (e (q, w)).2 =
      blk (q.1 : ℂ) q.2 (fun a => star (q.2 a)) (herm (w.1 + schurDiagonalShift q) (w.2 + schurComplementShift q)) := by
  obtain ⟨e, he, he'⟩ := exists_mk N
  refine ⟨(shE N).trans e, measurePreserving_shE.trans he, fun q w => ?_⟩
  obtain ⟨h1, h2, h3⟩ := he' q.1 q.2 (w.1 + schurDiagonalShift q) (w.2 + schurComplementShift q)
  show herm (e ((q.1, q.2), (w.1 + schurDiagonalShift q, w.2 + schurComplementShift q))).1 (e ((q.1, q.2), (w.1 + schurDiagonalShift q, w.2 + schurComplementShift q))).2 = _
  rw [h1]
  exact herm_blk _ _ _ _ _ h2 h3

lemma preimage_pos {e : RealProdComplexVector N × Dat N ≃ᵐ Dat (N+1)} (he : ∀ q w, herm (e (q, w)).1 (e (q, w)).2 =
      blk (q.1 : ℂ) q.2 (fun a => star (q.2 a)) (herm (w.1 + schurDiagonalShift q) (w.2 + schurComplementShift q))) :
    e ⁻¹' Pos (N+1) = (Ioi (0:ℝ) ×ˢ (univ : Set (Fin N → ℂ))) ×ˢ Pos N := by
  ext ⟨q, w⟩
  simp only [Pos, mem_preimage, mem_prod, mem_setOf_eq, mem_univ, and_true, mem_Ioi]
  rw [he, posDef_blk, herm_shift]

lemma meas_pos : ∀ N, MeasurableSet (Pos N)
  | 0 => by
    have : Pos 0 = univ := eq_univ_of_forall fun x =>
      Matrix.PosDef.of_dotProduct_mulVec_pos (Subsingleton.elim _ _) fun t ht => absurd (Subsingleton.elim t 0) ht
    rw [this]
    exact MeasurableSet.univ
  | N + 1 => by
    obtain ⟨e, -, he⟩ := exists_psi N
    have h : MeasurableSet ((Ioi (0:ℝ) ×ˢ (univ : Set (Fin N → ℂ))) ×ˢ Pos N) :=
      (measurableSet_Ioi.prod MeasurableSet.univ).prod (meas_pos N)
    rw [← preimage_pos he, e.measurableSet_preimage] at h
    exact h

lemma F_psi {e : RealProdComplexVector N × Dat N ≃ᵐ Dat (N+1)} (he : ∀ q w, herm (e (q, w)).1 (e (q, w)).2 =
      blk (q.1 : ℂ) q.2 (fun a => star (q.2 a)) (herm (w.1 + schurDiagonalShift q) (w.2 + schurComplementShift q)))
    (m : Fin (N+1) → ℤ) (σ : ℂ) (q : RealProdComplexVector N) (w : Dat N) (hq : 0 < q.1) (hw : w ∈ Pos N) :
    F m σ (e (q, w)) = g (m 0) σ q * F (fun i => m i.succ) σ w := by
  have hx : (q.1 : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hd : (herm w.1 w.2).det = (((herm w.1 w.2).det.re : ℝ) : ℂ) :=
    Complex.ext rfl (by simpa using (Complex.nonneg_iff.1 (hw : (herm w.1 w.2).PosDef).det_pos.le).2.symm)
  have ht : (blk (q.1 : ℂ) q.2 (fun a => star (q.2 a)) (herm (w.1 + schurDiagonalShift q) (w.2 + schurComplementShift q))).trace =
      (q.1 : ℂ) + (herm w.1 w.2).trace + ∑ j, ((Complex.normSq (q.2 j) / q.1 : ℝ) : ℂ) := by
    simp [Matrix.trace, Fin.sum_univ_succ, blk, herm, schurDiagonalShift, Finset.sum_add_distrib, add_assoc]
  unfold F
  rw [he, ht, det_blk _ hx, herm_shift, Fin.prod_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, minor_succ _ hx, minor_zero, herm_shift, mul_one, div_one,
    mul_div_mul_left _ _ hx]
  rw [hd, Complex.mul_cpow_ofReal_nonneg hq.le
    (Complex.zero_le_real.1 (hd ▸ (hw : (herm w.1 w.2).PosDef).det_pos.le)), ← hd]
  simp only [g, ga, Complex.ofReal_prod, Complex.ofReal_exp, ← Complex.exp_sum]
  have : -((q.1 : ℂ) + (herm w.1 w.2).trace + ∑ j, ((Complex.normSq (q.2 j) / q.1 : ℝ) : ℂ)) =
      -(q.1 : ℂ) + (∑ j, ((-(Complex.normSq (q.2 j)) / q.1 : ℝ) : ℂ)) + -(herm w.1 w.2).trace := by
    simp [neg_div, Finset.sum_neg_distrib]
    ring
  rw [this, Complex.exp_add, Complex.exp_add]
  ring

lemma gauss1 {x : ℝ} (hx : 0 < x) :
    ∫ z : ℂ, Real.exp (-(Complex.normSq z) / x) = Real.pi * x := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) (inv_pos.2 hx)
  rw [Complex.finrank_real_complex] at h
  simpa [Complex.normSq_eq_norm_sq, div_eq_mul_inv, mul_comm] using h

lemma integrable_ga_and_integral_eq {x : ℝ} (hx : 0 < x) : Integrable (fun v : Fin N → ℂ => ga v x) ∧
    ∫ v : Fin N → ℂ, ga v x = (Real.pi * x) ^ N := by
  constructor
  · refine Integrable.fintype_prod (f := fun _ (z : ℂ) => Real.exp (-(Complex.normSq z) / x)) fun _ => ?_
    refine Integrable.of_integral_ne_zero ?_
    rw [gauss1 hx]
    positivity
  · unfold ga
    rw [integral_fintype_prod_volume_eq_pow (fun z : ℂ => Real.exp (-(Complex.normSq z) / x)), gauss1 hx]
    simp

lemma int_g (m : ℤ) (σ : ℂ) (h : 0 < (σ + m + N + 1).re) :
    IntegrableOn (g (N := N) m σ) (Ioi (0:ℝ) ×ˢ (univ : Set (Fin N → ℂ))) volume ∧
      ∫ q in Ioi (0:ℝ) ×ˢ (univ : Set (Fin N → ℂ)), g m σ q =
        (Real.pi : ℂ) ^ N * Complex.Gamma (σ + m + N + 1) := by
  set C : ℝ → ℂ := fun x => (x : ℂ) ^ m * (x : ℂ) ^ σ * cexp (-(x : ℂ))
  set h₁ : ℝ → ℂ := fun x => C x * ((Real.pi * x : ℝ) : ℂ) ^ N with hh₁
  have heq : EqOn (fun x : ℝ => (Real.pi : ℂ) ^ N * (((-x).exp : ℂ) * (x : ℂ) ^ (σ + m + N + 1 - 1))) h₁ (Ioi 0) := by
    intro x hx
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
    simp only [hh₁, C, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, mul_pow, add_sub_cancel_right,
      Complex.cpow_add _ _ hx', Complex.cpow_intCast, Complex.cpow_natCast]
    ring
  have hi : IntegrableOn h₁ (Ioi 0) :=
    IntegrableOn.congr_fun ((Complex.GammaIntegral_convergent h).const_mul _) heq measurableSet_Ioi
  have hv : ∫ x in Ioi 0, h₁ x = (Real.pi : ℂ) ^ N * Complex.Gamma (σ + m + N + 1) := by
    rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, Complex.Gamma_eq_integral h]
    rfl
  have hI : Integrable (g (N := N) m σ) (((volume : Measure ℝ).restrict (Ioi 0)).prod volume) := by
    refine (integrable_prod_iff ?_).2 ⟨?_, ?_⟩
    · apply Measurable.aestronglyMeasurable
      unfold g ga
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (integrable_ga_and_integral_eq hx).1.ofReal.const_mul (C x)
    · refine hi.norm.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hp : ∀ v : Fin N → ℂ, ‖g m σ (x, v)‖ = ‖C x‖ * ga v x := fun v => by
        show ‖C x * (ga v x : ℂ)‖ = _
        rw [norm_mul, Complex.norm_of_nonneg (r := ga v x) (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le)]
      simp only [hp]
      rw [integral_const_mul, (integrable_ga_and_integral_eq hx).2, norm_mul, norm_pow,
        Complex.norm_of_nonneg (mul_nonneg Real.pi_pos.le (le_of_lt hx))]
  have hm : (volume : Measure (RealProdComplexVector N)).restrict (Ioi (0:ℝ) ×ˢ univ) =
      ((volume : Measure ℝ).restrict (Ioi 0)).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  refine ⟨by rw [IntegrableOn, hm]; exact hI, ?_⟩
  rw [hm, integral_prod _ hI, ← hv]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  show ∫ v : Fin N → ℂ, C x * (ga v x : ℂ) = _
  rw [integral_const_mul, integral_complex_ofReal, (integrable_ga_and_integral_eq hx).2, Complex.ofReal_pow]

lemma main : ∀ (N : ℕ) (m : Fin N → ℤ) (σ : ℂ), (∀ i : Fin N, 0 < (σ + m i + N - (i.val : ℂ)).re) →
    IntegrableOn (F m σ) (Pos N) volume ∧ ∫ x in Pos N, F m σ x =
      (Real.pi : ℂ) ^ (N * (N - 1) / 2) * ∏ i, Complex.Gamma (σ + m i + N - (i.val : ℂ)) := by
  intro N
  induction N with
  | zero =>
    intro m σ _
    have hP : IsProbabilityMeasure (volume : Measure (Dat 0)) := by
      constructor
      simp [Measure.volume_eq_prod, ← univ_prod_univ, volume_pi, Measure.pi_univ]
    have hF : F m σ = fun _ => (1 : ℂ) := funext fun x => by simp [F, Matrix.trace]
    have hU : Pos 0 = univ := eq_univ_of_forall fun x =>
      Matrix.PosDef.of_dotProduct_mulVec_pos (Subsingleton.elim _ _) fun t ht => absurd (Subsingleton.elim t 0) ht
    rw [hF, hU]
    simp
  | succ N ih =>
    intro m σ h
    obtain ⟨e, hmp, he⟩ := exists_psi N
    have hg0 : 0 < (σ + m 0 + N + 1).re := by
      simpa [add_assoc] using h 0
    obtain ⟨g1, g2⟩ := int_g (N := N) (m 0) σ hg0
    obtain ⟨f1, f2⟩ := ih (fun i => m i.succ) σ fun i => by
      have := h i.succ
      simp at this ⊢
      linarith
    set S : Set (RealProdComplexVector N) := Ioi (0:ℝ) ×ˢ univ
    have hS : MeasurableSet S := measurableSet_Ioi.prod MeasurableSet.univ
    have hcongr : EqOn (fun p : RealProdComplexVector N × Dat N => g (m 0) σ p.1 * F (fun i => m i.succ) σ p.2)
        (fun p => F m σ (e p)) (S ×ˢ Pos N) :=
      fun p hp => (F_psi he m σ p.1 p.2 hp.1.1 hp.2).symm
    have hmes := hS.prod (meas_pos N)
    have hr : (volume : Measure (RealProdComplexVector N × Dat N)).restrict (S ×ˢ Pos N) =
        ((volume : Measure (RealProdComplexVector N)).restrict S).prod ((volume : Measure (Dat N)).restrict (Pos N)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    constructor
    · rw [← hmp.integrableOn_comp_preimage e.measurableEmbedding, preimage_pos he]
      refine IntegrableOn.congr_fun ?_ hcongr hmes
      rw [IntegrableOn, hr]
      exact g1.mul_prod f1
    · rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding, preimage_pos he,
        ← setIntegral_congr_fun hmes hcongr, hr, integral_prod_mul, g2, f2, Fin.prod_univ_succ]
      have hn : (N + 1) * (N + 1 - 1) / 2 = N + N * (N - 1) / 2 := by
        cases N with
        | zero => rfl
        | succ k =>
          simp only [Nat.add_sub_cancel]
          rw [show (k + 1 + 1) * (k + 1) = (k + 1) * k + (k + 1) * 2 by ring,
            Nat.add_mul_div_right _ _ (by norm_num : 0 < 2), add_comm]
      rw [hn, pow_add]
      have hi : ∀ i : Fin N, σ + m i.succ + ((N + 1 : ℕ) : ℂ) - ((i.succ.val : ℕ) : ℂ) = σ + m i.succ + N - i.val :=
        fun i => by push_cast [Fin.val_succ]; ring
      simp only [hi]
      push_cast [Fin.val_zero]
      ring_nf

end ArtinGaloisProofs.PosDefGammaIntegral

theorem ArtinGalois.AutZ.archimedeanIntegralFormula_holds : ArtinGalois.AutZ.ArchimedeanIntegralFormula := by
  unfold ArtinGalois.AutZ.ArchimedeanIntegralFormula
  intro N k _
  refine ⟨∑ i, |(k i : ℝ)|, fun s hs => ?_⟩
  have h : ∀ i : Fin N, (s - N) + ((k i + i.val : ℤ) : ℂ) + N - (i.val : ℂ) = s + k i := fun i => by
    push_cast; ring
  have h' := (ArtinGaloisProofs.PosDefGammaIntegral.main N (fun i => k i + i.val) (s - N) fun i => by
    rw [h i]
    have := Finset.single_le_sum (f := fun i => |(k i : ℝ)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have := neg_abs_le (k i : ℝ)
    simp only [Complex.add_re, Complex.intCast_re]
    linarith).2
  simp only [h] at h'
  exact h'
