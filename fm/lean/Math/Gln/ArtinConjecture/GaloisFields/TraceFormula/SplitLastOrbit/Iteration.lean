import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitLastOrbit.ColumnAverageInvariance
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.StabiliserSection
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitIteration
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G) {n r : ℕ}

theorem or_eq (hn : 2 * r < n) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) :
    Q.OrS n r Φ a₁ a₂ = Q.FactoredOrbitalIntegral n r r Φ a₁ a₂ := by
  have := Q.D.haar
  have : IsFiniteMeasureOnCompacts Q.splitQuotientMeasure := IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  have : SigmaFinite Q.D.dx := inferInstance
  have : SigmaFinite Q.splitQuotientMeasure := inferInstance
  have hs1 : ∀ {ι : Type} [Fintype ι], SigmaFinite (Measure.pi fun _ : ι => Q.D.dx) := fun {ι} _ => inferInstance
  have hs2 : ∀ {ι : Type} [Fintype ι], SigmaFinite (Measure.pi fun _ : ι => Q.splitQuotientMeasure) := fun {ι} _ => inferInstance
  have h0 : r + r - n = 0 := by omega
  have : IsEmpty (QL.Tri (r + r - n + 1)) := ⟨fun p => by
    have := p.2
    have := p.1.1.isLt
    have := p.1.2.isLt
    simp only [Fin.lt_def] at *
    omega⟩
  have : IsEmpty (Fin (r - r) × Fin r) := ⟨fun p => by have := p.1.isLt; omega⟩
  let eA : QL.TA n r ≃ QL.TYd n r r := Equiv.subtypeEquivRight fun p => by
    simp only [h0, Nat.sub_self, Nat.add_zero, Nat.zero_le, true_and, not_le]
  let eB : QL.UpperTriangularTailIndex n r ≃ QL.TYk n r r := Equiv.subtypeEquivRight fun p => by
    simp only [h0, Nat.sub_self, Nat.add_zero, Nat.zero_le, true_and]
  let ψA := MeasurableEquiv.piCongrLeft (fun _ : QL.TYd n r r => Q.x.K) eA
  let ψB := MeasurableEquiv.piCongrLeft (fun _ : QL.TYk n r r => Q.x.K) eB
  let M := MeasurableEquiv.refl (Fin r × Fin (n - r - 1) → Q.x.K)
  let T := ψA.prodCongr ((ψB.prodCongr M).prodCongr (ψB.prodCongr M))
  have hA := measurePreserving_piCongrLeft (fun _ : QL.TYd n r r => Q.splitQuotientMeasure) eA
  have hB := measurePreserving_piCongrLeft (fun _ : QL.TYk n r r => Q.D.dx) eB
  have hM := MeasurePreserving.id (Measure.pi fun _ : Fin r × Fin (n - r - 1) => Q.D.dx)
  have hT : MeasurePreserving T _ _ := hA.prod ((hB.prod hM).prod (hB.prod hM))
  unfold QS.FactoredOrbitalIntegral QS.FactoredOrbitalMeasure QS.FactoredOrbitalIntegrand QS.OrS
  rw [Measure.pi_of_empty (fun _ : QL.Tri (r + r - n + 1) => Q.splitQuotientMeasure), integral_dirac,
    Measure.pi_of_empty (fun _ : Fin (r - r) × Fin r => Q.splitQuotientMeasure), Measure.dirac_prod,
    MeasurableEmbedding.integral_map (measurableEmbedding_prodMk_left _)]
  have eU : ∀ U : QL.Tri (r + r - n + 1) → Q.x.K, Q.upperLeftEmbedSplit (r + r - n + 1) r (Q.uT U) = 1 ∧ Q.splitUnipotentCharacter U = 1 := fun U => by
    refine ⟨Matrix.ext fun i c => ?_, ?_⟩
    · simp only [QS.upperLeftEmbedSplit, Matrix.of_apply, Matrix.one_apply]
      split_ifs with h h' h'
      · subst h'
        simp [QS.uT]
      · exact absurd (Fin.ext (show i.val = c.val by omega)) h'
      all_goals rfl
    · simp only [QS.splitUnipotentCharacter]
      rw [Finset.sum_eq_zero]
      · simp
      · intro p _
        exact isEmptyElim p
  rw [(eU _).2, map_one, mul_one, ← hT.integral_comp T.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have eu : ∀ (X : Fin (r - r) × Fin r → Q.x.K) (bA : QL.TA n r → Q.x.K) (bB : QL.UpperTriangularTailIndex n r → Q.x.K)
      (z : Fin r × Fin (n - r - 1) → Q.x.K), Q.factoredUnipotentSection n r r X (ψA bA) (ψB bB) z = Q.splitUnipotentSection n r bA bB z := fun X bA bB z => by
    refine Matrix.ext fun i c => ?_
    rw [QS.factoredUnipotentSection, Matrix.mul_apply]
    by_cases hi : i.val < r
    · have hrow : ∀ t, Q.splitBlockSectionMatrix n r r X (ψA bA) (ψB bB) (fun _ => 0) i t = if i = t then 1 else 0 := fun t => by
        simp only [QS.splitBlockSectionMatrix, Matrix.of_apply]
        rw [dif_neg (show ¬(r ≤ i.val ∧ r ≤ t.val ∧ i.val < t.val) by omega),
          dif_neg (show ¬(r ≤ i.val ∧ i.val < r ∧ t.val < r) by omega)]
        simp
      rw [Finset.sum_eq_single i (fun t _ ht => by rw [hrow, if_neg (Ne.symm ht), zero_mul]) (by simp), hrow,
        if_pos rfl, one_mul]
      simp only [QS.nZS, QS.splitUnipotentSection, Matrix.of_apply]
      rw [dif_neg (show ¬(r ≤ i.val ∧ r ≤ c.val ∧ i.val < c.val) by omega)]
    rw [Finset.sum_eq_single c (fun t _ ht => by
      by_cases h3 : t.val < r
      · have e : Q.splitBlockSectionMatrix n r r X (ψA bA) (ψB bB) (fun _ => 0) i t = 0 := by
          simp only [QS.splitBlockSectionMatrix, Matrix.of_apply]
          rw [if_neg (show ¬ i = t from fun e => hi (by rw [e]; exact h3)), dif_neg (show ¬(r ≤ i.val ∧ r ≤ t.val ∧ i.val < t.val) by omega),
            dif_neg (show ¬(r ≤ i.val ∧ i.val < r ∧ t.val < r) by omega),
            dif_neg (show ¬(i.val < r ∧ r + 1 ≤ t.val) by omega)]
        rw [e, zero_mul]
      · simp [QS.nZS, ht, h3]) (by simp)]
    rw [show Q.nZS n r r z c c = 1 by simp [QS.nZS], mul_one]
    simp only [QS.splitBlockSectionMatrix, QS.splitUnipotentSection, Matrix.of_apply]
    by_cases h : i = c
    · simp [h]
    rw [if_neg h, if_neg h]
    by_cases h1 : r ≤ i.val ∧ r ≤ c.val ∧ i.val < c.val
    · rw [dif_pos h1, dif_pos h1]
      by_cases h2 : c.val - r < n - 2 * r
      · rw [dif_pos h2, dif_neg (by omega)]
        exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : QL.TYd n r r => Q.x.K) eA bA ⟨(⟨i.val - r, by omega⟩, ⟨c.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, h2⟩
      · rw [dif_neg h2, dif_pos (by omega)]
        exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : QL.TYk n r r => Q.x.K) eB bB ⟨(⟨i.val - r, by omega⟩, ⟨c.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, by simp only; omega⟩
    · rw [dif_neg h1, dif_neg h1, dif_neg (show ¬(r ≤ i.val ∧ i.val < r ∧ c.val < r) by omega),
        dif_neg (show ¬(i.val < r ∧ r + 1 ≤ c.val) by omega), dif_neg (show ¬(i.val < r ∧ r + 1 ≤ c.val) by omega)]
  have eA0 : ψA 0 = 0 := by
    funext q
    obtain ⟨q, rfl⟩ := eA.surjective q
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : QL.TYd n r r => Q.x.K) eA 0 q
  have ee : Q.shiftedIndicatorMatrix n r r = Q.eRS n r := by
    funext i c
    simp [QS.shiftedIndicatorMatrix, QS.eRS, h0]
  have e2 : ∀ bB z, Q.factoredUnipotentSection n r r 0 0 (ψB bB) z = Q.splitUnipotentSection n r 0 bB z := fun bB z => by rw [← eA0, eu]
  show _ = _
  simp only [T, MeasurableEquiv.prodCongr, MeasurableEquiv.coe_mk, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    (eU _).1, one_mul, ee, M, MeasurableEquiv.coe_toEquiv, MeasurableEquiv.refl_apply, eu, e2]

theorem cst_mul (c d : kˣ) :
    ((‖algebraMap k Q.x.K (c * d : kˣ)‖ * ‖algebraMap k Q.x.K (G.c.σ (c * d : kˣ))‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      ((‖algebraMap k Q.x.K c‖ * ‖algebraMap k Q.x.K (G.c.σ c)‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        ((‖algebraMap k Q.x.K d‖ * ‖algebraMap k Q.x.K (G.c.σ d)‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
  rw [← Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), ← Complex.ofReal_mul]
  simp only [Units.val_mul, map_mul, norm_mul]
  push_cast
  ring_nf

theorem main (h0 : SplitFactoredStepZero (F := F) (k := k)) (h1 : SplitFactoredStepPos (F := F) (k := k)) (hA : SplitFactoredLastOrbit (F := F) (k := k)) :
    SplitIterationQuadraticLatticeGrowth (F := F) (k := k) := by
  intro G m r' hmr Q a εf rr hL hD hDy
  set K := m + 1 - (r' + 1) - 1 with hK
  obtain ⟨cA, hcA⟩ := hA G m r' hmr Q a εf rr hL hD hDy
  let S := fun (c : kˣ) => ((‖algebraMap k Q.x.K c‖ * ‖algebraMap k Q.x.K (G.c.σ c)‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ)
  have hc : ∀ i, i < K → ∃ c : kˣ, ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
      ∀ η : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η → ∀ g₁ g₂ : Q.x.G (r' + 1),
      Q.FactoredOrbitalIntegral (m + 1) (r' + 1) (r' + 1 + i + 1 - 1) (fun s => ∫ x : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K),
          η x * Φ ((lowerUnipotentRow (m + 1) (r' + 1) (r' + 1 + i + 1) x.1)⁻¹ * s * lowerUnipotentRow (m + 1) (r' + 1) (r' + 1 + i + 1) x.2) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))) g₁.val g₂.val =
        ((‖algebraMap k Q.x.K c‖ * ‖algebraMap k Q.x.K (G.c.σ c)‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) *
        Q.FactoredOrbitalIntegral (m + 1) (r' + 1) (r' + 1 + i + 1) (fun s => ∫ z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K),
          (∫ x : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K), η x * (Q.D.ψ (-(∑ i, x.1 i * z.1 i) + ∑ i, x.2 i * z.2 i) : ℂ) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))) *
          Φ ((upperUnipotentColumn (m + 1) (r' + 1) (r' + 1 + i + 1) z.1)⁻¹ * s * upperUnipotentColumn (m + 1) (r' + 1) (r' + 1 + i + 1) z.2) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))) g₁.val g₂.val := by
    intro i hi
    by_cases hj : r' + 1 + i + 1 + (r' + 1) ≤ m + 1
    · exact h0 G m r' hmr Q a εf rr hL hD hDy _ (by omega) (by omega) hj
    · exact h1 G m r' hmr Q a εf rr hL hD hDy _ (by omega) (by omega) (not_le.1 hj)
  choose! cf hcf using hc
  obtain ⟨ρ, hρ, hψ1, hψ2⟩ := ArtinGaloisProofs.a5x_iter.level Q.D
  have hq1 : 1 < (Q.x.q : ℝ) := SymplecticTransfer.one_lt_residueCard₇ Q.x.v
  have hq0 : 0 < (Q.x.q : ℝ) := zero_lt_one.trans hq1
  obtain ⟨L₁, hL₁⟩ := pow_unbounded_of_one_lt ρ hq1
  refine ⟨(∏ i ∈ Finset.range K, cf i) * cA, L₁ + 1, fun ω Φ lev hΦ hinv lv hl0 hstep g₁ g₂ => ?_⟩
  set δ : ℝ := ((Q.x.q : ℝ) ^ (lev + 1))⁻¹ with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 (by omega))
  have hδl : δ ≤ (Q.x.q : ℝ) ^ (-(lev : ℤ)) := by
    rw [_root_.zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos hq0 _) (pow_le_pow_right₀ hq1.le (by omega))
  let e : ℕ → ℕ := fun i => if i = 0 then 0 else lv (i - 1)
  let Ψ : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ := fun i =>
    (List.range i).foldl (fun Ψ i => Q.colInt (m + 1) (r' + 1) (r' + 1 + 1 + i) (lv i) Ψ) Φ
  have hΨs : ∀ i, Ψ (i + 1) = Q.colInt (m + 1) (r' + 1) (r' + 1 + i + 1) (lv i) (Ψ i) := fun i => by
    simp only [Ψ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [show r' + 1 + 1 + i = r' + 1 + i + 1 by omega]
  have hT : ∀ i, Q.Test ω (Ψ i) := fun i => by
    induction i with
    | zero => exact hΦ
    | succ i ih => rw [hΨs]; exact test_col Q ih (by omega) _
  have he : ∀ i, e i + lev + (L₁ + 1) ≤ lv i := fun i => by
    cases i with
    | zero => simp only [e, if_true]; omega
    | succ i =>
      simp only [e, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      exact (by omega : lv i + lev + (L₁ + 1) ≤ 2 * lv i + lev + (L₁ + 1)).trans (hstep i)
  have hI : ∀ i, i ≤ K → Inv2 Q (r' + 1) (r' + 1 + i) δ ((Q.x.q : ℝ) ^ e i) (Ψ i) := by
    intro i hi
    induction i with
    | zero =>
      intro h hh
      have hb : ∀ i j, ‖h.val i j - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) i j‖ ≤ (Q.x.q : ℝ) ^ (-(lev : ℤ)) :=
        fun i j => ((hh i j).2.2.2.2).trans hδl
      have h1' : ∀ i j : Fin (m + 1), ‖(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) i j -
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) i j‖ ≤ (Q.x.q : ℝ) ^ (-(lev : ℤ)) := fun i j => by
        rw [sub_self, norm_zero]; positivity
      refine ⟨fun A => ?_, fun B => ?_⟩
      · simpa [Ψ] using hinv A 1 h.val h1' hb
      · simpa [Ψ, Matrix.coe_units_inv] using hinv B h.val 1 hb h1'
    | succ i ih =>
      rw [hΨs, show e (i + 1) = lv i from rfl, show r' + 1 + (i + 1) = r' + 1 + i + 1 by omega]
      exact col_inv2 Q (hT i) (c₀ := r' + 1 + i) (by omega) (by omega) (by omega) hδ hδ1 (one_le_pow₀ hq1.le)
        (pow_le_pow_right₀ hq1.le (by have := he i; omega)) (ih (by omega))
  set A : ℂ := ((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) with hAdef
  have htel : ∀ i, i ≤ K → Q.OrS (m + 1) (r' + 1) Φ g₁.val g₂.val =
      S (∏ t ∈ Finset.range i, cf t) * A ^ i * Q.FactoredOrbitalIntegral (m + 1) (r' + 1) (r' + 1 + i) (Ψ i) g₁.val g₂.val := by
    intro i hi
    induction i with
    | zero => simp [Ψ, S, or_eq Q hmr]
    | succ i ih =>
      have hl : ρ / (Q.x.q : ℝ) ^ lv i ≤ δ / (Q.x.q : ℝ) ^ e i := by
        rw [hδdef, inv_eq_one_div, div_div, ← pow_add, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        calc ρ * (Q.x.q : ℝ) ^ (lev + 1 + e i) ≤ (Q.x.q : ℝ) ^ L₁ * (Q.x.q : ℝ) ^ (lev + 1 + e i) :=
              mul_le_mul_of_nonneg_right hL₁.le (by positivity)
          _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hq1.le (by have := he i; omega)
      rw [ih (by omega), splitOrbital_columnAverage_step Q hρ hψ1 hψ2 hδ.le (one_le_pow₀ hq1.le) (hI i (by omega)) hl g₁.val g₂.val _ (by omega)
        (fun η a b => hcf i (by omega) ω (Ψ i) (hT i) η a b g₁ g₂), ← hΨs, show r' + 1 + (i + 1) = r' + 1 + i + 1 by omega,
        Finset.prod_range_succ]
      simp only [S]
      rw [cst_mul Q, pow_succ, hAdef]
      ring
  have hA0 : A ≠ 0 := by
    rw [hAdef, Complex.ofReal_ne_zero]
    exact mul_ne_zero (norm_ne_zero_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero g₁))
      (norm_ne_zero_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero g₂))
  have hexp : ((m + 1 : ℂ) - (r' + 1) - 1) / 2 + ((m + 1 : ℂ) - (r' + 1) - 1) / 2 = (K : ℂ) := by
    have : (K : ℕ) + r' + 2 = m + 1 := by omega
    have : (K : ℂ) + r' + 2 = m + 1 := by exact_mod_cast this
    linear_combination -this
  have hfin := hcA ω (Ψ K) (hT K) g₁ g₂
  rw [htel K le_rfl, show r' + 1 + K = m by omega, ← Complex.cpow_natCast, ← hexp, Complex.cpow_add _ _ hA0,
    cst_mul Q]
  simp only [S] at *
  rw [mul_assoc, mul_assoc (A ^ _) (A ^ _), hAdef, hfin]
  simp only [Ψ, QS.natPhi, hK]
  ring

end ArtinGaloisProofs.SplitOrbitIteration

theorem ArtinGalois.EllipticWhittakerLocal.xS1iter2_holds : ArtinGalois.EllipticWhittakerLocal.SplitIterationOfFactoredSteps := by
  unfold ArtinGalois.EllipticWhittakerLocal.SplitIterationOfFactoredSteps
  intro F k _ _ _ _ _
  exact ArtinGaloisProofs.SplitOrbitIteration.main
