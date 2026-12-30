import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.PairIntegral.EqualRankOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairIntegralEqualRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.L_c69

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem core (hq1 : NumberFieldPlaces.St_q1) (hbas : AdelicAnalysis.St_bas) (hcmp : AdelicAnalysis.St_cmp) (hpsi : AdelicAnalysis.St_psi) (hchar : AdelicAnalysis.St_char) (hmat : ReductionTheory.St_mat)
    (hco1 : MirabolicExpansion.St_co1) (hco3 : MirabolicExpansion.CoefficientColumnMeanZero) (htowP : MirabolicExpansion.ProductOfCoefficientTowers) (hhalf : MirabolicExpansion.St_half) (htowM : MirabolicExpansion.TowerCharacterTwist) (hfit : RankinSelbergAuxiliaryStatement)
    (hfamA : TestVectorFamilyEqualRank) (hcon1 : St_con1) (hend : St_end) (hLocP : PairIntegrandLocalFactors) (hperP : PairPeriodUnramifiedCharacter) (htri : St_tri)
    (X : Dat k k) (hXι : X.ι = RingHom.id _) (hXc : X.c = 1) (D : (Ad k)ˣ) (hD : IsDif D) (S₀ S₁ : Finset (Pl k)) (pos : 0 < n)
    (a b : Sys k) (t : Fin n → (Ad k)ˣ) (ht1 : ∀ i, i.val + 1 = n → t i = 1)
    (htB : ∀ S : Finset (Pl k), S₁ ⊆ S → S ∩ S₀ ⊆ S₁ → Base 1 D (S : Set (Pl k)) t)
    (η η' : (Ad k)ˣ →* ℂ) (M₁ : (Ad k)ˣ) (φ φ' : AdelicBoundedContinuous k n) (hP : IsPreparedCuspForm X η S₁ a M₁ φ) (hP' : IsPreparedCuspForm X η' S₁ b M₁ φ')
    (hW : co 1 0 φ (dg t) ≠ 0) (hW' : co (-1) 0 φ' (dg t) ≠ 0) (ha : ∀ v ∉ S₁, (a v).prod ≠ 0) (hb : ∀ v ∉ S₁, (b v).prod ≠ 0) :
    ∃ u σ₀ : ℝ, 1 ≤ σ₀ ∧ ∀ (r : ℕ) (R : ℝ), 0 < r → 1 < R → ∃ C : ℝ, ∀ S ⊇ S₁, S ∩ S₀ ⊆ S₁ → ∀ χ (e : Pl k → ℂ), IsChar χ →
      χ ^ r = 1 → (∀ v ∉ S, IsUnramifiedWithValueAt χ v (e v)) → Good S (fun v Y => eulerFactorPolynomial (ten (a v) (b v)) (e v * Y)) (1 + u * I) σ₀ R
        (Real.exp (C * lg S)) (∀ v ∉ S, a v = (b v).map fun z => (qs v (u * I))⁻¹ / e v / z) := by
  have hmem' : In η' (S₁ : Set (Pl k)) b φ' := by have := hP'.mem; rwa [placesOver_self₂] at this
  have hlev' : Lev Set.univ M₁ φ' := by simpa [unitsMap_eq_id X.toExt hXι] using hP'.lev
  have ht' : X.ιu ∘ t = t := unitsMap_comp_eq_self X.toExt hXι t
  obtain ⟨u1, hu1⟩ := (hchar k).2 η hP.ch
  obtain ⟨u2, hu2⟩ := (hchar k).2 η' hP'.ch
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
  have hu : ∀ y : ℝ, η (zr k y) * η' (zr k y) = exp (-(n * ((u1 + u2) / n : ℝ) * y) * I) := by
    intro y
    rw [hu1, hu2, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  refine ⟨(u1 + u2) / n, 0 + n, by have : (1 : ℝ) ≤ n := by exact_mod_cast pos
                                   linarith, fun r R hr hR => ?_⟩
  set u : ℝ := (u1 + u2) / n with hudef
  obtain ⟨εe, hεe0, _, hE⟩ := hend k n 0 R pos le_rfl hR
  obtain ⟨εt, hεt0, hT⟩ := htri k n
  have hβ : 0 < ‖co (-1) 0 φ' (dg t)‖ := norm_pos_iff.2 hW'
  obtain ⟨εc, hεc0, hC⟩ := close (hcmp k n) (co (-1) 0 φ') (co_cont hco1 _ _ _) M₁ (co_lev hco1 _ _ _ hlev') (dg t)
    (‖co (-1) 0 φ' (dg t)‖ / 4) (by positivity)
  obtain ⟨v, ε', M₀, K, e, hv1, hv2, hv3, hε', hF⟩ := hfamA k k n X η S₁ a M₁ φ t D D (min εe (min εt εc)) pos
    (lt_min hεe0 (lt_min hεt0 hεc0)) hD hD hP ht1
  obtain ⟨Cf, hCf⟩ := hfit k k X D M₁ r S₁ hr hP.md
  obtain ⟨C1, hC1⟩ := hcon1 k n (AdelicBoundedContinuous k n) v pos hv1 hv2 hv3
  obtain ⟨Ce, hCe⟩ := hE t ε' ‖φ'‖ M₀ K (co X.c 0 φ (dg (X.ιu ∘ t))) (1 + u * I) ‖co (-1) 0 φ' (dg t)‖ hε'
    (by rw [hXc, ht']; exact hW) hβ (by simp)
  rw [ht'] at hCe
  obtain ⟨C, hCb⟩ := bound Ce C1 ‖φ'‖ (e * Cf) (norm_nonneg _)
  refine ⟨C, fun S hS hS0 χ ee hχ hχr hee => ?_⟩
  obtain ⟨M, hM, hlnM⟩ := hCf S hS
  have hB := htB S hS hS0
  obtain ⟨T, hT1, hTin, hTint, hΦ⟩ := hF S hS r M hM (by rw [hXc, placesOver_self₂, ht']; exact hB)
  obtain ⟨hΦc, hΦcu, hFam, hWhi⟩ := hΦ (fun x => if cut (M ^ e) x then T (v (pinf ∘ x)) else 0) (fun x => rfl)
  set Φ : (Fin n → Ad k) → AdelicBoundedContinuous k n := fun x => if cut (M ^ e) x then T (v (pinf ∘ x)) else 0 with hΦdef
  rw [placesOver_self₂] at hTint
  simp only [placesOver_self₂] at hTin
  obtain ⟨hχz, hχN⟩ := hT r χ hr hχr
  have ea : (fun (p : ℕ) (g : G k n) => co X.c p (Φ (lastRow₄ g)) (X.j le_rfl g)) = fun p g => co 1 p (Φ (lastRow₄ g)) g := by
    funext p g; rw [hXc, j_id hmat X.toExt hXι]
  have ea0 : (fun (g : G k n) => co X.c 0 (Φ (lastRow₄ g)) (X.j le_rfl g)) = fun g => co 1 0 (Φ (lastRow₄ g)) g := congrFun ea 0
  rw [ea, ht'] at hFam
  rw [ea0, ht'] at hWhi
  have hHa : Half 1 fun (p : ℕ) (g : G k n) => co 1 p (Φ (lastRow₄ g)) g := by
    have := hhalf k n n le_rfl 1 Φ hΦc (fun x => (hΦcu x).1)
    simpa only [(hmat _ n).reductionTheoryField1.1] using this
  have hHb : Half (-1) fun (p : ℕ) (g : G k n) => co (-1) p φ' g := by
    have := hhalf k n n le_rfl (-1) (fun _ => φ') continuous_const (fun _ => hmem'.1.1)
    simpa only [(hmat _ n).reductionTheoryField1.1] using this
  have hTow : Tow fun (p : ℕ) (g : G k n) => co 1 p (Φ (lastRow₄ g)) g * (co (-1) p φ' g * χ (GeneralLinearGroup.det g)) := by
    have := htowM k n _ χ (htowP k n _ _ hHa hHb fun p hp hp0 g => hco3 k n (-1) φ' hmem'.1 p g hp0 hp) hχ
    simpa only [mul_assoc] using this
  have hbb : ∀ (p : ℕ) (g : G k n), ‖co (-1) p φ' g * χ (GeneralLinearGroup.det g)‖ ≤ ‖φ'‖ := by
    intro p g; rw [norm_mul, hχ.abs, mul_one]; exact co_bd hco1 _ _ _ _
  have hHasAllGauges := hasAllGauges_mul_bounded hFam.gall (fun p g => co (-1) p φ' g * χ (GeneralLinearGroup.det g)) ‖φ'‖ hbb
  have hMe := isModulus_pow₂ hM.md e
  obtain ⟨P, hCont, hPer⟩ := hC1 (M ^ e) (Lop T φ' χ hχ) u _ (isModulus_univ hMe)
    (fun x => ⟨Lop_inv T φ' χ hχ _ (hTin x).1.1 hmem'.1.1, fun y g => by
      rw [Lop_cen hmat T φ' χ hχ _ η η' (hTin x).2.1 hmem'.2.1 _ (hχz y), hu]⟩) hTow hHasAllGauges
    (fun g => by
      show co 1 (n - 1) (Φ (lastRow₄ g)) g * (co (-1) (n - 1) φ' g * χ (GeneralLinearGroup.det g)) = _
      rw [(hco1 k n 1).top (n - 1) _ (by omega), (hco1 k n (-1)).top (n - 1) _ (by omega)]
      by_cases hc : cut (M ^ e) (lastRow₄ g)
      · rw [if_pos hc, Lop_apply, hΦdef]; simp only [if_pos hc]
      · rw [if_neg hc, hΦdef]; simp only [if_neg hc]; simp)
  have hnz : co 1 0 (Φ (lastRow₄ (dg t))) (dg t) ≠ 0 := by
    have := hFam.low 1 (near_one _ hε'.le _)
    rw [mul_one] at this
    intro h0
    rw [h0, norm_zero] at this
    have h2 : 0 < ‖co X.c 0 φ (dg t)‖ := norm_pos_iff.2 (by rw [hXc]; exact hW)
    linarith
  have hLoc := hLocP k n n le_rfl X η η' χ S a b t t D ee _ φ' pos hXι hD hWhi (in_mono hmem' (by exact_mod_cast hS))
    (by rw [hXc]; exact hB) (base_neg hB) (fun v hv => ⟨hee v hv, ha v fun h => hv (hS h), hb v fun h => hv (hS h)⟩) hnz hW'
  rw [sub_self, zero_div] at hLoc
  have hG := hCe S (min εe (min εt εc)) M (M ^ e) _ (fun g => co (-1) 0 φ' g * χ (GeneralLinearGroup.det g))
    (co (-1) 0 φ' (dg t) * χ (GeneralLinearGroup.det (dg t))) _ P _ (min_le_left _ _) hMe hFam (hbb 0)
    (by rw [norm_mul, hχ.abs, mul_one])
    (fun σ hσ => by
      have h1 := hχN S M σ hM.lt (near_eps hσ ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 := hC S _ M σ ((min_le_right _ _).trans (min_le_right _ _)) (fun v _ => norm_localPart_le_of_fit hM v) hσ
      rw [map_mul, map_mul, h1, mul_one, ← sub_mul, norm_mul, norm_mul, hχ.abs, mul_one, mul_one]
      exact h2)
    (fun y g hy => by
      rw [chi_unr (hbas k) (hcmp k n) hχ S ee hee y g hy, co_lev hco1 (-1) 0 φ' hlev' y g (near_univ hy fun v hv => by
        rw [hP'.md.2.2 v fun h => hv (hS h)]; simp)])
    (hTow.meas 0 pos)
    (fun y g hy => hTow.invariantZ 0 pos y g (((hmat _ n).z0 y).2.2.1.1 (((hmat _ n).z0 y).2.1.2 hy)))
    (fun y g hy => by
      show ‖co 1 0 (Φ (lastRow₄ (y * g))) (y * g)‖ = ‖co 1 0 (Φ (lastRow₄ g)) g‖
      rw [hHa.unipotentEquivariant 0 pos y g (((hmat _ n).z0 y).2.2.1.1 (((hmat _ n).z0 y).2.1.2 hy)), norm_mul, (hpsi k).2.1, one_mul])
    hLoc hCont
  obtain ⟨hl1, hl2⟩ := ln_pow_and_ln_nonpos_of_modulus hM.md e
  refine good_mono hG (hCb (lg S) (ln (M ^ e)) _ (one_le_logSize_places hq1 S) ?_ ?_ (norm_nonneg _) (Lop_norm T φ' χ hχ hT1)) fun hP0 w hw => ?_
  · rw [hl1]; exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg e) hl2
  · rw [hl1, mul_assoc, ← mul_neg]; exact mul_le_mul_of_nonneg_left hlnM (Nat.cast_nonneg e)
  · refine hperP k n (T (∫ x, v x)) φ' χ u w (a w) (b w) (ee w) pos hTint.1.1 hmem'.1.1 hχ (hee w hw) (hTint.2.2 w hw)
      (hmem'.2.2 w fun h => hw (hS h)) (fun y g g' => ?_) ?_
    · rw [hTint.2.1, hmem'.2.1, map_pow, hχz, one_pow, mul_one, ← hu]; ring
    · have := hPer hP0
      have e2 : (⇑(Lop T φ' χ hχ (∫ x, v x)) : G k n → ℂ) =
          fun g => T (∫ x, v x) g * (φ' g * χ (GeneralLinearGroup.det g)) := by
        funext g; exact Lop_apply _ _ _ _ _ _
      rwa [e2] at this

end GeneralLinearForms.Proofs₂.PairIntegralEqualRank
