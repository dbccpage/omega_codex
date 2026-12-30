import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part04.Lemmas.Part08
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part14

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.D
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.C ProPGrothendieck.CurveTowers.T.B Polynomial
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
open scoped NNReal
variable {p : ℕ} [hp : Fact p.Prime] {ζ : Qb p} (z : IsPrimitiveRoot ζ p)
variable {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {L : IntermediateField (Qb p) F} {s : F}
include z
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_expansion_adjoin_root_one_add (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {A : Subring F} (em : HasIsometricExpansion v L A s) (a1 : ∀ a ∈ A, v a ≤ 1) {y : F} (ey : y ^ p = 1 + s) :
    ∃ (c : Qb p) (A' : Subring F), c ^ p = 1 ∧ A ≤ A' ∧ HasIsometricExpansion v (L⟮y⟯.restrictScalars (Qb p)) A' (c • y - 1) := by
  have pp := hp.out
  obtain ⟨aL, ac, fr, ms, φ, φs, h1⟩ := em
  let ψ₀ : A →+* integralSeriesOverFiniteExtensions p := φ.codRestrict _ fun a => ⟨⟨_, (h1 a).2.2, fun n => subset_adjoin _ _ ⟨n, rfl⟩⟩, fun n => ((h1 a).2.1.2 ⟨n, rfl⟩).trans (a1 _ a.2)⟩
  have nψ : ∀ a, integralSeriesGaussNorm p (ψ₀ a) = v a := fun a => le_antisymm (integralSeriesGaussNorm_le_of_norm_coeff_le fun n => (h1 a).2.1.2 ⟨n, rfl⟩) (let ⟨n, e⟩ := (h1 a).2.1.1; e.ge.trans (norm_coeff_le_integralSeriesGaussNorm (ψ₀ a) n))
  let φ₀ : A →+* integralSeriesOverFiniteExtensions p := (rsS p).comp ψ₀
  have n0 : ∀ a, integralSeriesGaussNorm p (φ₀ a) = v a := fun a => (integralSeriesGaussNorm_substHom _).trans (nψ a)
  have hC : ∀ (a : A) (c : Qb p), a.1 = algebraMap _ _ c → (φ₀ a).1 = PowerSeries.C c := fun a c e => coe_substHom_eq_C_of_eq_C (F := ψ₀ a) ((h1 a).1 c e)
  have hs : φ₀ ⟨s, ms⟩ = oneAddXPowSubOne p := by
    have : ψ₀ ⟨s, ms⟩ = variableSeries p := Subtype.ext φs
    change rsS p (ψ₀ _) = _
    rw [this, substHom_variableSeries_eq_oneAddXPowSubOne]
  let E := FractionRing (integralSeriesOverFiniteExtensions p)
  have ji := IsFractionRing.injective (integralSeriesOverFiniteExtensions p) E
  let _ : Algebra A L := (A.subtype.codRestrict L fun a => aL _ a.2).toAlgebra
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective _ _).2 fun _ _ e => Subtype.ext (congrArg (fun t : L => t.1) e)
  have su : ∀ a : L, ∃ b c : A, a = algebraMap A L b / algebraMap A L c := fun a =>
    let ⟨b, m, o, k⟩ := fr a a.2; ⟨⟨_, k⟩, ⟨b, m⟩, Subtype.ext (mul_div_cancel_right₀ _ o).symm⟩
  have := IsFractionRing.of_field A L su
  have fi : Function.Injective ((algebraMap (integralSeriesOverFiniteExtensions p) E).comp φ₀) := ji.comp ((injective_iff_map_eq_zero φ₀).2 fun a e => Subtype.ext (v.eq_zero.1 (by rw [← n0, e, map_zero])))
  let _ : Algebra L E := (IsFractionRing.lift fi).toAlgebra
  have al : ∀ a : A, algebraMap L E (algebraMap A L a) = algebraMap _ E (φ₀ a) := IsFractionRing.lift_algebraMap fi
  obtain ⟨w₀, e₀⟩ := h1_val _ (isNonarchimedean_integralSeriesGaussNorm (p := p))
  obtain ⟨v', e'⟩ := h1_val _ na
  obtain ⟨w, ew⟩ : ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap _ E a) = w₀ a :=
    ⟨w₀.extendToLocalization (S := nonZeroDivisors _) (fun a m o => nonZeroDivisors.ne_zero m ((integralSeriesGaussNorm p).eq_zero.1 (by rw [← e₀, (w₀.mem_supp_iff a).1 o]; rfl))) E, fun a => Valuation.extendToLocalization_apply_map_apply ..⟩
  have wl : ∀ a : L, w (algebraMap L E a) = v' a := fun a => by
    obtain ⟨b, c, rfl⟩ := su a
    rw [map_div₀, map_div₀, al, al, ew, ew, IntermediateField.coe_div, map_div₀]
    congr 1 <;> exact NNReal.eq (by rw [e₀, e', n0]; rfl)
  have l1 := (norm_sub_one_pos_and_lt_one z).2
  have ζ1 : ‖ζ‖ ≤ 1 := by simpa using (IsUltrametricDist.norm_add_le_max (ζ - 1) 1).trans (max_le l1.le norm_one.le)
  let u : A := 1 + ⟨s, ms⟩
  have eu : y ^ p = algebraMap L F (algebraMap A L u) := by rw [ey]; rfl
  let Y : integralSeriesOverFiniteExtensions p := 1 + variableSeries p
  have eY : algebraMap _ E Y ^ p = algebraMap L E (algebraMap A L u) := by
    rw [al, ← map_pow]
    refine congrArg _ ?_
    rw [map_add, map_one, hs, oneAddXPowSubOne]
    ring
  generalize algebraMap A L u = u at eu eY
  have zL := z.map_of_injective (algebraMap _ L).injective
  have r0 : aeval y (X ^ p - C u) = 0 := by simp [eu]
  have mo := monic_X_pow_sub_C u pp.ne_zero
  have sp : ∀ (K : Type) [Field K] [Algebra L K] (α : K), α ^ p = algebraMap L K u → ∀ t ∈ ({y} : Set F), IsIntegral L t ∧ ((minpoly L t).map (algebraMap L K)).Splits := fun K _ _ α e t o => by
    obtain rfl := o
    refine ⟨⟨_, mo, r0⟩, Splits.of_dvd ?_ (mo.map _).ne_zero (Polynomial.map_dvd _ (minpoly.dvd _ _ r0))⟩
    simpa using X_pow_sub_C_splits_of_isPrimitiveRoot (zL.map_of_injective (algebraMap L K).injective) e
  obtain ⟨ψ⟩ := nonempty_algHom_adjoin_of_splits (sp E _ eY)
  have eg : AdjoinSimple.gen L y ^ p = algebraMap L _ u := Subtype.ext eu
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (Qb p) L).injective
  have := adjoin.finiteDimensional (sp E _ eY y rfl).1
  have : Normal L L⟮y⟯ := normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, by rw [IntermediateField.minpoly_eq]; exact splits_of_mem_adjoin L F (sp _ _ eg) x.2⟩
  have : IsGalois L L⟮y⟯ := ⟨⟩
  obtain ⟨γ, hγ⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := L) (v'.comap (L⟮y⟯.val : L⟮y⟯ →+* F)).valuationSubring (w.comap (ψ : L⟮y⟯ →+* E)).valuationSubring (SetLike.ext fun a => by
    change v' a ≤ 1 ↔ w (ψ (algebraMap L _ a)) ≤ 1
    rw [ψ.commutes, wl])
  let θ := ψ.comp γ.toAlgHom
  have eq : (w.comap (θ : L⟮y⟯ →+* E)).IsEquiv (v'.comap (L⟮y⟯.val : L⟮y⟯ →+* F)) := Valuation.isEquiv_of_val_le_one hγ
  clear_value θ
  let A' := ((algebraMap (integralSeriesOverFiniteExtensions p) E).range.comap (θ : L⟮y⟯ →+* E)).map (L⟮y⟯.val : L⟮y⟯ →+* F)
  have mA : ∀ a ∈ A', a ∈ L⟮y⟯ := fun _ ⟨b, _, e⟩ => e ▸ b.2
  obtain ⟨g, hg⟩ := h1_hom ((θ : L⟮y⟯ →+* E).comp (A'.subtype.codRestrict L⟮y⟯ fun a => mA _ a.2)) _ ji fun ⟨_, b, m, rfl⟩ => m
  have θA : ∀ a : A, θ (algebraMap L _ (algebraMap A L a)) = algebraMap _ E (φ₀ a) := fun a => (θ.commutes _).trans (al a)
  have le : A ≤ A' := fun a m => ⟨_, ⟨_, (θA ⟨a, m⟩).symm⟩, rfl⟩
  have gA : ∀ a m, g ⟨a, le m⟩ = φ₀ ⟨a, m⟩ := fun a m => ji ((hg _).trans (θA ⟨a, m⟩))
  have ng : ∀ a, integralSeriesGaussNorm p (g a) = v a := fun a => by
    obtain ⟨n, e, -⟩ := exists_first_norm_coeff_eq_iSup (g a)
    have := (eq.eq_iff (r := ⟨a, mA _ a.2⟩) (s := algebraMap L _ (algebraMap _ L (PowerSeries.coeff n (g a).1)))).1 (NNReal.eq (by
      change (w (θ _) : ℝ) = w (θ _)
      rw [θ.commutes, wl, e']
      exact (congrArg (fun t => (w t : ℝ)) (hg a).symm).trans (by rw [ew, e₀]; exact e.symm.trans (vc _).symm)))
    exact (e.symm.trans ((e' _).trans (vc _)).symm).trans ((congrArg NNReal.toReal this).symm.trans (e' _))
  obtain ⟨i, hi⟩ : ∃ i : ℕ, θ (AdjoinSimple.gen L y) = algebraMap _ E (φ₀ ⟨_, ac ζ ζ1⟩ ^ i * Y) := by
    have k := congrArg (eval (θ (AdjoinSimple.gen L y))) (X_pow_sub_C_eq_prod (zL.map_of_injective (algebraMap L E).injective) pp.pos eY)
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at k
    rw [← map_pow, eg, θ.commutes, sub_self, eq_comm, Finset.prod_eq_zero_iff] at k
    obtain ⟨i, -, k⟩ := k
    exact ⟨i, by rw [map_mul, map_pow, ← al]; exact sub_eq_zero.1 k⟩
  have yA : y ∈ A' := ⟨AdjoinSimple.gen L y, ⟨_, hi.symm⟩, rfl⟩
  have hc : ((ζ ^ i)⁻¹) ^ p = 1 := by rw [inv_pow, ← pow_mul, mul_comm, pow_mul, z.pow_eq_one, one_pow, inv_one]
  have c1 : ‖(ζ ^ i)⁻¹‖ ≤ 1 := ((pow_eq_one_iff_of_nonneg (norm_nonneg _) pp.ne_zero).1 (by rw [← norm_pow, hc, norm_one])).le
  have ζ0 : ζ ^ i ≠ 0 := pow_ne_zero _ (z.ne_zero pp.ne_zero)
  have hθt : θ (algebraMap L _ (algebraMap A L ⟨_, ac _ c1⟩) * AdjoinSimple.gen L y - 1) = algebraMap _ E (variableSeries p) := by
    have h2 : φ₀ ⟨_, ac _ c1⟩ * φ₀ ⟨_, ac ζ ζ1⟩ ^ i = 1 := by
      rw [← map_pow, ← map_mul, ← map_one φ₀]
      refine congrArg _ (Subtype.ext ?_)
      change algebraMap (Qb p) F (ζ ^ i)⁻¹ * algebraMap (Qb p) F ζ ^ i = 1
      rw [← map_pow, ← map_mul, inv_mul_cancel₀ ζ0, map_one]
    rw [map_sub, map_mul, θA, hi, map_one, ← map_mul, ← mul_assoc, h2, one_mul, ← map_one (algebraMap (integralSeriesOverFiniteExtensions p) E), ← map_sub]
    refine congrArg _ ?_
    change 1 + variableSeries p - 1 = variableSeries p
    ring
  have et : ((algebraMap L L⟮y⟯ (algebraMap A L ⟨_, ac _ c1⟩) * AdjoinSimple.gen L y - 1 : L⟮y⟯) : F) = (ζ ^ i)⁻¹ • y - 1 := by
    rw [Algebra.smul_def]; rfl
  have mt : (ζ ^ i)⁻¹ • y - 1 ∈ A' := ⟨_, ⟨variableSeries p, hθt.symm⟩, et⟩
  have gt : g ⟨_, mt⟩ = variableSeries p := ji ((hg _).trans ((congrArg θ (Subtype.ext et.symm)).trans hθt))
  refine ⟨(ζ ^ i)⁻¹, A', hc, le, mA, fun c o => le (ac c o), fun a m => ?_, mt, (integralSeriesOverFiniteExtensions p).subtype.comp g, congrArg Subtype.val gt, fun a => ⟨fun c e => ?_, ?_, ?_⟩⟩
  · have : a ∈ Subfield.closure (A' : Set F) := by
      replace m : a ∈ L⟮y⟯ := m
      induction m using adjoin_induction with
      | mem _ o => exact Subfield.subset_closure (o ▸ yA)
      | algebraMap c =>
        obtain ⟨b, c, rfl⟩ := su c
        exact div_mem (Subfield.subset_closure (le b.2)) (Subfield.subset_closure (le c.2))
      | add _ _ _ _ a b => exact add_mem a b
      | inv _ _ a => exact inv_mem a
      | mul _ _ _ _ a b => exact mul_mem a b
    obtain ⟨b, mb, c, mc, rfl⟩ := Subfield.mem_closure_iff.1 this
    rw [Subring.closure_eq] at mb mc
    obtain rfl | c0 := eq_or_ne c 0
    · exact ⟨1, one_mem _, one_ne_zero, by simp⟩
    · exact ⟨c, mc, c0, by rwa [div_mul_cancel₀ _ c0]⟩
  · obtain ⟨a, m⟩ := a
    obtain rfl : a = _ := e
    exact (congrArg Subtype.val (gA _ (ac c ((vc c).symm.trans_le ((ng ⟨_, m⟩).symm.trans_le (integralSeriesGaussNorm_le_one _)))))).trans (hC _ c rfl)
  · exact ⟨(exists_first_norm_coeff_eq_iSup (g a)).imp fun n e => e.1.trans (ng a), by rintro _ ⟨n, rfl⟩; exact (norm_coeff_le_integralSeriesGaussNorm (g a) n).trans_eq (ng a)⟩
  · obtain ⟨K, _, k⟩ := (g a).2.1
    exact FiniteDimensional.of_injective (inclusion (adjoin_le_iff.2 (Set.range_subset_iff.2 k))).toLinearMap (inclusion_injective (adjoin_le_iff.2 (Set.range_subset_iff.2 k)))
end ProPGrothendieck.MotivicMarkedExtensions.T1.D
