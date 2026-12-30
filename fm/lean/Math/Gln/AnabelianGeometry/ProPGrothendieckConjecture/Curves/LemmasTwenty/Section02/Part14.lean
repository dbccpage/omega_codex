import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part14

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.C Polynomial
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
open scoped NNReal
theorem exists_pow_eq_one_add_of_henselian {S : Type} [CommRing S] [IsDomain S] (I : Ideal S) [HenselianRing S I] {p : ℕ} (pp : p.Prime) {π κ z h h₀ : S} (π0 : π ≠ 0) (k : IsUnit κ) (e : π * p = π ^ p * κ)
    (u : IsUnit (1 + π * z)) (ez : (1 + π * z) ^ p = 1 + π ^ p * h₀) (m : h₀ - h ∈ I) : ∃ Y, Y ^ p = 1 + π ^ p * h := by
  have p0 := pow_ne_zero p π0
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq pp (C π * X) (C 1 : S[X])
  obtain ⟨f, hf⟩ : ∃ f, C (π ^ p) * f = (C π * X + C 1) ^ p - C (1 + π ^ p * h) := ⟨X ^ p + C κ * X * r - C h, by
    have := congrArg C e
    rw [hr]
    simp only [map_mul, map_pow, map_add, map_one, map_natCast, mul_pow, one_pow] at this ⊢
    linear_combination -(X * r) * this⟩
  have ev : ∀ a, π ^ p * f.eval a = (1 + π * a) ^ p - (1 + π ^ p * h) := fun a => by simpa [add_comm] using congrArg (eval a) hf
  have mo : f.Monic := by
    have := congrArg leadingCoeff hf
    rw [leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt (by rw [degree_pow, degree_linear π0]; simpa using pp.pos)), leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_linear π0, leadingCoeff_C] at this
    exact (mul_eq_left₀ p0).1 this
  have de : f.derivative.eval z = κ * (1 + π * z) ^ (p - 1) := mul_left_cancel₀ p0 (by
    have := congrArg (eval z <| derivative ·) hf
    simp only [derivative_C_mul, derivative_sub, derivative_C, derivative_pow, derivative_add, derivative_X, eval_mul, eval_C, eval_pow, eval_add, eval_X, sub_zero, add_zero, mul_one] at this
    rw [this, ← mul_assoc, ← e, add_comm]; ring)
  obtain ⟨a, ha, -⟩ := HenselianRing.is_henselian (I := I) f mo z (by rwa [mul_left_cancel₀ p0 (show π ^ p * f.eval z = π ^ p * (h₀ - h) by rw [ev, ez]; ring)]) (de ▸ (k.mul (u.pow _)).map _)
  exact ⟨1 + π * a, sub_eq_zero.1 (by rw [← ev, ha.eq_zero, mul_zero])⟩
theorem h1_val {R : Type} [CommRing R] [Nontrivial R] (N : AbsoluteValue R ℝ) (na : IsNonarchimedean N) : ∃ w : Valuation R ℝ≥0, ∀ a, (w a : ℝ) = N a :=
  ⟨{ toFun a := ⟨N a, N.nonneg a⟩
     map_zero' := Subtype.ext N.map_zero
     map_one' := Subtype.ext N.map_one
     map_mul' a b := Subtype.ext (N.map_mul a b)
     map_add_le_max' a b := le_max_iff.2 (le_max_iff.1 (na a b)) }, fun _ => rfl⟩
theorem h1_hom {A S E : Type} [Ring A] [Ring S] [Ring E] (f : A →+* E) (j : S →+* E) (i : Function.Injective j) (h : ∀ a, f a ∈ j.range) : ∃ g : A →+* S, ∀ a, j (g a) = f a := by
  choose g e using h
  exact ⟨⟨⟨⟨g, i (by simp [e])⟩, fun _ _ => i (by simp [e])⟩, i (by simp [e]), fun _ _ => i (by simp [e])⟩, e⟩
variable {p : ℕ} [hp : Fact p.Prime] {ζ : Qb p} (z : IsPrimitiveRoot ζ p)
include z
theorem exists_series_pow_prime_eq_one_add (H : integralSeriesOverFiniteExtensions p) : ∃ Y : integralSeriesOverFiniteExtensions p, Y.1 ^ p = 1 + PowerSeries.C ((ζ - 1) ^ p) * H.1 := by
  have pp := hp.out
  obtain ⟨H, ⟨K, _, a⟩, b⟩ := H
  obtain ⟨l0, l1⟩ := norm_sub_one_pos_and_lt_one z
  have π0 := norm_pos_iff.1 l0
  have na : IsNonarchimedean (NormedField.toAbsoluteValue (Qb p)) := IsUltrametricDist.norm_add_le_max
  obtain ⟨κ, k1, k2, -⟩ := exists_smul_p_eq_pow_smul_abv_eq_one (F := Qb p) na (fun _ => rfl) z
  obtain ⟨y, ey⟩ := IsAlgClosed.exists_pow_nat_eq (1 + (ζ - 1) ^ p * PowerSeries.coeff 0 H) pp.pos
  obtain ⟨x, rfl⟩ : ∃ x, y = 1 + (ζ - 1) * x := ⟨(y - 1) / (ζ - 1), by rw [mul_div_cancel₀ _ π0, add_sub_cancel]⟩
  have x1 : ‖x‖ ≤ 1 := not_lt.1 fun o => by
    have := abv_add_lt_of_lt_of_lt na (abv_add_lt_of_lt_of_lt na ((val_artinSchreier_lt_one_of_kummer (F := Qb p) na (fun _ => rfl) z (mul_lt_one_of_nonneg_of_lt_one_left l0.le l1 (b 0)) ey).trans (one_lt_pow₀ o pp.ne_zero)) ((b 0).trans_lt (one_lt_pow₀ o pp.ne_zero)))
      (lt_self_pow₀ o pp.one_lt)
    rw [sub_add_cancel, sub_add_cancel, map_pow] at this
    exact this.false
  have : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] {ζ - 1, κ, x}) := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let K' := K ⊔ adjoin ℚ_[p] {ζ - 1, κ, x}
  let R : Subring (Qb p) := K'.toSubring ⊓ integralElementsSubring₂ na
  have m : ∀ t ∈ ({ζ - 1, κ, x} : Set _), t ∈ K' := fun t o => le_sup_right (a := K) (subset_adjoin _ _ o)
  have un : ∀ t : R, ‖t.1‖ = 1 → IsUnit (PowerSeries.C t) := fun t o => (IsUnit.of_mul_eq_one (⟨t.1⁻¹, K'.inv_mem t.2.1, (norm_inv _).trans_le (by rw [o, inv_one])⟩ : R)
    (Subtype.ext (mul_inv_cancel₀ (norm_ne_zero_iff.1 (o ▸ one_ne_zero))))).map _
  let π : R := ⟨ζ - 1, m _ (by simp), l1.le⟩
  let x' : R := ⟨x, m _ (by simp), x1⟩
  let h : ℕ → R := fun n => ⟨PowerSeries.coeff n H, le_sup_left (a := K) (a n), b n⟩
  obtain ⟨Y, e⟩ := exists_pow_eq_one_add_of_henselian (.span {PowerSeries.X}) pp (π := PowerSeries.C π) (z := PowerSeries.C x') (h := PowerSeries.mk h) (h₀ := PowerSeries.C (h 0))
    (fun o => π0 (congrArg Subtype.val (PowerSeries.C_injective (o.trans (map_zero _).symm)))) (un ⟨κ, m _ (by simp), k2.le⟩ k2)
    (by rw [← map_natCast PowerSeries.C, ← map_pow, ← map_mul, ← map_mul]; exact congrArg _ (Subtype.ext k1))
    (by
      rw [← map_mul, ← map_one PowerSeries.C, ← map_add]
      refine un _ ((abv_eq_of_abv_sub_lt₂ na (b := 1) ?_).trans (map_one _))
      change ‖1 + (ζ - 1) * x - 1‖ < ‖(1 : Qb p)‖
      rw [add_sub_cancel_left, norm_mul, norm_one]
      exact mul_lt_one_of_nonneg_of_lt_one_left l0.le l1 x1)
    (by rw [← map_one PowerSeries.C, ← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_add, ← map_pow]; exact congrArg _ (Subtype.ext ey))
    (Ideal.mem_span_singleton.2 (PowerSeries.X_dvd_iff.2 (by simp)))
  refine ⟨⟨Y.map R.subtype, ⟨K', inferInstance, fun n => (PowerSeries.coeff n Y).2.1⟩, fun n => (PowerSeries.coeff n Y).2.2⟩, ?_⟩
  rw [← map_pow, e, map_add, map_one, map_mul, ← map_pow, PowerSeries.map_C]
  congr 2
  ext n
  simp [h]
variable {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {L : IntermediateField (Qb p) F} {s : F}
theorem h1_up (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {A : Subring F} (em : HasIsometricExpansion v L A s) (a1 : ∀ a ∈ A, v a ≤ 1) {G y : F} (mG : G ∈ A) (ey : y ^ p = 1 + (ζ - 1) ^ p • G) :
    ∃ A' ≥ A, HasIsometricExpansion v (L⟮y⟯.restrictScalars (Qb p)) A' s := by
  have pp := hp.out
  obtain ⟨aL, ac, fr, ms, φ, φs, h1⟩ := em
  let φ₀ : A →+* integralSeriesOverFiniteExtensions p := φ.codRestrict _ fun a => ⟨⟨_, (h1 a).2.2, fun n => subset_adjoin _ _ ⟨n, rfl⟩⟩, fun n => ((h1 a).2.1.2 ⟨n, rfl⟩).trans (a1 _ a.2)⟩
  have n0 : ∀ a, integralSeriesGaussNorm p (φ₀ a) = v a := fun a => le_antisymm (integralSeriesGaussNorm_le_of_norm_coeff_le fun n => (h1 a).2.1.2 ⟨n, rfl⟩) (let ⟨n, e⟩ := (h1 a).2.1.1; e.ge.trans (norm_coeff_le_integralSeriesGaussNorm (φ₀ a) n))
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
  have π1 : ‖(ζ - 1) ^ p‖ ≤ 1 := (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) l1.le)
  let u : A := 1 + ⟨_, ac _ π1⟩ * ⟨G, mG⟩
  have eu : y ^ p = algebraMap L F (algebraMap A L u) := by rw [ey, Algebra.smul_def]; rfl
  obtain ⟨Y, eY⟩ := exists_series_pow_prime_eq_one_add z (φ₀ ⟨G, mG⟩)
  replace eY : algebraMap _ E Y ^ p = algebraMap L E (algebraMap A L u) := by
    rw [al, ← map_pow]
    refine congrArg _ (Subtype.ext (eY.trans ?_))
    change _ = φ u
    rw [map_add, map_one, map_mul, (h1 _).1 _ rfl]; rfl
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
  have yA : y ∈ A' := by
    have k := congrArg (eval (θ (AdjoinSimple.gen L y))) (X_pow_sub_C_eq_prod (zL.map_of_injective (algebraMap L E).injective) pp.pos eY)
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at k
    rw [← map_pow, eg, θ.commutes, sub_self, eq_comm, Finset.prod_eq_zero_iff] at k
    obtain ⟨i, -, k⟩ := k
    exact ⟨AdjoinSimple.gen L y, ⟨φ₀ ⟨_, ac ζ ζ1⟩ ^ i * Y, by rw [map_mul, map_pow, ← al]; exact (sub_eq_zero.1 k).symm⟩, rfl⟩
  refine ⟨A', le, mA, fun c o => le (ac c o), fun a m => ?_, le ms, (integralSeriesOverFiniteExtensions p).subtype.comp g, (congrArg Subtype.val (gA s ms)).trans φs, fun a => ⟨fun c e => ?_, ?_, ?_⟩⟩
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
    exact (congrArg Subtype.val (gA _ (ac c ((vc c).symm.trans_le ((ng ⟨_, m⟩).symm.trans_le (integralSeriesGaussNorm_le_one _)))))).trans ((h1 _).1 c rfl)
  · exact ⟨(exists_first_norm_coeff_eq_iSup (g a)).imp fun n e => e.1.trans (ng a), by rintro _ ⟨n, rfl⟩; exact (norm_coeff_le_integralSeriesGaussNorm (g a) n).trans_eq (ng a)⟩
  · obtain ⟨K, _, k⟩ := (g a).2.1
    exact FiniteDimensional.of_injective (inclusion (adjoin_le_iff.2 (Set.range_subset_iff.2 k))).toLinearMap (inclusion_injective (adjoin_le_iff.2 (Set.range_subset_iff.2 k)))
omit z in
theorem h1_of : H1 := by
  intro p _ F _ _ v D L _ na vc s _ _ W ζ G y sm dk z mG G1 ey ur
  obtain ⟨g, mg, g0, H, mH, e⟩ := h1_a na vc z sm dk mG G1 ey ur
  have ac := h1_c vc dk
  obtain ⟨-, -, hA, -, fr, ms, φ, φs, h1, -⟩ := dk
  rw [show L⟮y⟯ = L⟮y * g⟯ from le_antisymm (adjoin_simple_le_iff.2 (by
    simpa [g0] using div_mem (mem_adjoin_simple_self L (y * g)) (IntermediateField.algebraMap_mem _ (⟨g, mg⟩ : L))))
    (adjoin_simple_le_iff.2 (mul_mem (mem_adjoin_simple_self L y) (IntermediateField.algebraMap_mem _ (⟨g, mg⟩ : L))))]
  exact h1_up z na vc ⟨fun a m => ((hA a).1 m).1, ac, fun a m => (fr a m).1, ms, φ, φs, fun a => ⟨(h1 a).1, (h1 a).2.1, (h1 a).2.2.1⟩⟩ (fun a m => ((hA a).1 m).2.1) mH e
end ProPGrothendieck.CurveTowers.T.B
