import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.ConeMeasurable
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def term (X : Setup K N) (φ : Setup.Test (K := K) (N := N)) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (s : ℂ)
    (l : GL (Fin N) K) (w : X.Z × X.Z) : ℂ :=
  ((X.m w.2 / X.m w.1 : ℝ) : ℂ) ^ s * (φ (w.1.2.out⁻¹ * iK K N l * w.2.2.out).val *
    X.ker w.1.1 w.2.1 l (η' w.1.1 w.1.2.out) (η w.2.1 w.2.2.out))

def UnfoldedIntegrandAt (X : Setup K N) (φ : Setup.Test (K := K) (N := N)) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (s : ℂ) (z : X.Z)
    (x : X.H) (b : FiniteAdelicGeneralLinear₂ K N) : ℂ :=
  if x ∈ X.cone then ((X.detProduct₂ x * Setup.adet b / X.m z : ℝ) : ℂ) ^ s * φ (z.2.out⁻¹ * b).val *
    X.ker z.1 x 1 (η' z.1 z.2.out) (η x b) else 0

lemma weight_eq (x : ℚ) : (((x : ℂ) ^ 2) ^ ((N : ℂ) / 2)) = ((|x| ^ N : ℚ) : ℂ) := by
  have h1 : ((x : ℂ) ^ 2) = (((|(x : ℝ)| ^ 2 : ℝ)) : ℂ) := by
    push_cast
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
  have h2 : ((N : ℂ) / 2) = (((N : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, ← Complex.ofReal_cpow (by positivity)]
  have h3 : (|(x : ℝ)| ^ 2) ^ ((N : ℝ) / 2) = |(x : ℝ)| ^ N := by
    rw [← Real.rpow_natCast (|(x : ℝ)|) 2, ← Real.rpow_mul (abs_nonneg _)]
    rw [show ((2 : ℕ) : ℝ) * ((N : ℝ) / 2) = (N : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [h3]
  push_cast
  rw [← Rat.cast_abs, Complex.ofReal_ratCast]

lemma termA (hD : Dens) (hM : ConeModulusInvariance) (X : Setup K N) {φ : Setup.Test (K := K) (N := N)} {η' : X.ValuedDifferentialForm X.q'}
    {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) (s : ℂ) (z : X.Z) (hz : z.1 ∈ X.cone) (z' : X.Z) (hz' : z'.1 ∈ X.cone)
    (g : GL (Fin N) K) :
    ((((Algebra.norm ℚ g.val.det : ℚ) : ℂ) ^ 2) ^ ((N : ℂ) / 2)) * UnfoldedIntegrandAt X φ η' η s z (X.act g z'.1) (iK K N g * z'.2.out) =
      term X φ η' η s g (z, z') := by
  obtain ⟨hc, hm⟩ := hM K N X g z'.1 z'.2.out hz'
  have hd := hD K N X g z.1 z'.1 (η' z.1 z.2.out) (η z'.1 z'.2.out) (η (X.act g z'.1) (iK K N g * z'.2.out)) hz hz'
    (fun v => hη.eqv g z'.1 hz' z'.2.out v)
  unfold UnfoldedIntegrandAt term
  rw [if_pos hc, hm, weight_eq]
  have hm' : X.detProduct₂ z'.1 * Setup.adet z'.2.out = X.m z' := rfl
  rw [hm', ← hd, mul_assoc (z.2.out⁻¹) (iK K N g) (z'.2.out)]
  ring

lemma Fz_U (hA : AdelicDetProperties) (X : Setup K N) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (η' : X.ValuedDifferentialForm X.q')
    {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) (s : ℂ) (z : X.Z) (x : X.H) (b u : FiniteAdelicGeneralLinear₂ K N) (hu : u ∈ X.U) :
    UnfoldedIntegrandAt X φ η' η s z x (b * u) = UnfoldedIntegrandAt X φ η' η s z x b := by
  unfold UnfoldedIntegrandAt
  split_ifs with hx
  · rw [(hA K N X).2.1, (hA K N X).2.2 u hu, mul_one, ← mul_assoc, Units.val_mul, (hφ.2.2 u hu _).1,
      hη.lev u hu x hx b]
  · rfl

lemma f_eq_Fz (X : Setup K N) (D : Set X.Z) (φ : Setup.Test (K := K) (N := N)) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q)
    (s : ℂ) (z : X.Z) (hz : z ∈ X.slab D) (z'' : X.Z) :
    f X D φ η' η s (z, z'') = UnfoldedIntegrandAt X φ η' η s z z''.1 z''.2.out := by
  unfold f UnfoldedIntegrandAt
  by_cases hx : z''.1 ∈ X.cone
  · rw [Set.indicator_of_mem (show (z, z'') ∈ X.slab D ×ˢ {z : X.Z | z.1 ∈ X.cone} from ⟨hz, hx⟩), if_pos hx]
    rfl
  · rw [Set.indicator_of_notMem (fun h => hx h.2), if_neg hx]

lemma f_act (hA : AdelicDetProperties) (X : Setup K N) (D : Set X.Z) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ)
    (η' : X.ValuedDifferentialForm X.q') {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) (s : ℂ) (z : X.Z) (hz : z ∈ X.slab D) (z' : X.Z)
    (g : GL (Fin N) K) :
    f X D φ η' η s (z, (X.act g z'.1, iK K N g • z'.2)) = UnfoldedIntegrandAt X φ η' η s z (X.act g z'.1) (iK K N g * z'.2.out) := by
  rw [f_eq_Fz X D φ η' η s z hz]
  have h1 : (iK K N g • z'.2 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = QuotientGroup.mk (iK K N g * z'.2.out) := by
    conv_lhs => rw [← QuotientGroup.out_eq' z'.2]
    rfl
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U (iK K N g * z'.2.out)
  dsimp only
  rw [h1, hu, Fz_U hA X hφ η' hη s z _ _ _ u.2]

lemma termB (hD : Dens) (hM : ConeModulusInvariance) (hA : AdelicDetProperties) (X : Setup K N) (D : Set X.Z) {φ : Setup.Test (K := K) (N := N)}
    (hφ : X.IsTest φ) (η' : X.ValuedDifferentialForm X.q') {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) (s : ℂ) (z : X.Z) (hz : z ∈ X.slab D)
    (hz1 : z.1 ∈ X.cone) (z' : X.Z) (hz' : z'.1 ∈ X.cone) (g : GL (Fin N) K) :
    ‖term X φ η' η s g (z, z')‖ₑ = ENNReal.ofReal (|((Algebra.norm ℚ g.val.det : ℚ) : ℝ)| ^ N) *
      ‖f X D φ η' η s (z, (X.act g z'.1, iK K N g • z'.2))‖ₑ := by
  rw [f_act hA X D hφ η' hη s z hz z' g, ← termA hD hM X hη s z hz1 z' hz' g, enorm_mul, weight_eq]
  congr 1
  rw [← Complex.ofReal_ratCast, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
  congr 1
  push_cast
  exact abs_of_nonneg (by positivity)

def ZetaTermsMeasurable : Prop := ForallSetupsDomainsForms fun _ _ _ _ X D η' η => ∀ φ, X.IsTest φ → ∀ s : ℂ,
  AEStronglyMeasurable (X.itg φ η' η s) ((X.μ.prod X.μ).restrict (X.slab D ×ˢ D)) ∧
  AEMeasurable (fun w => ∑' l, ‖term X φ η' η s l w‖ₑ) ((X.μ.prod X.μ).restrict (X.slab D ×ˢ D)) ∧
  ∀ z, Measurable (fun z'' => ‖f X D φ η' η s (z, z'')‖ₑ)

lemma termIntegrand_eq (X : Setup K N) (φ : Setup.Test (K := K) (N := N)) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (s : ℂ)
    (w : X.Z × X.Z) : X.itg φ η' η s w = ∑' l, term X φ η' η s l w := by
  unfold Setup.itg term
  rw [tsum_mul_left]

theorem unfI_of_adelicDetProperties_of_quo (hC : Cnt) (hD : Dens) (hM : ConeModulusInvariance) (hA : AdelicDetProperties) (hQ : Quo) (hQL : QuotientUnfoldingLintegral) (hMT : ZetaTermsMeasurable) : ZetaUnfoldingIdentity := by
  intro K _ _ N X D η' η hFD hη' hη φ hφ s hint
  obtain ⟨hmI, hmS, hmF⟩ := hMT K N X D η' η hFD hη' hη φ hφ s
  have hc := hC K N X
  have := measurableSingletonClass_levelQuotient X
  have hsl := measurableSet_slab₅ X hc D hFD.1
  have hsf : SFinite X.μ := by unfold Setup.μ; infer_instance
  have hprod : (X.μ.prod X.μ).restrict (X.slab D ×ˢ D) = (X.μ.restrict (X.slab D)).prod (X.μ.restrict D) :=
    (Measure.prod_restrict _ _).symm
  have hL : ∀ z ∈ X.slab D, ∫⁻ z' in D, ∑' l, ‖term X φ η' η s l (z, z')‖ₑ ∂X.μ =
      ∫⁻ z'' in {z'' : X.Z | z''.1 ∈ X.cone}, ‖f X D φ η' η s (z, z'')‖ₑ ∂X.μ := by
    intro z hz
    rw [hQL K N X D hFD _ (hmF z)]
    refine setLIntegral_congr_fun hFD.1 (fun z' hz' => ?_)
    refine tsum_congr fun g => ?_
    rw [termB hD hM hA X D hφ η' hη s z hz (hFD.2.1 z hz.1) z' (hFD.2.1 z' hz') g, Rat.cast_abs]
  have hint2 : IntegrableOn (X.itg φ η' η s) (X.slab D ×ˢ D) (X.μ.prod X.μ) := by
    refine ⟨hmI, ?_⟩
    unfold HasFiniteIntegral
    calc ∫⁻ w, ‖X.itg φ η' η s w‖ₑ ∂((X.μ.prod X.μ).restrict (X.slab D ×ˢ D))
        ≤ ∫⁻ w, ∑' l, ‖term X φ η' η s l w‖ₑ ∂((X.μ.prod X.μ).restrict (X.slab D ×ˢ D)) := by
          refine lintegral_mono fun w => ?_
          rw [termIntegrand_eq]
          exact enorm_tsum_le_tsum_enorm
      _ = ∫⁻ z in X.slab D, ∫⁻ z' in D, ∑' l, ‖term X φ η' η s l (z, z')‖ₑ ∂X.μ ∂X.μ := by
          rw [hprod] at hmS ⊢
          rw [lintegral_prod _ hmS]
      _ = ∫⁻ z in X.slab D, ∫⁻ z'' in {z'' : X.Z | z''.1 ∈ X.cone}, ‖f X D φ η' η s (z, z'')‖ₑ ∂X.μ ∂X.μ :=
          setLIntegral_congr_fun hsl hL
      _ ≤ ∫⁻ z, ∫⁻ z'', ‖f X D φ η' η s (z, z'')‖ₑ ∂X.μ ∂X.μ :=
          (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun z => setLIntegral_le_lintegral _ _)
      _ = ∫⁻ w, ‖f X D φ η' η s w‖ₑ ∂(X.μ.prod X.μ) := (lintegral_prod _ hint.aestronglyMeasurable.enorm).symm
      _ < ⊤ := hint.2
  unfold Setup.ZetaIntegral
  have hint3 : Integrable (X.itg φ η' η s) ((X.μ.restrict (X.slab D)).prod (X.μ.restrict D)) := by
    rw [← hprod]; exact hint2
  rw [hprod, integral_prod _ hint3, integral_prod _ hint]
  have hzero : ∀ z, z ∉ X.slab D → ∫ z'', f X D φ η' η s (z, z'') ∂X.μ = 0 := by
    intro z hz
    have : ∀ z'', f X D φ η' η s (z, z'') = 0 := fun z'' =>
      Set.indicator_of_notMem (fun h => hz h.1) _
    simp only [this, integral_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  refine setIntegral_congr_ae hsl ?_
  filter_upwards [hint.prod_right_ae] with z hz hzs
  have hz1 := hFD.2.1 z hzs.1
  have hEq : ∀ z'' : X.Z, f X D φ η' η s (z, z'') =
      X.cone.indicator (fun x => UnfoldedIntegrandAt X φ η' η s z x z''.2.out) z''.1 := by
    intro z''
    rw [f_eq_Fz X D φ η' η s z hzs]
    by_cases hx : z''.1 ∈ X.cone
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; unfold UnfoldedIntegrandAt; rw [if_neg hx]
  have hzI : Integrable (fun z'' : X.Z => X.cone.indicator (fun x => UnfoldedIntegrandAt X φ η' η s z x z''.2.out) z''.1) X.μ := by
    refine hz.congr (Filter.Eventually.of_forall fun z'' => ?_)
    exact hEq z''
  have hF := ((hQ K N X D η' η hFD hη' hη).2 η ⟨hη.smooth, hη.eqv, hη.lev, hη.scale, hη.basic⟩).2.2
    (UnfoldedIntegrandAt X φ η' η s z) (fun a u hu x => Fz_U hA X hφ η' hη s z x a u hu) hzI
  rw [integral_congr_ae (Filter.Eventually.of_forall hEq), hF]
  refine setIntegral_congr_fun hFD.1 (fun z' hz' => ?_)
  rw [termIntegrand_eq]
  exact tsum_congr fun g => (termA hD hM X (φ := φ) (η' := η') hη s z hz1 z' (hFD.2.1 z' hz') g).symm

theorem unfoldingIntegralSplit_of (hMT : ZetaTermsMeasurable) : UnfoldingIntegralSplit := fun hC hD hM hA hQ hQL => unfI_of_adelicDetProperties_of_quo hC hD hM hA hQ hQL hMT
end ArtinGaloisProofs.ThetaIntegralUnfolding
