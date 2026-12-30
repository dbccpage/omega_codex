import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFactorization.Defs
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.WeightFactorizationAssembly
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.HankelTransformContinuation

def cv {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (e₂ s : ℝ) (z : W.Pt i) (μ : B.P →₀ ℕ) : ℂ :=
  mono (part 0 s W.φ) μ * MvPowerSeries.coeff μ (QuadraticExpSeries (WeightExpansionGrouping.ell W c i e₂ z))

lemma countP (hA : MeanValueSeriesProperties.MeanValueBasicProperties) {B : Places} (hAx : B.HasBoundedNormMultiplicity) : Countable B.P := by
  have h : (Set.univ : Set B.P) ⊆ ⋃ n : ℕ, {p : B.P | (nm p : ℝ) ≤ n} := by
    intro p _
    exact Set.mem_iUnion.2 ⟨nm p, by simp⟩
  have hc : (Set.univ : Set B.P).Countable :=
    (Set.countable_iUnion fun n : ℕ => ((hA.1 B hAx).2.1 (n : ℝ)).1.countable).mono h
  exact Set.countable_univ_iff.1 hc

lemma placeNorm_le_length_of_mem_support (hA : MeanValueSeriesProperties.MeanValueBasicProperties) {B : Places} (hAx : B.HasBoundedNormMultiplicity) (μ : B.P →₀ ℕ) (p : B.P) (hp : p ∈ μ.support) :
    nm p ≤ len μ := by
  have h2 : ∀ q : B.P, 2 ≤ nm q := fun q => ((hA.1 B hAx).1 q).2.2.2
  unfold len Finsupp.prod
  calc nm p ≤ nm p ^ μ p := Nat.le_self_pow (Finsupp.mem_support_iff.1 hp) _
    _ ≤ ∏ q ∈ μ.support, nm q ^ μ q :=
      Finset.single_le_prod' (f := fun q => nm q ^ μ q) (fun q _ => Nat.one_le_pow _ _ (by linarith [h2 q])) hp

lemma mono_part (hA : MeanValueSeriesProperties.MeanValueBasicProperties) {B : Places} (hAx : B.HasBoundedNormMultiplicity) (b : B.P → ℂ) (s : ℝ) (μ : B.P →₀ ℕ) (hμ : (len μ : ℝ) ≤ s) :
    mono (part 0 s b) μ = mono b μ := by
  unfold mono
  apply Finsupp.prod_congr
  intro p hp
  have h1 : (nm p : ℝ) ≤ s := le_trans (by exact_mod_cast placeNorm_le_length_of_mem_support hA hAx μ p hp) hμ
  have h0 : (0 : ℝ) < nm p := by
    have := ((hA.1 B hAx).1 p).2.2.2
    exact_mod_cast (by omega : 0 < nm p)
  rw [part, if_pos ⟨h0, h1⟩]

lemma cpow_len {B : Places} (μ : B.P →₀ ℕ) (hμ : 1 ≤ len μ) (w : ℂ) :
    ((len μ : ℕ) : ℂ) ^ (-w) = exp (-((Real.log (len μ) : ℝ) : ℂ) * w) := by
  have hne : ((len μ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : len μ ≠ 0)
  rw [Complex.cpow_def_of_ne_zero hne]
  have hl : Complex.log ((len μ : ℕ) : ℂ) = ((Real.log (len μ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg _)]
  rw [hl]
  congr 1
  ring

lemma hasSum_exp_truncatedPhiExponent (hT : MeanValueTheory.BasicEstimatesConjunction) {B : Base} (c : Consts) (W : TowerWithFamilies B) (hAx : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam) (e₂ s : ℝ)
    (z : W.Pt i) (w : ℂ) :
    HasSum (fun μ : B.P →₀ ℕ => cv W c i e₂ s z μ * exp (-((Real.log (len μ) : ℝ) : ℂ) * w))
        (exp (WeightExpansionGrouping.TruncatedPhiExponent W c i e₂ s z w)) ∧
      Summable (fun μ : B.P →₀ ℕ => ‖cv W c i e₂ s z μ * exp (-((Real.log (len μ) : ℝ) : ℂ) * w)‖) := by
  have hM := hT.1.1 B.toPlaces hAx
  have hfin : (Function.support (part 0 s (sh W.φ w))).Finite := by
    refine ((hM.2.1 s).1).subset fun p hp => ?_
    show (nm p : ℝ) ≤ s
    by_contra hc
    apply hp
    simp only [part]
    rw [if_neg (fun h => hc h.2)]
  have hE := hT.2.1 B.toPlaces hAx (WeightExpansionGrouping.ell W c i e₂ z) (part 0 s (sh W.φ w)) hfin
  have hsh : part 0 s (sh W.φ w) = sh (part 0 s W.φ) w := by
    funext p
    simp only [part, sh]
    split_ifs <;> simp
  have hterm : ∀ μ : B.P →₀ ℕ, mono (part 0 s (sh W.φ w)) μ * MvPowerSeries.coeff μ (QuadraticExpSeries (WeightExpansionGrouping.ell W c i e₂ z)) =
      cv W c i e₂ s z μ * exp (-((Real.log (len μ) : ℝ) : ℂ) * w) := by
    intro μ
    rw [hsh, hM.2.2.2.2.1 μ (part 0 s W.φ) w, cpow_len μ ((hM.2.2.2.1 μ 0).2.1) w]
    unfold cv
    ring
  simp only [hterm] at hE
  exact hE

lemma act_fin (hT : MeanValueTheory.BasicEstimatesConjunction) {B : Base} (c : Consts) (W : TowerWithFamilies B) (hAx : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam) (e₂ s : ℝ)
    (z : W.Pt i) (ζ : ℝ → ℂ) (ρ : ℝ) (u : ℂ) (Fμ : Finset (B.P →₀ ℕ))
    (hF : ∀ μ : B.P →₀ ℕ, ζ (Real.log (len μ) + ρ) ≠ 0 → μ ∈ Fμ) (hs : ∀ μ ∈ Fμ, (len μ : ℝ) ≤ s) :
    A9.act W i (fun ν => ζ (ν + ρ)) (V0 W c i e₂) u z =
      ∑ μ ∈ Fμ, ζ (Real.log (len μ) + ρ) * (cv W c i e₂ s z μ * exp (-((Real.log (len μ) : ℝ) : ℂ) * u)) := by
  have hM := hT.1.1 B.toPlaces hAx
  unfold A9.act
  rw [finsum_eq_sum_of_support_subset _ (s := Fμ) ?_, Finset.sum_apply]
  · refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [Pi.smul_apply, smul_eq_mul, V0, (hT.1.2.1 B.toPlaces ℂ).2.2.2.2 (W.Pt i) _ μ z, hM.2.2.2.2.1,
      cpow_len μ ((hM.2.2.2.1 μ 0).2.1) u, cv, mono_part hT.1 hAx W.φ s μ (hs μ hμ)]
    have hl : WeightExpansionGrouping.ell W c i e₂ z = fun p => W.x i p z.2 - β W c i e₂ p z := rfl
    rw [hl]
    ring
  · intro μ hμ
    apply hF
    intro h0
    apply hμ
    simp [h0]

lemma norm_term {B : Base} (W : TowerWithFamilies B) (i : W.Fam) {h : ℕ} (ρ a : ℝ) (m : Fin h → ℝ) (u : ℂ) (t : A9.LineParameters h) :
    ‖exp (-((ρ : ℂ) * (u + A9.lυ W i u t)) - ∑ k, (m k : ℂ) * A9.lz W i t k - (a : ℂ) * A9.lα W i t)‖ =
      Real.exp (-(ρ * W.ι i) - ∑ k, m k * (2 * W.ι i) - a * W.ι i) := by
  rw [Complex.norm_exp]
  congr 1
  simp [A9.lυ, A9.lz, A9.lα, Complex.re_sum]

lemma weight_eq_Wt_mul_exp_truncatedPhiExponent {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form)
    (j : ℤ) (e₂ e₄ s : ℝ) (z : W.Pt i) (u : ℂ) (t : A9.LineParameters h) :
    WeightExpansionGrouping.WeightTimesExponential W c i vdm ψ j e₂ e₄ s z u t =
      WeightExpansionGrouping.RemainingWeight₂ W c i vdm ψ j e₂ e₄ s z u t * exp (WeightExpansionGrouping.TruncatedPhiExponent W c i e₂ s z (u + A9.lυ W i u t)) := by
  unfold WeightExpansionGrouping.WeightTimesExponential WeightExpansionGrouping.RemainingWeight₂ WeightExpansionGrouping.TruncatedThetaExponential
  rw [mul_assoc _ (exp _), ← Complex.exp_add, sub_add_cancel]

lemma key4 (c1 c2 A B' C D : ℂ) (h : A + B' = C + D) : c1 * exp A * (c2 * exp B') = c1 * c2 * exp C * exp D := by
  rw [mul_assoc (c1 * c2), ← Complex.exp_add, ← h, Complex.exp_add]
  ring

lemma rep_point (hT : MeanValueTheory.BasicEstimatesConjunction) {B : Base} {c : Consts} {W : TowerWithFamilies B} (hAx : W.Ax c) (i : W.Fam) (vdm : Bool) {h : ℕ}
    (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ) (e₂ e₄ : ℝ) (z : W.Pt i) (S : Finset ℝ) (R : ℝ → ℂ)
    (hwin : ∀ ρ ∈ S, -(2 * aa B + 5 / 2) * A9.lX W i ≤ ρ ∧ ρ ≤ -(aa B + 1 / 2) * A9.lX W i)
    (s : ℝ) (hs1 : 1 ≤ s) (u : ℂ) {N : Type} [Countable N] (cr : N → ℂ) (ρ a : N → ℝ) (m : N → Fin h → ℝ)
    (hsum : Summable (fun n => ‖cr n‖ * Real.exp (-(ρ n * W.ι i) - ∑ k, m n k * (2 * W.ι i) - a n * W.ι i)))
    (hid : ∀ (u : ℂ) (t : A9.LineParameters h), WeightExpansionGrouping.RemainingWeight₂ W c i vdm ψ j e₂ e₄ s z u t =
      ∑' n, cr n * exp (-((ρ n : ℂ) * (u + A9.lυ W i u t)) - ∑ k, (m n k : ℂ) * A9.lz W i t k - (a n : ℂ) * A9.lα W i t))
    (Sv : Finset N) (hSv : ∀ n, (∏ k, η k (m n k)) * (η₀ (a n) : ℂ) ≠ 0 → n ∈ Sv) (hSvS : ∀ n ∈ Sv, ρ n ∈ S)
    (hR : ∀ ρ₀ ∈ S, R ρ₀ = ∑ n ∈ Sv with ρ n = ρ₀, cr n * (∏ k, η k (m n k)) * (η₀ (a n) : ℂ)) :
    ∃ (N' : Type) (_ : Countable N') (cf : N' → ℂ) (ν a' : N' → ℝ) (m' : N' → Fin h → ℝ),
      Summable (fun n => ‖cf n‖ * Real.exp (-(ν n * (W.ι i - u.re)) - ∑ k, m' n k * (2 * W.ι i) - a' n * W.ι i)) ∧
      (∀ t : A9.LineParameters h, WeightExpansionGrouping.WeightTimesExponential W c i vdm ψ j e₂ e₄ s z u t =
        ∑' n, cf n * exp (-((ν n : ℂ) * A9.lυ W i u t) - ∑ k, (m' n k : ℂ) * A9.lz W i t k - (a' n : ℂ) * A9.lα W i t)) ∧
      ∀ ζ : ℝ → ℂ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → (∀ ν, Real.log s - A₁ B * A9.lX W i < ν → ζ ν = 0) →
        ∑' n, cf n * ζ (ν n) * (∏ k, η k (m' n k)) * (η₀ (a' n) : ℂ) =
          ∑ ρ ∈ S, R ρ * exp (-(ρ * u)) * A9.act W i (fun ν => ζ (ν + ρ)) (V0 W c i e₂) u z := by
  have hM := hT.1.1 B.toPlaces hAx.pl
  have := countP hT.1 hAx.pl
  refine ⟨N × (B.P →₀ ℕ), inferInstance,
    fun x => cr x.1 * cv W c i e₂ s z x.2 * exp (-(((ρ x.1 + Real.log (len x.2) : ℝ) : ℂ)) * u),
    fun x => ρ x.1 + Real.log (len x.2), fun x => a x.1, fun x => m x.1, ?_, ?_, ?_⟩
  · have hV := (hasSum_exp_truncatedPhiExponent hT c W hAx.pl i e₂ s z (W.ι i)).2
    refine (Summable.mul_of_nonneg hsum hV (fun n => by positivity) (fun μ => norm_nonneg _)).congr fun x => ?_
    simp only [norm_mul, Complex.norm_exp]
    have e : ∀ (p q A B' C D : ℝ), A + B' = C + D → p * Real.exp A * (q * Real.exp B') = p * q * Real.exp C * Real.exp D := by
      intro p q A B' C D h; rw [mul_assoc (p * q), ← Real.exp_add, ← h, Real.exp_add]; ring
    apply e
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, zero_mul,
      mul_zero, sub_zero, neg_zero]
    ring
  · intro t
    have hn1 : Summable fun n => ‖cr n * exp (-((ρ n : ℂ) * (u + A9.lυ W i u t)) - ∑ k, (m n k : ℂ) * A9.lz W i t k -
        (a n : ℂ) * A9.lα W i t)‖ := by
      refine hsum.congr fun n => ?_
      rw [norm_mul, norm_term]
    have hV := hasSum_exp_truncatedPhiExponent hT c W hAx.pl i e₂ s z (u + A9.lυ W i u t)
    rw [weight_eq_Wt_mul_exp_truncatedPhiExponent, hid u t, ← hV.1.tsum_eq, tsum_mul_tsum_of_summable_norm hn1 hV.2]
    refine tsum_congr fun x => ?_
    apply key4
    push_cast
    ring
  · intro ζ hζ hζc hζs
    have hX1 : 1 ≤ W.X i := one_le_pow₀ (by linarith [hAx.T1 i])
    have hlX : 0 ≤ A9.lX W i := Real.log_nonneg hX1
    have hA1 : (2 * (aa B : ℝ) + 5 / 2) ≤ A₁ B := by
      simp only [A₁]; push_cast; linarith [(Nat.cast_nonneg (aa B) : (0:ℝ) ≤ aa B)]
    set Fμ := ((hM.2.1 s).2).toFinset with hFμ
    have hFs : ∀ μ ∈ Fμ, (len μ : ℝ) ≤ s := fun μ hμ => by
      rw [hFμ, Set.Finite.mem_toFinset] at hμ; exact hμ
    have hlen : ∀ (r : ℝ) (μ : B.P →₀ ℕ), r ∈ S → ζ (Real.log (len μ) + r) ≠ 0 → μ ∈ Fμ := by
      intro r μ hr hz
      rw [hFμ, Set.Finite.mem_toFinset]
      show (len μ : ℝ) ≤ s
      have h1 : Real.log (len μ) + r ≤ Real.log s - A₁ B * A9.lX W i := by
        by_contra hc; exact hz (hζs _ (lt_of_not_ge hc))
      have h2 := (hwin r hr).1
      have hlenpos : (0 : ℝ) < len μ := by
        have := (hM.2.2.2.1 μ 0).2.1
        exact_mod_cast (by omega : 0 < len μ)
      have h3 : Real.log (len μ) ≤ Real.log s := by nlinarith [mul_nonneg (sub_nonneg.2 hA1) hlX]
      exact (Real.log_le_log_iff hlenpos (by linarith)).1 h3
    have hsupp : ∀ x ∉ Sv ×ˢ Fμ, cr x.1 * cv W c i e₂ s z x.2 * exp (-(((ρ x.1 + Real.log (len x.2) : ℝ) : ℂ)) * u) *
        ζ (ρ x.1 + Real.log (len x.2)) * (∏ k, η k (m x.1 k)) * (η₀ (a x.1) : ℂ) = 0 := by
      intro x hx
      by_contra hne
      apply hx
      rw [Finset.mem_product]
      have hη : (∏ k, η k (m x.1 k)) * (η₀ (a x.1) : ℂ) ≠ 0 := by
        intro h0; apply hne; rw [mul_assoc, h0, mul_zero]
      have h1 := hSv _ hη
      refine ⟨h1, hlen _ _ (hSvS _ h1) ?_⟩
      intro h0; apply hne; rw [add_comm] at h0; rw [h0]; ring
    rw [tsum_eq_sum hsupp, Finset.sum_product]
    have hRHS : ∀ ρ₀ ∈ S, R ρ₀ * exp (-(ρ₀ * u)) * A9.act W i (fun ν => ζ (ν + ρ₀)) (V0 W c i e₂) u z =
        ∑ n ∈ Sv with ρ n = ρ₀, cr n * (∏ k, η k (m n k)) * (η₀ (a n) : ℂ) * exp (-((ρ n : ℂ) * u)) *
          ∑ μ ∈ Fμ, ζ (Real.log (len μ) + ρ n) * (cv W c i e₂ s z μ * exp (-((Real.log (len μ) : ℝ) : ℂ) * u)) := by
      intro ρ₀ hρ₀
      rw [hR ρ₀ hρ₀, act_fin hT c W hAx.pl i e₂ s z ζ ρ₀ u Fμ (fun μ => hlen ρ₀ μ hρ₀) hFs, Finset.sum_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.1 hn).2]
    rw [Finset.sum_congr rfl hRHS, Finset.sum_fiberwise_of_maps_to hSvS]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hexp : exp (-(((ρ n + Real.log (len μ) : ℝ) : ℂ)) * u) =
        exp (-((ρ n : ℂ) * u)) * exp (-((Real.log (len μ) : ℝ) : ℂ) * u) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp, add_comm (ρ n)]
    ring

theorem rep_of_restRep (hRR : WeightExpansionGrouping.RestRepN) : WeightExpansionGrouping.WeightExpansionReduction := by
  intro hT
  have hRRT := hRR hT
  unfold WeightExpansionGrouping.RestRep A9.Order at hRRT
  unfold WeightExpansionGrouping.Rep A9.Order
  intro B c Y p hA hY hCl
  obtain ⟨f₂, hf₂⟩ := hRRT B c Y p hA hY hCl
  refine ⟨f₂, fun e₂ he₂ => ?_⟩
  obtain ⟨f₃, hf₃⟩ := hf₂ e₂ he₂
  refine ⟨f₃, fun e₃ he₃ => ?_⟩
  obtain ⟨f₄, hf₄⟩ := hf₃ e₃ he₃
  refine ⟨f₄, fun e₄ he₄ => ?_⟩
  obtain ⟨r, N₀, hr⟩ := hf₄ e₄ he₄
  refine ⟨r, N₀, fun W hN hAx => ?_⟩
  obtain ⟨C', K, T₀, hK, hW⟩ := hr W hN hAx
  refine ⟨C', K, T₀, hK, fun i hTi vdm ψ η j hAdm z => ?_⟩
  obtain ⟨S, R, hwin, hbd, s₀, hs⟩ := hW i hTi vdm ψ η j hAdm z
  refine ⟨S, R, hwin, hbd, max s₀ 1, fun s hs0 u hu => ?_⟩
  obtain ⟨N, hN, cr, ρ, a, m, hsum, hid, Sv, hSv, hSvS, hR⟩ := hs s (le_of_max_le_left hs0)
  exact rep_point hT hAx i vdm ψ η j e₂ e₄ z S R hwin s (le_of_max_le_right hs0) u cr ρ a m hsum hid Sv hSv hSvS hR
end ArtinGaloisProofs.WeightFactorizationAssembly
