import Gln.ArtinConjecture.GaloisFields.Statements.FamilySystems.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergConvexity.ThreeLines
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergConvexity.EulerProductBound
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_ht
open ArtinGalois ArtinGalois.Aut ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Par
open LocalCorrespondence (lf WD)
variable {F : Type} [Field F] [NumberField F]

theorem cond_one_le (f : RamanujanSelberg.Form F) : 1 ≤ AutomorphicAnalyticInputs.cond f := by
  unfold AutomorphicAnalyticInputs.cond
  refine one_le_mul_of_one_le_of_one_le ?_ (Finset.one_le_prod₀ fun τ _ => ?_)
  · refine finprod_induction (fun y : ℝ => 1 ≤ y) le_rfl (fun a b => one_le_mul_of_one_le_of_one_le) fun v => ?_
    refine one_le_pow₀ ?_
    exact Nat.one_le_cast.2 (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  · have key : ∀ m : Multiset ℂ, 1 ≤ (m.map fun z => 1 + ‖z‖).prod := fun m => by
      induction m using Multiset.induction_on with
      | empty => simp
      | cons z m ih =>
        rw [Multiset.map_cons, Multiset.prod_cons]
        exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg z)) ih
    exact key _

theorem exists_frobs (hT : Tree) : ∃ Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W, IsGeometricFrobeniusFamily Φ := by
  choose Φ hΦ using fun v : RamanujanSelberg.Pl F => (hT.llc.2.1.1 (lf v)).2.2
  exact ⟨Φ, hΦ⟩

theorem fin_unique {η : Fam F} {p p' E E' : ℂ → ℂ} (hΦ : ∃ Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W, IsGeometricFrobeniusFamily Φ)
    (hE : IsFin η p E) (hE' : IsFin η p' E') (hp : Differentiable ℂ p) (hp' : Differentiable ℂ p') (s : ℂ) :
    E s * p' s = E' s * p s := by
  obtain ⟨Φ, hΦ⟩ := hΦ
  have h := AnalyticOnNhd.eq_of_eventuallyEq (f := fun s => E s * p' s) (g := fun s => E' s * p s) (z₀ := 2)
    (fun z _ => (hE.1.mul hp').analyticAt z) (fun z _ => (hE'.1.mul hp).analyticAt z)
    (by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)]
        with z hz
      obtain ⟨y, hy, e⟩ := hE.2 Φ hΦ z hz
      obtain ⟨y', hy', e'⟩ := hE'.2 Φ hΦ z hz
      rw [e, e', hy.unique hy']
      ring)
  exact congrFun h s

theorem tw_zero (f g : RamanujanSelberg.Form F) : Tw f g 0 ↔ Pair.Near f g := by
  unfold Tw Pair.Near Pair.EqAtAlmostAllPlaces
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.cpow_zero, mul_one]
  exact ⟨fun h => h.mono fun v hv m hm => (hv m hm).symm, fun h => h.mono fun v hv m hm => (hv m hm).symm⟩

theorem nonzero (hT : Tree) {a ε r} (hr : LocalCorrespondence.IsLocalLanglandsData a ε r) {f g : RamanujanSelberg.Form F} {η : Fam F} {E : ℂ → ℂ}
    (hf : Sph f.φ) (hg : Sph g.φ) (hη : IsRankinSelbergFamily r f g η) (hE : IsFin η (fun s => (s - 1) ^ δ f g) E)
    (s : ℂ) (hs : 1 ≤ s.re) : E s ≠ 0 := by
  have hΦ := exists_frobs (F := F) hT
  have hR := hT.rankinSelbergFinitePart₂ a ε r hr F f g η hf hg hη
  have hp : Differentiable ℂ fun s : ℂ => (s - 1) ^ δ f g := by fun_prop
  by_cases h : ∃ t, Tw f g t
  · obtain ⟨t, ht⟩ := h
    obtain ⟨E₁, h1, -, h3⟩ := hR.2 t ht
    have hu := fin_unique hΦ hE h1 hp (by fun_prop)
    have hδ : t = 0 ∧ δ f g = 1 := by
      have h4 := hu (1 + t * I)
      simp only [add_sub_cancel_left, sub_self, mul_zero] at h4
      have h5 : ((t : ℂ) * I) ^ δ f g = 0 := (mul_eq_zero.1 h4.symm).resolve_left (h3 _ (by simp))
      by_cases hd : ArtinGalois.Pair.Near f g
      · simp only [δ, if_pos hd, pow_one, mul_eq_zero, I_ne_zero, or_false, Complex.ofReal_eq_zero] at h5
        exact ⟨h5, if_pos hd⟩
      · simp [δ, if_neg hd] at h5
    obtain ⟨rfl, hd⟩ := hδ
    have e : E = E₁ := by
      refine Continuous.ext_on (dense_compl_singleton (1 : ℂ)) hE.1.continuous h1.1.continuous fun z hz => ?_
      have h4 := hu z
      simp only [hd, pow_one, Complex.ofReal_zero, zero_mul, sub_zero] at h4
      exact mul_right_cancel₀ (sub_ne_zero.2 hz) h4
    rw [e]
    exact h3 s hs
  · push Not at h
    obtain ⟨E₁, h1, -, h3⟩ := hR.1 h
    have hd : δ f g = 0 := if_neg fun hN => h 0 ((tw_zero f g).2 hN)
    have e := fin_unique hΦ hE h1 hp (differentiable_const 1) s
    simp only [hd, pow_zero, Pi.one_apply, mul_one] at e
    rw [e]
    exact h3 s hs

theorem rankinSelberg_gd_and_rank_le (hT : Tree) {a ε r} (hr : LocalCorrespondence.IsLocalLanglandsData a ε r) [IsCMField F] {R : ℕ} {f g : RamanujanSelberg.Form F} {η : Fam F}
    (hf : Sph f.φ) (hg : Sph g.φ) (hfR : f.n ≤ R) (hgR : g.n ≤ R) (hη : IsRankinSelbergFamily r f g η) :
    (∀ v (Φ : (lf v).W), LocalCorrespondence.LF.deg Φ = -1 → Gd Φ (1 - 2 / ((R : ℝ) ^ 2 + 1)) (η.fin v)) ∧
      ((Nonempty (RamanujanSelberg.Pl F)) → η.n ≤ R * R) := by
  obtain ⟨φ, ψ, ψ', hφ, hψ, ⟨hn, hd, -⟩, ht⟩ := hη
  have hfn : f.n = φ.n := hφ.choose
  have hgn : g.n = ψ.n := hψ.choose
  have mono : ∀ k : ℕ, k ≤ R → (1 / 2 - 1 / ((k : ℝ) ^ 2 + 1) : ℝ) ≤ 1 / 2 - 1 / ((R : ℝ) ^ 2 + 1) := fun k hk => by
    have : (k : ℝ) ≤ R := by exact_mod_cast hk
    gcongr
  constructor
  · intro v Φ hΦ
    have one : ∀ (h : RamanujanSelberg.Form F) (χ : Fam F), Sph h.φ → OfForm r h χ → h.n ≤ R →
        Gd Φ (1 / 2 - 1 / ((R : ℝ) ^ 2 + 1)) (χ.fin v) := fun h χ hh hχ hR => by
      obtain ⟨k, d, V, t, h1, h2⟩ := (hT.ms a ε r hr F h χ hh hχ).1 v
      exact weightBound_sum₂ h2 hΦ (fun i => weightBound_zero_of_ess (h1 i).1 hΦ) fun i => (h1 i).2.trans (mono _ hR)
    have g2 := one g ψ hg hψ hgR
    have e : Gd Φ (1 / 2 - 1 / ((R : ℝ) ^ 2 + 1)) (ψ'.fin v) := by
      obtain ⟨n', fin', re', co'⟩ := ψ
      simp only at hn
      subst hn
      exact weightBound_dual (hd v) g2
    exact weightBound_mono₂ (le_of_eq (by ring)) (gd_add_of_isTen (ht.1 v) (one f φ hf hφ hfR) e)
  · rintro ⟨v⟩
    rw [(ht.1 v).1, ← hn, ← hgn, ← hfn]
    exact Nat.mul_le_mul hfR hgR

end ArtinGaloisProofs.a12_ht

open ArtinGalois ArtinGalois.Aut ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Par ArtinGaloisProofs.a12_ht in
theorem ArtinGalois.BaseChangeLemmaOfInputs.lFunctionBoundOfConvexity_holds : ArtinGalois.BaseChangeLemmaOfInputs.HTReduction := by
  intro hT hL a ε r hr F _ _ _ R
  obtain ⟨C₀, hC₀⟩ := hL a ε r hr F R
  obtain ⟨c₀, hc₀⟩ := hC₀ 1 le_rfl
  have hθ : 1 - 2 / ((R : ℝ) ^ 2 + 1) < 1 := sub_lt_self _ (by positivity)
  obtain ⟨M, hM, hMb⟩ := euler (F := F) hθ (R * R)
  obtain ⟨Φ, hΦ⟩ := exists_frobs (F := F) hT
  refine ⟨max C₀ 0, fun e he => ?_⟩
  obtain ⟨K, hK, hcore⟩ := core (max C₀ 0) (max c₀ 1 * 3 ^ max C₀ 0) (3 * M) (le_max_right _ _)
    (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (Real.one_le_rpow (by norm_num) (le_max_right _ _)))
    (by linarith) he
  refine ⟨3 * K, fun f g η E hf hg hfR hgR hη hE s hs => ?_⟩
  have hδ : δ f g = 0 ∨ δ f g = 1 := by unfold δ; split <;> simp
  have hc1 : 1 ≤ AutomorphicAnalyticInputs.cond f * AutomorphicAnalyticInputs.cond g := one_le_mul_of_one_le_of_one_le (cond_one_le f) (cond_one_le g)
  obtain ⟨hGd, hdim⟩ := rankinSelberg_gd_and_rank_le hT hr hf.1 hg.1 hfR hgR hη
  have hne : ∀ z : ℂ, -1 < z.re → z + 1 ≠ 0 := fun z hz h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have h1 : ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖(z + 1) ^ δ f g‖ := fun z hz => by
    rw [norm_pow]
    refine one_le_pow₀ ?_
    have := Complex.re_le_norm (z + 1)
    simp at this
    linarith
  let G : ℂ → ℂ := fun z => E z / (z + 1) ^ δ f g
  have hGd' : DifferentiableOn ℂ G {z | -1 < z.re} :=
    hE.1.differentiableOn.div (by fun_prop) fun z hz => pow_ne_zero _ (hne z hz)
  have hG0 : ∀ z : ℂ, 1 < z.re → G z ≠ 0 := fun z hz =>
    div_ne_zero (nonzero hT hr hf.1 hg.1 hη hE z hz.le) (pow_ne_zero _ (hne z (by linarith)))
  have hG1 : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 2 →
      ‖G z‖ ≤ max c₀ 1 * 3 ^ max C₀ 0 * (AutomorphicAnalyticInputs.cond f * AutomorphicAnalyticInputs.cond g * (1 + |z.im|)) ^ max C₀ 0 := fun z h0 h2 => by
    rw [norm_div]
    refine (div_le_self (norm_nonneg _) (h1 z h0)).trans ?_
    refine (hc₀ f g η E hf hg hfR hgR hη hE z (by linarith) h2).trans ?_
    rw [mul_one, mul_assoc (max c₀ 1), ← Real.mul_rpow (by norm_num) (by positivity)]
    have hB : 1 ≤ AutomorphicAnalyticInputs.cond f * AutomorphicAnalyticInputs.cond g * (2 + ‖z - 1‖) :=
      one_le_mul_of_one_le_of_one_le hc1 (by linarith [norm_nonneg (z - 1)])
    refine mul_le_mul (le_max_left _ _) ((Real.rpow_le_rpow_of_exponent_le hB (le_max_left C₀ 0)).trans ?_)
      (Real.rpow_nonneg (by linarith) _) (by positivity)
    refine Real.rpow_le_rpow (by linarith) ?_ (le_max_right _ _)
    have := Complex.norm_le_abs_re_add_abs_im (z - 1)
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at this
    have h3 : |z.re - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h8 : 2 + ‖z - 1‖ ≤ 3 * (1 + |z.im|) := by linarith [abs_nonneg z.im]
    refine (mul_le_mul_of_nonneg_left h8 (by linarith)).trans (le_of_eq ?_)
    ring
  have hG2 : ∀ z : ℂ, 2 ≤ z.re → ‖G z‖ ≤ 3 * M ∧ (3 * M)⁻¹ ≤ ‖G z‖ := fun z hz => by
    obtain ⟨y, hy, hEy⟩ := hE.2 Φ hΦ z (by linarith)
    obtain ⟨b1, b2⟩ : ‖y‖ ≤ M ∧ M⁻¹ ≤ ‖y‖ := by
      rcases isEmpty_or_nonempty (RamanujanSelberg.Pl F) with hem | hnon
      · rw [hy.unique (hasProd_empty)]
        simpa using ⟨hM, inv_le_one_of_one_le₀ hM⟩
      · exact hMb η Φ (hdim hnon) (fun v => hGd v (Φ v) (hΦ v)) z y hz hy
    have hGe : ‖G z‖ = (‖z - 1‖ / ‖z + 1‖) ^ δ f g * ‖y‖ := by
      simp only [G, hEy, norm_div, norm_mul, norm_pow, div_pow]
      ring
    have hpos : 0 < ‖z + 1‖ := norm_pos_iff.2 (hne z (by linarith))
    have h4 : 1 / 3 ≤ ‖z - 1‖ / ‖z + 1‖ ∧ ‖z - 1‖ / ‖z + 1‖ ≤ 1 := by
      rw [le_div_iff₀ hpos, div_le_one hpos]
      have hle := Complex.re_le_norm (z - 1)
      simp at hle
      constructor
      · have : ‖z + 1‖ ≤ ‖z - 1‖ + 2 := by
          have := norm_add_le (z - 1) 2
          rw [show z - 1 + 2 = z + 1 by ring] at this
          simpa using this
        linarith
      · rw [Complex.norm_def, Complex.norm_def]
        refine Real.sqrt_le_sqrt ?_
        simp only [Complex.normSq_apply, sub_re, add_re, one_re, sub_im, add_im, one_im, sub_zero, add_zero]
        nlinarith
    have hy0 : 0 < ‖y‖ := (inv_pos.2 (by linarith : (0 : ℝ) < M)).trans_le b2
    have hi : (3 * M)⁻¹ = 1 / 3 * M⁻¹ := by rw [mul_inv]; ring
    rw [hGe, hi]
    rcases hδ with hd | hd <;> rw [hd]
    · rw [pow_zero, one_mul]
      exact ⟨by linarith, by linarith [inv_nonneg.2 (by linarith : (0 : ℝ) ≤ M)]⟩
    · rw [pow_one]
      exact ⟨(mul_le_mul h4.2 b1 hy0.le zero_le_one).trans (by linarith),
        mul_le_mul h4.1 b2 (inv_nonneg.2 (by linarith)) (by positivity)⟩
  have hG := hcore G _ hc1 hGd' hG0 hG1 hG2 s hs
  have hEG : ‖E s‖ = ‖G s‖ * ‖s + 1‖ ^ δ f g := by
    have := hne s (by linarith)
    simp only [G, norm_div, norm_pow]
    field_simp
  have h5 : ‖s + 1‖ ^ δ f g ≤ 3 * ‖s‖ ^ δ f g := by
    have := Complex.re_le_norm s
    have h6 := norm_add_le s 1
    rw [norm_one] at h6
    rcases hδ with hd | hd <;> rw [hd]
    · norm_num
    · rw [pow_one, pow_one]
      linarith
  have h7 : |s.im| ≤ ‖s - 1‖ := by simpa using Complex.abs_im_le_norm (s - 1)
  have hex : 0 ≤ max C₀ 0 * max (1 - s.re) 0 + e := by positivity
  rw [hEG]
  calc ‖G s‖ * ‖s + 1‖ ^ δ f g
      ≤ K * (AutomorphicAnalyticInputs.cond f * AutomorphicAnalyticInputs.cond g * (1 + ‖s - 1‖)) ^ (max C₀ 0 * max (1 - s.re) 0 + e) * (3 * ‖s‖ ^ δ f g) := by
        refine mul_le_mul (hG.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ hex) (by linarith))) h5
          (by positivity) (by positivity)
        · positivity
        · exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = _ := by ring
