import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.DenominatorFactorBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.A6
variable {B : Base}

lemma mono_mul (f f' : B.P → ℂ) (μ : B.P →₀ ℕ) :
    mono (fun p => f p * f' p) μ = mono f μ * mono f' μ := by
  simp [mono, Finsupp.prod, mul_pow, Finset.prod_mul_distrib]

lemma mono_norm (f : B.P → ℂ) (μ : B.P →₀ ℕ) : ‖mono f μ‖ = μ.prod fun p k => ‖f p‖ ^ k := by
  simp [mono, Finsupp.prod, norm_prod, norm_pow]

lemma mono_zero {μ : B.P →₀ ℕ} (h : μ ≠ 0) : mono (fun _ => (0 : ℂ)) μ = 0 := by
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 h
  exact Finset.prod_eq_zero hp (zero_pow (Finsupp.mem_support_iff.1 hp))

lemma fact_pos (μ : B.P →₀ ℕ) : 0 < fact μ := Finset.prod_pos fun _ _ => Nat.factorial_pos _

lemma sum_antidiagonal_mono_div_fact (hx : MeanValueSeriesProperties.FormalExponentialProperties) (f f' : B.P → ℂ) (m : B.P →₀ ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, mono f x.1 / (fact x.1 : ℂ) * (mono f' x.2 / (fact x.2 : ℂ)) =
      mono (f + f') m / (fact m : ℂ) := by
  obtain ⟨hadd, -, -, hlin, -⟩ := hx B.toPlaces ℂ
  have e : ∀ (l : B.P → ℂ) μ, MvPowerSeries.coeff μ (powerSeriesExp (lin l)) = mono l μ / (fact μ : ℂ) := by
    intro l μ; rw [hlin, smul_eq_mul, div_eq_inv_mul]; rfl
  have h0 : ∀ l : B.P → ℂ, MvPowerSeries.coeff 0 (lin l) = 0 := by
    intro l; show lin l 0 = 0; simp [lin]
  have hl : lin (f + f') = lin f + lin f' := by
    funext μ
    show lin (f + f') μ = lin f μ + lin f' μ
    simp only [lin, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  rw [← e, hl, hadd _ _ (h0 f) (h0 f'), MvPowerSeries.coeff_mul]
  simp only [e]

lemma bar_inj (hm : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) : Function.Injective (bar : B.P → B.P) :=
  Function.LeftInverse.injective (g := bar) fun p => ((hm B.toPlaces hB).1 p).1

def mapDomainBar (μ : B.P →₀ ℕ) : B.P →₀ ℕ := μ.mapDomain bar

lemma bmap_bmap_eq_self (hm : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (μ : B.P →₀ ℕ) : mapDomainBar (mapDomainBar μ) = μ := by
  rw [mapDomainBar, mapDomainBar, ← Finsupp.mapDomain_comp,
    show (bar ∘ bar : B.P → B.P) = id from funext fun p => ((hm B.toPlaces hB).1 p).1, Finsupp.mapDomain_id]

lemma mono_bmap_eq_mono_comp_bar (hm : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (f : B.P → ℂ) (μ : B.P →₀ ℕ) :
    mono f (mapDomainBar μ) = mono (fun p => f (bar p)) μ :=
  Finsupp.prod_mapDomain_index_inj (bar_inj hm hB)

lemma fact_bmap_eq (hm : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (μ : B.P →₀ ℕ) : fact (mapDomainBar μ) = fact μ :=
  Finsupp.prod_mapDomain_index_inj (bar_inj hm hB)

lemma len_bmap_eq (hm : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (μ : B.P →₀ ℕ) : len (mapDomainBar μ) = len μ := by
  unfold len mapDomainBar
  rw [Finsupp.prod_mapDomain_index_inj (bar_inj hm hB)]
  exact Finsupp.prod_congr fun p _ => by rw [((hm B.toPlaces hB).1 p).2.1]

lemma placeNorm_le_length (hm : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) {μ : B.P →₀ ℕ} {p : B.P} (h : p ∈ μ.support) :
    nm p ≤ len μ := by
  have h2 : ∀ q : B.P, 1 ≤ nm q := fun q => le_trans (by norm_num) ((hm B.toPlaces hB).1 q).2.2.2
  calc nm p ≤ nm p ^ μ p := Nat.le_self_pow (Finsupp.mem_support_iff.1 h) _
    _ ≤ len μ := Finset.single_le_prod' (f := fun q => nm q ^ μ q) (fun q _ => Nat.one_le_pow _ _ (h2 q)) h

def cE (Y : ℝ) (μ : B.P →₀ ℕ) : ℝ := η₀ (Real.log (len μ / Y))

lemma cE_nonneg_and_le_one (Y : ℝ) (μ : B.P →₀ ℕ) : 0 ≤ cE Y μ ∧ cE Y μ ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma cE_eq_one_of_len_le {Y : ℝ} (hY : 0 < Y) {μ : B.P →₀ ℕ} (h : (len μ : ℝ) ≤ Y) : cE Y μ = 1 := by
  have : Real.log (len μ / Y) ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one hY).2 h)
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma len_le_of_cE_ne_zero {Y : ℝ} (hY : 0 < Y) {μ : B.P →₀ ℕ} (h : cE Y μ ≠ 0) : (len μ : ℝ) ≤ 3 * Y := by
  by_contra hc
  push Not at hc
  apply h
  have h3 : 3 ≤ (len μ : ℝ) / Y := by rw [le_div_iff₀ hY]; linarith
  have : 1 ≤ Real.log (len μ / Y) :=
    (Real.le_log_iff_exp_le (by linarith)).2 (le_trans Real.exp_one_lt_three.le h3)
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cutE_eq_sum (l : B.P → ℂ) {Y : ℝ} (hY : 0 < Y) (S : Finset (B.P →₀ ℕ))
    (hS : ∀ μ, (len μ : ℝ) ≤ 3 * Y → μ ∈ S) :
    lengthTruncatedExponential l Y = ∑ μ ∈ S, (cE Y μ : ℂ) * mono l μ / (fact μ : ℂ) := by
  refine finsum_eq_sum_of_support_subset _ fun μ hμ => hS μ (len_le_of_cE_ne_zero hY ?_)
  intro h0
  apply hμ
  have : η₀ (Real.log (len μ / Y)) = 0 := h0
  simp [this]

lemma ev_eq (g : (B.P →₀ ℕ) →₀ ℂ) (a : B.P → ℂ) :
    ev g a =
      Finsupp.linearCombination ℂ (fun μ => mono a μ / (Real.sqrt (fact μ) : ℂ)) g := by
  rw [Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun μ _ => by simp [smul_eq_mul, mul_div_assoc]

end ArtinGaloisProofs.DenominatorFactorBound
