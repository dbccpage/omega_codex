import Gln.ArtinConjecture.GaloisFields.LFunctions.Insertion.Statement
import Gln.ArtinConjecture.GaloisFields.LFunctions.BiasBounds.Involution
import Gln.ArtinConjecture.GaloisFields.LFunctions.WickExpansion.MeanCutExchange
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Aux
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

theorem nu_smul (ax : W.Ax c) (i : W.Fam) (σ : ℝ) (s : ℂ) (Φ : List (Ptc B) → ℂ) :
    W.nu c i σ (fun cf => s * Φ cf) = s * W.nu c i σ Φ := by
  have e : ∀ (k : ℕ) (π : Fin k → B.Form), (∫ t in ArtinGaloisProofs.ConfigMeasureFubini.box W c i k,
      ArtinGaloisProofs.ConfigMeasureFubini.dens W c i σ π t * (s * Φ (List.ofFn fun a => (π a, (σ : ℂ) + t a * I)))) =
      s * ∫ t in ArtinGaloisProofs.ConfigMeasureFubini.box W c i k, ArtinGaloisProofs.ConfigMeasureFubini.dens W c i σ π t * Φ (List.ofFn fun a => (π a, (σ : ℂ) + t a * I)) := by
    intro k π
    rw [← integral_const_mul]
    congr 1
    funext t
    ring
  simp only [ArtinGaloisProofs.ConfigMeasureFubini.nu_eq ax, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun π _ => by ring

theorem nu_congrP (ax : W.Ax c) (i : W.Fam) (σ : ℝ) (Φ Ψ : List (Ptc B) → ℂ)
    (h : ∀ (k : ℕ) (π : Fin k → B.Form) (t : Fin k → ℝ), (∀ a, W.Pool c i (π a)) → k ≤ c.R →
      Φ (List.ofFn fun a => (π a, (σ : ℂ) + t a * I)) = Ψ (List.ofFn fun a => (π a, (σ : ℂ) + t a * I))) :
    W.nu c i σ Φ = W.nu c i σ Ψ := by
  simp only [ArtinGaloisProofs.ConfigMeasureFubini.nu_eq ax]
  refine Finset.sum_congr rfl fun k hk => ?_
  congr 1
  refine Finset.sum_congr rfl fun π hπ => ?_
  rw [Set.Finite.mem_toFinset] at hπ
  exact integral_congr_ae (Eventually.of_forall fun t =>
    congrArg (ArtinGaloisProofs.ConfigMeasureFubini.dens W c i σ π t * ·) (h k π t hπ.1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))))

theorem aux_smul (ax : W.Ax c) (i : W.Fam) (e₂ : ℝ) (s : ℂ) : ∀ (k : ℕ) (Φ : List (Grp B) → ℂ),
    aux W c i e₂ k (fun gs => s * Φ gs) = s * aux W c i e₂ k Φ := by
  intro k
  induction k with
  | zero => intro Φ; rfl
  | succ k ih =>
    intro Φ
    simp only [aux, ih, nu_smul ax]
    rw [mul_left_comm s]
    congr 1
    rw [← integral_const_mul]
    congr 1
    funext t
    ring

theorem meanK_sum_smul (hMe : ArtinGalois.MeanValueSeriesProperties.Mean) (ax : W.Ax c) (i : W.Fam) {L : ℝ} (hL : 1 ≤ L) {M : ℝ} {Θ : B.P → ℂ}
    (hΘ : ∀ p, ‖Θ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) {J : Type} (s : Finset J) (A : J → ℂ) (f : J → W.K → ℂ)
    (hf : ∀ j ∈ s, f j ∈ W.LenK i L) :
    W.placewiseMean i (∑ j ∈ s, A j • f j) Θ = ∑ j ∈ s, A j * W.placewiseMean i (f j) Θ := by
  have lin : ∀ f ∈ W.LenK i L, ∀ f' ∈ W.LenK i L, ∀ s : ℂ,
      W.placewiseMean i (s • f + f') Θ = s * W.placewiseMean i f Θ + W.placewiseMean i f' Θ :=
    fun f hf f' hf' s => ((hMe B c W ax.pl ax.a3).2 i L hL f hf).2.2.1 f' hf' s M Θ hΘ
  induction s using Finset.induction_on with
  | empty =>
    have h := lin 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _) (-1)
    simp only [smul_zero, add_zero] at h
    simp only [Finset.sum_empty]
    linear_combination h
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, lin _ (hf j (Finset.mem_insert_self j s)) _
      (Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (hf k (Finset.mem_insert_of_mem hk))),
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

def SurvivingMonomials₂ (hMo : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (Y : ℝ) : Finset (B.P →₀ ℕ) :=
  (((hMo B.toPlaces ax.pl).2.1 (Real.exp 1 * Y)).2.toFinset).filter fun μ => ∀ p ∈ μ.support, pl p ∉ W.S

theorem cut_quadraticExpSeries_eq_sum (hMo : ArtinGalois.MeanValueSeriesProperties.Mono) (hMx : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (ax : W.Ax c) (i : W.Fam) {Y : ℝ} (hY : 0 < Y)
    (b : B.P → ℂ) (hb : ∀ p, pl p ∈ W.S → b p = 0) :
    cut (QuadraticExpSeries fun p g => W.x i p g) b Y =
      ∑ μ ∈ SurvivingMonomials₂ hMo ax Y, ((η₀ (Real.log (len μ / Y)) : ℂ) * mono b μ) • ArtinGaloisProofs.A6Wick.co W i μ := by
  rw [ArtinGaloisProofs.A6Wick.cut_sum W i hMo ax.pl hMx hY b, SurvivingMonomials₂, Finset.sum_filter_of_ne]
  intro μ _ hne p hp hS
  apply hne
  have : mono b μ = 0 := Finset.prod_eq_zero hp (by simp [hb p hS, zero_pow (Finsupp.mem_support_iff.1 hp)])
  simp [this]

theorem cut_V_apply_eq_cut_quadraticExpSeries (hMo : ArtinGalois.MeanValueSeriesProperties.Mono) (hMx : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (ax : W.Ax c) (i : W.Fam) {Y : ℝ} (hY : 0 < Y)
    (b : B.P → ℂ) (o : W.Ω i) (x : W.K) :
    cut (W.V i) b Y (o, x) = cut (QuadraticExpSeries fun p g => W.x i p g) b Y x := by
  rw [ArtinGaloisProofs.A6Wick.cut_sum W i hMo ax.pl hMx hY b, cut,
    finsum_eq_sum_of_support_subset (s := ((hMo B.toPlaces ax.pl).2.1 (Real.exp 1 * Y)).2.toFinset)]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    congr 1
    exact (hMx B.toPlaces ℂ).2.2.2.2 (W.Pt i) (fun p z => W.x i p z.2) μ (o, x)
  · intro μ h
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    refine ArtinGaloisProofs.A6Wick.cut_ne_le hY fun h0 => h ?_
    simp [h0]

end ArtinGaloisProofs.A6Aux
